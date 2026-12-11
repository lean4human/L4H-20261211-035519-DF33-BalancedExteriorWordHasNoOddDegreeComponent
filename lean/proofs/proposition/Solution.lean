import Target

open ExteriorAlgebra


variable {M : Type*} [AddCommGroup M] [Module ℝ M]

/-- Vectors anticommute in the exterior algebra. -/
lemma ι_anticomm (x y : M) : ι ℝ x * ι ℝ y = -(ι ℝ y * ι ℝ x) :=
  eq_neg_of_add_eq_zero_left (ι_add_mul_swap x y)

/-- A product of two vectors commutes with every vector. -/
lemma ι_comm_pair (a b c : M) : ι ℝ c * (ι ℝ a * ι ℝ b) = ι ℝ a * ι ℝ b * ι ℝ c := by
  calc ι ℝ c * (ι ℝ a * ι ℝ b) = (ι ℝ c * ι ℝ a) * ι ℝ b := (mul_assoc _ _ _).symm
    _ = -(ι ℝ a * (ι ℝ c * ι ℝ b)) := by rw [ι_anticomm c a, neg_mul, mul_assoc]
    _ = ι ℝ a * ι ℝ b * ι ℝ c := by rw [ι_anticomm c b, mul_neg, neg_neg, mul_assoc]

/-- Good elements: even, and commuting with every vector. -/
def Good (Z : ExteriorAlgebra ℝ M) : Prop :=
  Z ∈ CliffordAlgebra.even (0 : QuadraticForm ℝ M) ∧ ∀ c : M, ι ℝ c * Z = Z * ι ℝ c

lemma good_one : Good (1 : ExteriorAlgebra ℝ M) :=
  ⟨Subalgebra.one_mem _, fun c => by rw [mul_one, one_mul]⟩

lemma good_mul {Z₁ Z₂ : ExteriorAlgebra ℝ M} (h₁ : Good Z₁) (h₂ : Good Z₂) : Good (Z₁ * Z₂) :=
  ⟨Subalgebra.mul_mem _ h₁.1 h₂.1, fun c => by
    rw [← mul_assoc, h₁.2 c, mul_assoc, h₂.2 c, mul_assoc]⟩

lemma good_pair (a b : M) : Good (1 + ι ℝ a * ι ℝ b) := by
  refine ⟨Subalgebra.add_mem _ (Subalgebra.one_mem _) ?_, fun c => ?_⟩
  · exact CliffordAlgebra.ι_mul_ι_mem_evenOdd_zero (0 : QuadraticForm ℝ M) a b
  · rw [mul_add, add_mul, mul_one, one_mul, ι_comm_pair]

/-- The commutation identity `(1+v)(1+s) = (1+vs)(1+(v+s))`. -/
lemma step (v s : M) :
    (1 + ι ℝ v) * (1 + ι ℝ s) = (1 + ι ℝ v * ι ℝ s) * (1 + ι ℝ (v + s)) := by
  have h1 : ι ℝ v * ι ℝ s * ι ℝ v = 0 := by
    rw [mul_assoc, ι_anticomm s v, mul_neg, ← mul_assoc, ι_sq_zero, zero_mul, neg_zero]
  have h2 : ι ℝ v * ι ℝ s * ι ℝ s = 0 := by rw [mul_assoc, ι_sq_zero, mul_zero]
  rw [map_add]
  simp only [mul_add, add_mul, one_mul, mul_one, h1, h2, add_zero]
  abel

/-- A product of factors `1 + ι (f i)` is a good element times `1 + ι (∑ f i)`. -/
lemma prod_ofFn : ∀ (m : ℕ) (f : Fin m → M),
    ∃ Z, Good Z ∧ (List.ofFn (fun i => 1 + ι ℝ (f i))).prod = Z * (1 + ι ℝ (∑ i, f i))
  | 0, f => ⟨1, good_one, by simp⟩
  | m + 1, f => by
    obtain ⟨Z, hZ, hprod⟩ := prod_ofFn m (fun i => f i.succ)
    refine ⟨Z * (1 + ι ℝ (f 0) * ι ℝ (∑ i : Fin m, f i.succ)), good_mul hZ (good_pair _ _), ?_⟩
    have hc : (1 + ι ℝ (f 0)) * Z = Z * (1 + ι ℝ (f 0)) := by
      rw [add_mul, mul_add, one_mul, mul_one, hZ.2]
    rw [List.ofFn_succ, List.prod_cons, hprod, Fin.sum_univ_succ, ← mul_assoc, hc, mul_assoc,
      step, mul_assoc]

/-- An even element has no odd-degree component. -/
lemma decompose_odd_eq_zero {x : ExteriorAlgebra ℝ M}
    (hx : x ∈ CliffordAlgebra.even (0 : QuadraticForm ℝ M)) {n : ℕ} (hn : Odd n) :
    ((DirectSum.decompose (fun i : ℕ => ⋀[ℝ]^i M) x) n : ExteriorAlgebra ℝ M) = 0 := by
  have hx' : x ∈ ⨆ j : { n : ℕ // (n : ZMod 2) = 0 },
      LinearMap.range (CliffordAlgebra.ι (0 : QuadraticForm ℝ M)) ^ (j : ℕ) := hx
  refine Submodule.iSup_induction _
    (motive := fun y => ((DirectSum.decompose (fun i : ℕ => ⋀[ℝ]^i M) y) n :
      ExteriorAlgebra ℝ M) = 0) hx' ?_ ?_ ?_
  · intro j y hy
    refine DirectSum.decompose_of_mem_ne (fun i : ℕ => ⋀[ℝ]^i M) (i := (j : ℕ)) (j := n) hy ?_
    intro hjn
    have hj := j.2
    rw [hjn, ZMod.natCast_eq_zero_iff_even] at hj
    exact (Nat.not_even_iff_odd.mpr hn) hj
  · simp
  · intro y z hy hz
    simp [DirectSum.decompose_add, hy, hz]


theorem wishpool_solution : wishpool_target_prop := by
  intro k τ e W n hn
  obtain ⟨ZA, hA, hAeq⟩ := prod_ofFn k (fun i => (Pi.single i (1 : ℝ) : Fin k → ℝ))
  obtain ⟨ZB, hB, hBeq⟩ := prod_ofFn k (fun j => -(Pi.single (τ j) (1 : ℝ) : Fin k → ℝ))
  set s : Fin k → ℝ := ∑ i, (Pi.single i (1 : ℝ) : Fin k → ℝ) with hs
  have hsum : ∑ j, -(Pi.single (τ j) (1 : ℝ) : Fin k → ℝ) = -s := by
    rw [Finset.sum_neg_distrib, hs,
      Equiv.sum_comp τ (fun i => (Pi.single i (1 : ℝ) : Fin k → ℝ))]
  have h2 : (fun j => 1 - e (τ j)) =
      (fun j => 1 + ι ℝ (-(Pi.single (τ j) (1 : ℝ) : Fin k → ℝ))) := by
    funext j
    simp only [e, map_neg, sub_eq_add_neg]
  have hc : (1 + ι ℝ s) * ZB = ZB * (1 + ι ℝ s) := by
    rw [add_mul, mul_add, one_mul, mul_one, hB.2]
  have hsq : (1 + ι ℝ s) * (1 + -ι ℝ s) = 1 := by
    rw [mul_add, mul_one, mul_neg, add_mul, one_mul, ι_sq_zero, add_zero]
    abel
  have hW : W = ZA * ZB := by
    show (List.ofFn (fun i => 1 + ι ℝ (Pi.single i (1 : ℝ) : Fin k → ℝ))).prod *
      (List.ofFn (fun j => 1 - e (τ j))).prod = ZA * ZB
    rw [h2, hAeq, hBeq, hsum, map_neg]
    calc ZA * (1 + ι ℝ s) * (ZB * (1 + -ι ℝ s))
        = ZA * ((1 + ι ℝ s) * ZB) * (1 + -ι ℝ s) := by simp only [mul_assoc]
      _ = ZA * ZB * ((1 + ι ℝ s) * (1 + -ι ℝ s)) := by rw [hc]; simp only [mul_assoc]
      _ = ZA * ZB := by rw [hsq, mul_one]
  rw [hW]
  exact decompose_odd_eq_zero (good_mul hA hB).1 hn
