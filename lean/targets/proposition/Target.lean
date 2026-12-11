import Mathlib

-- Lemma (balanced): in the real exterior algebra on generators e_1,…,e_k
-- (e_i = ι(standard basis vector i) in ⋀(ℝ^k)),
-- W_τ = (1+e_1)⋯(1+e_k)(1-e_{τ(1)})⋯(1-e_{τ(k)}) has no odd-degree component.
def wishpool_target_prop : Prop :=
  ∀ (k : ℕ) (τ : Equiv.Perm (Fin k)),
    let e : Fin k → ExteriorAlgebra ℝ (Fin k → ℝ) :=
      fun i => ExteriorAlgebra.ι ℝ (Pi.single i (1 : ℝ))
    let W : ExteriorAlgebra ℝ (Fin k → ℝ) :=
      (List.ofFn (fun i => 1 + e i)).prod * (List.ofFn (fun j => 1 - e (τ j))).prod
    ∀ n : ℕ, Odd n →
      ((DirectSum.decompose (fun i : ℕ => ⋀[ℝ]^i (Fin k → ℝ)) W) n :
        ExteriorAlgebra ℝ (Fin k → ℝ)) = 0
