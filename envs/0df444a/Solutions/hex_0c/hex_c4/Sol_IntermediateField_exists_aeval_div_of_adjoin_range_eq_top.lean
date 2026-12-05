-- Prove2me | solution 1 for IntermediateField.exists_aeval_div_of_adjoin_range_eq_top
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:10:58.686617+00:00
-- url     : https://prove2.me/submissions/9409cb9c-f0ca-4152-8187-9b1ed42903f3

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `IntermediateField.exists_aeval_div_of_adjoin_range_eq_top`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

/-- Elements of a finitely generated field as quotients of polynomials -/
theorem _root_.solution
    {A K L : Type} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra A L] [Algebra K L] [IsScalarTower A K L] {n : ℕ} (x : Fin n → L)
    (hx : IntermediateField.adjoin K (Set.range x) = ⊤) (ℓ : L) :
    ∃ u v : MvPolynomial (Fin n) A, MvPolynomial.aeval x v ≠ 0 ∧
      ℓ * MvPolynomial.aeval x v = MvPolynomial.aeval x u := by
  classical
  have hAL : Function.Injective (algebraMap A L) := by
    rw [IsScalarTower.algebraMap_eq A K L]
    exact (algebraMap K L).injective.comp (IsFractionRing.injective A K)
  have hmem : ℓ ∈ IntermediateField.adjoin K (Set.range x) := by
    rw [hx]
    exact IntermediateField.mem_top
  refine IntermediateField.adjoin_induction K
    (p := fun z _ => ∃ u v : MvPolynomial (Fin n) A, MvPolynomial.aeval x v ≠ 0 ∧
      z * MvPolynomial.aeval x v = MvPolynomial.aeval x u) ?_ ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨i, rfl⟩
    exact ⟨MvPolynomial.X i, 1, by simp, by simp⟩
  · intro k
    obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) k
    refine ⟨MvPolynomial.C a, MvPolynomial.C b, ?_, ?_⟩
    · rw [MvPolynomial.aeval_C]
      exact (map_ne_zero_iff _ hAL).mpr (nonZeroDivisors.ne_zero hb)
    · have hb' : algebraMap A L b ≠ 0 := (map_ne_zero_iff _ hAL).mpr (nonZeroDivisors.ne_zero hb)
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, map_div₀, ← IsScalarTower.algebraMap_apply,
        ← IsScalarTower.algebraMap_apply, div_mul_cancel₀ _ hb']
  · rintro y z - - ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩
    refine ⟨u₁ * v₂ + u₂ * v₁, v₁ * v₂, by rw [map_mul]; exact mul_ne_zero hv₁ hv₂, ?_⟩
    rw [map_mul, map_add, map_mul, map_mul, ← h₁, ← h₂]
    ring
  · rintro y - ⟨u, v, hv, h⟩
    by_cases hy : y = 0
    · exact ⟨0, 1, by simp, by simp [hy]⟩
    · refine ⟨v, u, ?_, ?_⟩
      · rw [← h]
        exact mul_ne_zero hy hv
      · rw [← h, ← mul_assoc, inv_mul_cancel₀ hy, one_mul]
  · rintro y z - - ⟨u₁, v₁, hv₁, h₁⟩ ⟨u₂, v₂, hv₂, h₂⟩
    refine ⟨u₁ * u₂, v₁ * v₂, by rw [map_mul]; exact mul_ne_zero hv₁ hv₂, ?_⟩
    rw [map_mul, map_mul, ← h₁, ← h₂]
    ring

end
