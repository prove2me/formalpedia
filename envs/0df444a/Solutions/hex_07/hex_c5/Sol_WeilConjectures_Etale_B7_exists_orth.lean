-- Prove2me | solution 1 for WeilConjectures.Etale.B7.exists_orth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T19:15:42.289452+00:00
-- url     : https://prove2.me/submissions/be38910e-0ca9-4fe2-9f61-8eef87194c2a

import Mathlib
import Definitions.hex_56.hex_b9.Def_WeilConjectures_Etale_FiniteEtaleSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.B7.exists_orth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial TensorProduct

namespace WeilConjectures.Etale.B7

universe u

section Epi

variable {S T : Type*} [CommRing S] [CommRing T] [Algebra S T]

/-- Complete orthogonal idempotents from idempotents generating the unit ideal -/
theorem _root_.solution {S ι : Type*} [CommRing S] [Fintype ι] [DecidableEq ι] (f : ι → S)
    (hf : ∀ i, IsIdempotentElem (f i)) (hspan : Ideal.span (Set.range f) = ⊤) :
    ∃ g : ι → S, CompleteOrthogonalIdempotents g ∧ ∀ i, g i * (1 - f i) = 0 := by
  have hf' : ∀ i, IsIdempotentElem (1 - f i) := fun i ↦ (hf i).one_sub
  have hfe : ∀ i, f i * (1 - f i) = 0 := fun i ↦ by rw [mul_sub, mul_one, (hf i).eq, sub_self]
  have key : ∀ s : Finset ι, ∃ g : ι → S, (∀ i, IsIdempotentElem (g i)) ∧
      (∀ i j, i ≠ j → g i * g j = 0) ∧ (∀ i, g i * (1 - f i) = 0) ∧
      (∀ i ∉ s, g i = 0) ∧ ∑ i, g i = 1 - ∏ i ∈ s, (1 - f i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨0, fun _ ↦ by simp [IsIdempotentElem], fun _ _ _ ↦ by simp,
        fun _ ↦ by simp, fun _ _ ↦ rfl, by simp⟩
    | insert a s ha ih =>
      obtain ⟨g, hgi, hgo, hgf, hgs, hgsum⟩ := ih
      have hga : g a = 0 := hgs a ha
      let b : S := f a * ∏ i ∈ s, (1 - f i)
      have hpz : ∀ j ∈ s, (∏ i ∈ s, (1 - f i)) * g j = 0 := by
        intro j hj
        rw [← Finset.mul_prod_erase s _ hj]
        linear_combination (∏ x ∈ s.erase j, (1 - f x)) * hgf j
      refine ⟨Function.update g a b, fun i ↦ ?_, fun i j hij ↦ ?_, fun i ↦ ?_, fun i hi ↦ ?_,
        ?_⟩
      · rcases eq_or_ne i a with rfl | h
        · rw [Function.update_self]
          exact (hf i).mul (isIdempotentElem_prod s _ hf')
        · rw [Function.update_of_ne h]; exact hgi i
      · have hb : ∀ j, j ≠ a → b * g j = 0 := by
          intro j hja
          by_cases hj : j ∈ s
          · change f a * _ * g j = 0
            rw [mul_assoc, hpz j hj, mul_zero]
          · rw [hgs j (by simp [hj]), mul_zero]
        rcases eq_or_ne i a with rfl | hi
        · rw [Function.update_self, Function.update_of_ne hij.symm]
          exact hb j hij.symm
        · rcases eq_or_ne j a with rfl | hj
          · rw [Function.update_self, Function.update_of_ne hi, mul_comm]
            exact hb i hi
          · rw [Function.update_of_ne hi, Function.update_of_ne hj]
            exact hgo i j hij
      · rcases eq_or_ne i a with rfl | h
        · rw [Function.update_self]
          change f i * _ * _ = 0
          rw [mul_right_comm, hfe, zero_mul]
        · rw [Function.update_of_ne h]; exact hgf i
      · have h1 : i ≠ a := fun h ↦ hi (h ▸ Finset.mem_insert_self _ _)
        rw [Function.update_of_ne h1]
        exact hgs i fun h ↦ hi (Finset.mem_insert_of_mem h)
      · rw [Finset.sum_update_of_mem (Finset.mem_univ a), Finset.prod_insert ha]
        have : ∑ i, g i = g a + ∑ i ∈ Finset.univ \ {a}, g i := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
        rw [hga, zero_add] at this
        rw [← this, hgsum]
        ring
  obtain ⟨g, hgi, hgo, hgf, -, hgsum⟩ := key Finset.univ
  have hprod : ∏ i, (1 - f i) = 0 := by
    have h1 : (1 : S) ∈ Ideal.span (Set.range f) := hspan ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := (Ideal.mem_span_range_iff_exists_fun).1 h1
    calc ∏ i, (1 - f i) = (∏ i, (1 - f i)) * ∑ i, c i * f i := by rw [hc, mul_one]
      _ = 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
        linear_combination (c i * ∏ j ∈ Finset.univ.erase i, (1 - f j)) * hfe i
  refine ⟨g, ⟨⟨hgi, fun i j hij ↦ hgo i j hij⟩, by rw [hgsum, hprod, sub_zero]⟩, hgf⟩

end Epi

section Lift

variable {R K Ct : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [CommRing Ct] [Algebra R Ct]

end Lift

section Main

variable {R K : Type u} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsSepClosed K]

end Main

end WeilConjectures.Etale.B7
end

end
