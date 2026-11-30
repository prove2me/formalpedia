-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocConstSW.indicator_level_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:55:18.537629+00:00
-- url     : https://prove2.me/submissions/258cd540-7596-4e51-8bbc-69ff148c7c19

import Mathlib
import Definitions.hex_86.hex_22.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocallyConstantSeparatingSubalgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocConstSW
open Set Topology
variable {B : Type} [TopologicalSpace B]
namespace GlobalTheory.CompanionTheory.LocConstSW
theorem _root_.solution [CompactSpace B] (V : Submodule ℂ (B → ℂ)) (h1 : (1 : B → ℂ) ∈ V)
    (hmul : ∀ f ∈ V, ∀ g ∈ V, f * g ∈ V) {f : B → ℂ} (hf : f ∈ V)
    (hlc : IsLocallyConstant f) (v : ℂ) :
    ({x | f x = v} : Set B).indicator (1 : B → ℂ) ∈ V := by
  classical
  have hfin : (Set.range f).Finite := hlc.range_finite
  set S : Finset ℂ := hfin.toFinset with hS
  have hprod : ∀ T : Finset ℂ,
      (∏ w ∈ T, ((v - w)⁻¹ • (f - w • (1 : B → ℂ)))) ∈ V := by
    intro T
    induction T using Finset.induction_on with
    | empty => simpa using h1
    | insert a T ha ih =>
      rw [Finset.prod_insert ha]
      exact hmul _ (V.smul_mem _ (V.sub_mem hf (V.smul_mem _ h1))) _ ih
  by_cases hv : v ∈ S
  · have key : ({x | f x = v} : Set B).indicator (1 : B → ℂ)
        = ∏ w ∈ S.erase v, ((v - w)⁻¹ • (f - w • (1 : B → ℂ))) := by
      funext x
      simp only [Finset.prod_apply, Pi.smul_apply, Pi.sub_apply, Pi.one_apply, smul_eq_mul,
        mul_one]
      by_cases hx : f x = v
      · rw [Set.indicator_of_mem (by simpa using hx)]
        simp only [Pi.one_apply]
        symm
        apply Finset.prod_eq_one
        intro w hw
        have hwv : v - w ≠ 0 := sub_ne_zero.mpr (Ne.symm (Finset.ne_of_mem_erase hw))
        rw [hx]
        exact inv_mul_cancel₀ hwv
      · rw [Set.indicator_of_notMem (by simpa using hx)]
        symm
        apply Finset.prod_eq_zero (i := f x)
        · refine Finset.mem_erase.mpr ⟨hx, ?_⟩
          simp [hS]
        · simp
    rw [key]
    exact hprod _
  · have : ({x | f x = v} : Set B) = ∅ := by
      ext x
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hx
      apply hv
      simp [hS, ← hx]
    rw [this, Set.indicator_empty]
    exact V.zero_mem
end GlobalTheory.CompanionTheory.LocConstSW
