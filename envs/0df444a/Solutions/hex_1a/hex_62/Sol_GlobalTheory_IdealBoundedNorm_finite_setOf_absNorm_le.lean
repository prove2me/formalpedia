-- Prove2me | solution 1 for GlobalTheory.IdealBoundedNorm.finite_setOf_absNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:46:59.125644+00:00
-- url     : https://prove2.me/submissions/e3c762cf-9067-4801-a5ef-403c2208a0d5

import Mathlib
import Definitions.hex_8c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIdealInClassOfNormLeSqrtDiscr
import Definitions.hex_62.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NcardAbsNormLePowPred

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Finset
open GlobalTheory GlobalTheory.IdealBoundedNorm
namespace GlobalTheory.IdealBoundedNorm
theorem _root_.solution (K : Type) [Field K] [NumberField K] (Y : ℝ) :
    {I : Ideal (𝓞 K) | I ≠ ⊥ ∧ (Ideal.absNorm I : ℝ) ≤ Y}.Finite := by
  refine ((Finset.range (⌊Y⌋₊ + 1) : Set ℕ).toFinite.biUnion
    fun n _ => Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 K) n).subset ?_
  rintro I ⟨-, hI⟩
  refine Set.mem_biUnion (x := Ideal.absNorm I) ?_ rfl
  simpa [Nat.lt_succ_iff] using Nat.le_floor hI
end GlobalTheory.IdealBoundedNorm
