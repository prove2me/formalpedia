-- Prove2me | solution 1 for GlobalTheory.FlagFrame.posDef_adaptedGram
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:03:56.608667+00:00
-- url     : https://prove2.me/submissions/55279d37-a1b2-4859-a014-ba1ec3d937aa

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
import Definitions.hex_6b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryFlagFrameExists
import Theorems.hex_3c.hex_26.Thm_GlobalTheory_HermFrame_opNorm_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HermFrame.opNorm_zero



set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
noncomputable section
open GlobalTheory GlobalTheory.FlagFrame
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] {ι : Type} [Fintype ι] {n : ℕ}
namespace GlobalTheory.FlagFrame
theorem _root_.solution {U : Set (ι → ℂ)} {H : (ι → ℂ) → Matrix (Fin n) (Fin n) ℂ}
    {Y : Set E} {π : E → ι → ℂ} {A : E → Matrix (Fin n) (Fin n) ℂ}
    (hH : IsPosFrame U H) (hA : IsFlagFamily Y U π A) {y : E} (hy : y ∈ Y) :
    (adaptedGram H π A y).PosDef := by
  have hB : ((A y)ᴴᵀ)ᴴ = (A y)ᵀ := by ext a b; simp
  have hu : IsUnit (A y)ᴴᵀ := by
    rw [isUnit_iff_isUnit_det, det_transpose, det_conjTranspose]
    exact (hA.isUnit y hy).star
  have := (hH.posDef _ (hA.mapsTo hy)).conjTranspose_mul_mul_same (mulVec_injective_of_isUnit hu)
  rwa [hB] at this
end GlobalTheory.FlagFrame
