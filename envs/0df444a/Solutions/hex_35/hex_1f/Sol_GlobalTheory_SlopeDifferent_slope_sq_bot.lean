-- Prove2me | solution 1 for GlobalTheory.SlopeDifferent.slope_sq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T04:31:47.650609+00:00
-- url     : https://prove2.me/submissions/3dc6af2b-a0ff-4e99-a37d-eebbcdd81da0

import Mathlib
import Definitions.hex_ea.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfGaloisStable
import Definitions.hex_32.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SlopeSqSubLeOfDifferentSmul
import Theorems.hex_00.hex_40.Thm_GlobalTheory_SlopeDifferent_muDef_bot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.AllWt Module TensorProduct Matrix GlobalTheory.SlopeExt GlobalTheory.SlopeGalois
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SlopeDifferent
namespace GlobalTheory.SlopeDifferent
theorem _root_.solution {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V]
    [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {N : (K →+* ℂ) → V → ℝ} (hN : HasGram N) :
    slope_sq N (⊥ : Submodule (𝓞 K) V) = -Real.log 2 + Real.log |(discr K : ℝ)| / (Module.finrank ℚ K : ℝ) := by
  unfold slope_sq
  letI : StarRing K := starRingOfComm
  rw [dif_pos hN]
  exact muDef_bot _ _
end GlobalTheory.SlopeDifferent
