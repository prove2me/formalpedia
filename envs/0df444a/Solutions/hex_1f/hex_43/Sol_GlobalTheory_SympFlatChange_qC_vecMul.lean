-- Prove2me | solution 1 for GlobalTheory.SympFlatChange.qC_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:20:17.60602+00:00
-- url     : https://prove2.me/submissions/eeaa8f99-cda2-4dd6-9fc3-cf500b3e21a7

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_38.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapSymplecticTransformStatement
import Definitions.hex_f3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatCoordsSymplecticPullbackForm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SympFlatChange
namespace GlobalTheory.SympFlatChange
theorem _root_.solution {g : ℕ} (y : Fl g) (γ : Sp g) :
    qC (y ᵥ* γ.mat) = pC y ᵥ* γ.mat.toBlocks₁₂.map (fun t : ℝ => (t : ℂ)) +
      qC y ᵥ* γ.mat.toBlocks₂₂.map (fun t : ℝ => (t : ℂ)) := by
  ext j; simp [pC, qC, vecMul, dotProduct, Fintype.sum_sum_type, toBlocks₁₂, toBlocks₂₂]
end GlobalTheory.SympFlatChange
