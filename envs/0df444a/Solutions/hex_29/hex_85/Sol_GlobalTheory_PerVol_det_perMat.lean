-- Prove2me | solution 1 for GlobalTheory.PerVol.det_perMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:34:28.594221+00:00
-- url     : https://prove2.me/submissions/5e979c7d-38bb-433a-8d28-62f7c03d7474

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
noncomputable section
open GlobalTheory GlobalTheory.PerVol
namespace GlobalTheory.PerVol
theorem _root_.solution {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ) :
    (perMat τ0).det = (τ0.map Complex.im).det := by
  simp [perMat, Matrix.det_fromBlocks_zero₁₂]
end GlobalTheory.PerVol
