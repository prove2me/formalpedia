-- Prove2me | solution 1 for GlobalTheory.T.volume_period_torus_eq_det_imaginary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:21:17.312766+00:00
-- url     : https://prove2.me/submissions/066fe6e3-1e51-4d4d-b7b9-d705b6bcbec4

import Mathlib
import Definitions.hex_d3.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginary
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumePeriodTorusEqDetImaginaryStatement
import Theorems.hex_50.hex_c3.Thm_GlobalTheory_PerVol_volume_per_image_Icc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} (τ0 : Matrix (Fin g) (Fin g) ℂ), volume (per τ0 '' Set.Icc (0 : Fl g) 1) = ENNReal.ofReal |(τ0.map Complex.im).det| := by
  first | exact @GlobalTheory.PerVol.volume_per_image_Icc | exact GlobalTheory.PerVol.volume_per_image_Icc | (intros; apply GlobalTheory.PerVol.volume_per_image_Icc <;> assumption)
end _root_.GlobalTheory.T
