-- Prove2me | solution 1 for P2M_GlobalTheory_T_measurable_coshPow__2ba3db3990fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:30:36.461729+00:00
-- url     : https://prove2.me/submissions/e7a628f5-a291-40f8-85c3-3fea3036c5ca

import Mathlib
import Definitions.hex_46.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableCoshPow
import Definitions.hex_cb.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StarMulOfMemKc
import Definitions.hex_1b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeasurableCoshPowStatement
import Theorems.hex_a7.hex_2a.Thm_GlobalTheory_CoshPowMeas_measurable_coshPow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU GlobalTheory.IndefiniteRowSideFullHecke.CartanCoshPower GlobalTheory.CartanInt Matrix MeasureTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (p q : ℕ) (c : ℝ), Measurable (coshPow c : UpqT p q → ℝ) := by
  first | exact @GlobalTheory.CoshPowMeas.measurable_coshPow | exact GlobalTheory.CoshPowMeas.measurable_coshPow | (intros; apply GlobalTheory.CoshPowMeas.measurable_coshPow <;> assumption)
end _root_.GlobalTheory.T
