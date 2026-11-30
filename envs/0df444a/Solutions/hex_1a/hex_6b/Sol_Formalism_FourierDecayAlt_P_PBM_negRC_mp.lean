-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.negRC_mp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:33:30.154457+00:00
-- url     : https://prove2.me/submissions/453003c5-a094-4b10-bb6c-201730c609b6

import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_e2.hex_7f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SubMulRight
import Definitions.hex_9a.hex_fe.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SymmetricScalarBlockMatrixMul
import Definitions.hex_c1.hex_f8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DirectionsInParabolic
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_2f.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StrictUpperNeg
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
variable {k j ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution : MeasurePreserving (fun x : U.RC k j ρ => -x) (U.muRC k j ρ) (U.muRC k j ρ) := by
  have h1 : MeasurePreserving (fun c : Fin (2 * ρ + k + 1) → Fin j → ℂ => -c) volume volume :=
    volume_preserving_pi (fun _ => volume_preserving_pi (fun _ => Measure.measurePreserving_neg volume))
  have h2 : MeasurePreserving (fun c : G.UT j → ℂ => -c) volume volume :=
    volume_preserving_pi (fun _ => Measure.measurePreserving_neg volume)
  have h3 : MeasurePreserving (fun c : Fin j → ℝ => -c) volume volume :=
    volume_preserving_pi (fun _ => Measure.measurePreserving_neg volume)
  unfold U.muRC
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
  exact h1.prod (h2.prod h3)
end Formalism.FourierDecayAlt.P.PBM
