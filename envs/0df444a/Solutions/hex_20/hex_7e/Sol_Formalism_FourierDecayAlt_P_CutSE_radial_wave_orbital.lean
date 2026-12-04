-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.radial_wave_orbital
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:11:47.077863+00:00
-- url     : https://prove2.me/submissions/f6da3511-068b-455b-af36-36ca736f273c

import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Definitions.hex_a2.hex_4f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialWaveOrbital
import Theorems.hex_59.hex_9b.Thm_Formalism_FourierDecayAlt_P_BigCellZetaMinors_dmin_sgs
import Theorems.hex_bb.hex_df.Thm_Formalism_FourierDecayAlt_P_PBFV_JF_mul_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution : RDWaveJ := by
  intro k r Wp Wq _ _ _ _ _ _ D s H _ g _
  unfold wvG
  exact PBFV.JF_mul_inv D _ (fun p hp x => by rw [BigCellZetaMinors.dmin_sgs D hp]) H g
end Formalism.FourierDecayAlt.P.CutSE
