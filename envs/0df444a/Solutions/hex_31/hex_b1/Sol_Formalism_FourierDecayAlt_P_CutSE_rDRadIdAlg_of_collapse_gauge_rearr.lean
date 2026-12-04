-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.rDRadIdAlg_of_collapse_gauge_rearr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:48:57.518684+00:00
-- url     : https://prove2.me/submissions/4f790869-1bce-48c5-a991-a003e9f9f19e

import Definitions.hex_0b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (hC : RDCollapse) (hG : RadialGaugeAdjointRelation) (hR : RDRearr) : RDRadIdAlg := by
  intro A _ _ _ _ r hr L st s Y f fi hS hSL hLS hSC hW hY hi hi1
  rw [hR A r hr L st s Y f fi hS hSL hLS hSC hW hY hi hi1 (hG A r L st Y hSL hS hLS hY hi hi1)]
  exact hC A r hr L st s Y f fi hS hW hY
end Formalism.FourierDecayAlt.P.CutSE
