-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.radDecay_of_ABQ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:29:16.61978+00:00
-- url     : https://prove2.me/submissions/4adcd926-cfbd-4062-a34a-5fe86785be8c

import Definitions.hex_0b.hex_d8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSERDIdentOfAB
import Definitions.hex_67.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_cut_JA_LocLemmas
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_32.hex_67.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialIdentityOfQuadratic
import Theorems.hex_62.hex_f2.Thm_Formalism_FourierDecayAlt_P_CutSE_radial_identity_of_quadratic
import Theorems.hex_68.hex_aa.Thm_Formalism_FourierDecayAlt_P_CutSE_radDecay_of_cut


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
theorem _root_.solution (h : RDIdentABQ) : RadDecay := radDecay_of_cut (radial_identity_of_quadratic h)
end Formalism.FourierDecayAlt.P.CutSE
