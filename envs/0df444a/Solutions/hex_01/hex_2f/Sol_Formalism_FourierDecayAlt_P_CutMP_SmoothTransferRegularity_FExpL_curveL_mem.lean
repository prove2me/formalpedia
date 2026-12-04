-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL.curveL_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T01:47:07.104426+00:00
-- url     : https://prove2.me/submissions/103405e8-1ff9-4554-9bbe-ca81bcd4332a

import Definitions.hex_d1.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapRWordsOfParts
import Definitions.hex_23.hex_14.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RegularisedPairingViaPhase
import Definitions.hex_41.hex_82.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LeftGeneratorWordEvaluation
import Theorems.hex_dc.hex_3f.Thm_Formalism_FourierDecayAlt_P_B4_exp_mem
import Theorems.hex_25.hex_8d.Thm_Formalism_FourierDecayAlt_P_B5_exp_mem
import Theorems.hex_e8.hex_67.Thm_Formalism_FourierDecayAlt_P_B6_exp_mem
import Theorems.hex_f9.hex_7d.Thm_Formalism_FourierDecayAlt_P_BetaSesquilinearity_exp_mem
import Theorems.hex_e0.hex_58.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B5
import Theorems.hex_ff.hex_f1.Thm_Formalism_FourierDecayAlt_P_Qx4_uh_mul
import Theorems.hex_2d.hex_28.Thm_Formalism_FourierDecayAlt_P_SkewHermitianParts_exp_mem
import Theorems.hex_b2.hex_33.Thm_Formalism_QuantumDeterminants_WeylGroupFacts_uh_mul
import Theorems.hex_2c.hex_10.Thm_P2M_PI_MirrorSection__uh_mul_4992d70a4799
import Theorems.hex_64.hex_22.Thm_PI_QuotSetU_UnitaryGroupMassFormula_uh_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Matrix Filter Topology
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
theorem _root_.solution {x X : B.Mat k r} (hxG : x ∈ B.GV k r) (hX : B.inLie k r X) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • X) * x ∈ B.GV k r := WeylGroupFacts.uh_mul (Formalism.FourierDecayAlt.P.B5.exp_mem hX t) hxG
end Formalism.FourierDecayAlt.P.CutMP.SmoothTransferRegularity.FExpL
