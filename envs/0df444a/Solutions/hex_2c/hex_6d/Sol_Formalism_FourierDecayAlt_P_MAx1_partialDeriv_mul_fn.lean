-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.partialDeriv_mul_fn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:00.558183+00:00
-- url     : https://prove2.me/submissions/f5411daa-5bcf-4db4-817b-605defddac7c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_3b.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx1_der_fn
import Theorems.hex_b2.hex_5c.Thm_Formalism_FourierDecayAlt_P_MAx1_partialDeriv_def
import Theorems.hex_e0.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx2_der_fn
import Theorems.hex_cf.hex_7d.Thm_Formalism_FourierDecayAlt_P_Mx2_partialDeriv_def
import Theorems.hex_be.hex_1e.Thm_Formalism_FourierDecayAlt_P_Mx4_der_fn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1
open Formalism.FourierDecayAlt Finset Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.W Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable {r : ℕ} (D : DAlg r)
variable {D} {TT : ℝ} (hL : D.Laws TT)
include hL
namespace Formalism.FourierDecayAlt.P.MAx1
theorem _root_.solution (l : Fin r) (f fb : D.R) :
    D.pP l * D.fnP f fb = D.fnP f fb * D.pP l + D.fnP (D.ev (M.vc l) f) (D.ev (M.vcb l) fb) := by
  rw [partialDeriv_def, der_fn hL, one_mul, one_mul]
end Formalism.FourierDecayAlt.P.MAx1
