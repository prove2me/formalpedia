-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.nab_ggi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:22:07.196693+00:00
-- url     : https://prove2.me/submissions/17fd821f-1da2-460e-886c-9cf778bb3c9f

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_73.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_mul
import Theorems.hex_f4.hex_ee.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_neg
import Theorems.hex_fa.hex_99.Thm_Formalism_FourierDecayAlt_P_MAx1_ev_inv
import Theorems.hex_20.hex_dc.Thm_Formalism_FourierDecayAlt_P_MAx1_euler_GG_z
import Theorems.hex_80.hex_e8.Thm_Formalism_FourierDecayAlt_P_MAx1_euler_gg_zb
import Theorems.hex_3b.hex_c0.Thm_Formalism_FourierDecayAlt_P_MAx1_nabE_fn
import Theorems.hex_4f.hex_82.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_GG_z
import Theorems.hex_24.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx2_euler_gg_zb
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_95.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_neg
import Theorems.hex_cd.hex_11.Thm_Formalism_FourierDecayAlt_P_Mx2_nabE_fn
import Theorems.hex_d8.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx4_euler_GG_z
import Theorems.hex_2c.hex_93.Thm_Formalism_FourierDecayAlt_P_Mx4_euler_gg_zb
import Theorems.hex_2b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_mul
import Theorems.hex_99.hex_84.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_neg
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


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
theorem _root_.solution (a : ℝ) : nabE D a TT * D.ggiP TT = D.ggiP TT * nabE D a TT - D.zbP * D.ggiP TT * D.ggiP TT := by
  rw [DAlg.ggiP, nabE_fn hL, ev_inv hL _ _ hL.unit_gg, ev_inv hL _ _ hL.unit_gg, euler_GG_z hL, euler_gg_zb hL,
    DAlg.zbP, multiplierPair_mul, multiplierPair_mul, sub_eq_add_neg, multiplierPair_neg]
  congr 2
  · linear_combination (-(D.inv (D.gg TT) * D.inv (D.gg TT) * D.x M.vzb)) * hz hL
  · linear_combination (-(D.inv (D.gg TT) * D.inv (D.gg TT) * D.x M.vz)) * hzb hL
end Formalism.FourierDecayAlt.P.MAx1
