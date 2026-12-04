-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.partialDerivBar_commute_nabs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:48:07.871943+00:00
-- url     : https://prove2.me/submissions/89ddf15b-c28e-4186-8fe1-399216933683

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_73.hex_9f.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_mul
import Theorems.hex_32.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_multiplierPair_zero
import Theorems.hex_c0.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx1_smul_fnP
import Theorems.hex_ea.hex_b9.Thm_Formalism_FourierDecayAlt_P_MAx1_mk_comm
import Theorems.hex_de.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx1_comm_eu
import Theorems.hex_bf.hex_01.Thm_Formalism_FourierDecayAlt_P_MAx1_zeta_free_of_variable
import Theorems.hex_c7.hex_97.Thm_Formalism_FourierDecayAlt_P_MAx1_zf_zb
import Theorems.hex_e3.hex_f1.Thm_Formalism_FourierDecayAlt_P_MAx1_zf_zi
import Theorems.hex_21.hex_da.Thm_Formalism_FourierDecayAlt_P_MAx1_zf_zbi
import Theorems.hex_5a.hex_25.Thm_Formalism_FourierDecayAlt_P_MAx1_zf_ggi
import Theorems.hex_c2.hex_43.Thm_P2M_Formalism_FourierDecayAlt_P_MAx1_zf_mul__560d899203d6
import Theorems.hex_fa.hex_c4.Thm_Formalism_FourierDecayAlt_P_MAx1_zf_smul
import Theorems.hex_e3.hex_3b.Thm_Formalism_FourierDecayAlt_P_MAx1_partialDerivBar_mul_fn
import Theorems.hex_fd.hex_9c.Thm_Formalism_FourierDecayAlt_P_Mx2_comm_eu
import Theorems.hex_b1.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx2_mk_comm
import Theorems.hex_3c.hex_f0.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_mul
import Theorems.hex_d1.hex_ad.Thm_Formalism_FourierDecayAlt_P_Mx2_multiplierPair_zero
import Theorems.hex_d6.hex_f9.Thm_Formalism_FourierDecayAlt_P_Mx2_partialDerivBar_mul_fn
import Theorems.hex_75.hex_44.Thm_Formalism_FourierDecayAlt_P_Mx2_smul_fnP
import Theorems.hex_b1.hex_0d.Thm_Formalism_FourierDecayAlt_P_Mx2_zeta_free_of_variable
import Theorems.hex_0a.hex_b8.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_ggi
import Theorems.hex_87.hex_31.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_smul
import Theorems.hex_e2.hex_0a.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_zb
import Theorems.hex_77.hex_df.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_zbi
import Theorems.hex_93.hex_23.Thm_Formalism_FourierDecayAlt_P_Mx2_zf_zi
import Theorems.hex_de.hex_0a.Thm_Formalism_FourierDecayAlt_P_Mx4_comm_eu
import Theorems.hex_23.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx4_mk_comm
import Theorems.hex_2b.hex_0c.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_mul
import Theorems.hex_0c.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx4_multiplierPair_zero
import Theorems.hex_fd.hex_f4.Thm_Formalism_FourierDecayAlt_P_Mx4_smul_fnP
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
theorem _root_.solution (l : Fin r) (a : ℝ) : D.pbP l * nabsE D a TT = nabsE D a TT * D.pbP l := by
  unfold nabsE
  rw [DAlg.zP, DAlg.ggiP, multiplierPair_mul, smul_fnP, mul_add, add_mul, partialDerivBar_mul_fn hL,
    ((zf_smul _ (zf_mul' hL (zeta_free_of_variable hL) (zf_ggi hL))) l).2, ((zf_smul _ (zf_mul' hL (zf_zb hL) (zf_ggi hL))) l).1, multiplierPair_zero,
    add_zero, mul_neg, neg_mul]
  congr 2
  apply mk_comm
  · exact comm_eu hL _ _ _ (zf_zbi hL l).2
  · rw [neg_mul_neg, neg_mul_neg]; exact comm_eu hL _ _ _ (zf_zi hL l).1
end Formalism.FourierDecayAlt.P.MAx1
