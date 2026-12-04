-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.mA_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:40:15.0004+00:00
-- url     : https://prove2.me/submissions/79314a2b-04d2-42a5-829e-fd54d6020ecb

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_69.hex_df.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sc
import Theorems.hex_4f.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_kap
import Theorems.hex_41.hex_7a.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_sss_sc
import Theorems.hex_41.hex_2b.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_sss_shift
import Theorems.hex_1b.hex_eb.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_ggi
import Theorems.hex_a1.hex_29.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_rho_up_same
import Theorems.hex_44.hex_b6.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_l0_shift
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_15.hex_b8.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sc
import Theorems.hex_8f.hex_ee.Thm_Formalism_FourierDecayAlt_P_Mx5_rho_up_same
import Theorems.hex_00.hex_a9.Thm_Formalism_FourierDecayAlt_P_Mx5_sss_sc
import Theorems.hex_e9.hex_8e.Thm_Formalism_FourierDecayAlt_P_Mx5_sss_shift
import Theorems.hex_52.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx5_star_ggi
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_c4.hex_dd.Thm_Formalism_FourierDecayAlt_P_Mx5_star_l0_shift
import Theorems.hex_0a.hex_99.Thm_Formalism_FourierDecayAlt_P_Mx6_kap_sc
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_de.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_star_kap
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open  Formalism.FourierDecayAlt Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D5
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.D5
theorem _root_.solution (Y : ℂ) (hY : star Y = Y) : mA P D Y = star (lA P D (Y - 1)) := by
  unfold mA lA
  rw [star_add, star_l0_shift P D Y hY, star_mul, star_ggi, star_sum]
  congr 1
  have h : ∀ j ∈ Icc 1 (P.k - 1), star ((kap P D fun π => (Y - 1 + (rho P π j : ℂ))⁻¹) * SS P D j) =
      (kap P D fun π => (Y + (rho P π j : ℂ))⁻¹) * star (SS P D j) := by
    intro j hj
    rw [star_mul, star_kap]
    refine sss_shift P D j _ _ fun π π' h => ?_
    rw [rho_up_same P hj h, star_inv₀, star_add, star_sub, star_one, hY, Complex.star_def,
      Complex.conj_ofReal]
    congr 1; push_cast; ring
  rw [sum_congr rfl h]
  exact (Commute.sum_left _ _ _ fun j _ => (kap_sc P D _ _).mul_left (sss_sc P D j _)).eq.symm
end Formalism.FourierDecayAlt.P.MAx1.D5
