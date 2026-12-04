-- Prove2me | solution 1 for P2M_Formalism_FourierDecayAlt_P_MAx1_D7_modY1__2199499378a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:40:43.053525+00:00
-- url     : https://prove2.me/submissions/5dc35fd9-f36e-476b-b082-7d3c4d4133b3

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_8c.hex_ac.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_fn_comm
import Theorems.hex_41.hex_5f.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kappa_commute_raising_constant
import Theorems.hex_15.hex_7d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_raising_constant_eq_shift
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_e4.hex_65.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lowering_intertwine_gamma
import Theorems.hex_16.hex_4a.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absLG3
import Theorems.hex_80.hex_46.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_fn_comm
import Theorems.hex_d3.hex_0b.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_mA_eq
import Theorems.hex_2d.hex_68.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_raising_constant_eq_shift
import Theorems.hex_9d.hex_b8.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_sc_Um
import Theorems.hex_fb.hex_31.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_upper_shift_commute_coordinate
import Theorems.hex_71.hex_b1.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kappa_commute_raising_constant
import Theorems.hex_c7.hex_98.Thm_Formalism_FourierDecayAlt_P_Fr5_fn_comm
import Theorems.hex_3a.hex_13.Thm_Formalism_FourierDecayAlt_P_Fr6_fn_comm
import Theorems.hex_d1.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx5_fn_comm
import Theorems.hex_52.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx5_kappa_commute_raising_constant
import Theorems.hex_3f.hex_36.Thm_Formalism_FourierDecayAlt_P_Mx6_raising_constant_eq_shift
import Theorems.hex_76.hex_73.Thm_Formalism_FourierDecayAlt_P_Mx7_absLG3
import Theorems.hex_57.hex_49.Thm_Formalism_FourierDecayAlt_P_Mx7_fn_comm
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_a4.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx7_kappa_commute_raising_constant
import Theorems.hex_7c.hex_e1.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_intertwine_gamma
import Theorems.hex_a4.hex_a2.Thm_Formalism_FourierDecayAlt_P_Mx7_mA_eq
import Theorems.hex_e7.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx7_raising_constant_eq_shift
import Theorems.hex_df.hex_35.Thm_Formalism_FourierDecayAlt_P_Mx7_sc_Um
import Theorems.hex_0f.hex_34.Thm_Formalism_FourierDecayAlt_P_Mx7_upper_shift_commute_coordinate
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.D7
open  Formalism.FourierDecayAlt Finset
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
namespace Formalism.FourierDecayAlt.P.MAx1.D7
theorem _root_.solution (hSc : SSScalar) (hSh : SSShift) (hR : RhoUp) (hLF : LevFns) (hLNs : LevNabs) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (Y : ℂ)
    (h0 : ∀ π, xC P π Y ≠ 0) (h1 : ∀ π, xC P π (Y + 1) ≠ 0) :
    mA P D (Y + 1) * t22 P D Y = t22 P D Y * mA P D Y := by
  obtain ⟨_, _, _, _, _, _, hGGi, hGiG, _⟩ := hLF P D
  obtain ⟨_, _, _, _, nG, _, _⟩ := hLNs P D
  have cGz : Commute (ggA P D) (zA P D) := fn_comm P D _ _ _ _
  have cGGi : Commute (ggA P D) (ggiA P D) := fn_comm P D _ _ _ _
  have hGb : ggA P D * (zA P D * ggiA P D) = zA P D := by rw [← mul_assoc, cGz.eq, mul_assoc, hGGi, mul_one]
  have hbG : (zA P D * ggiA P D) * ggA P D = ggA P D * (zA P D * ggiA P D) := (cGz.mul_right cGGi).eq.symm
  have hLG : m0A P D (Y + 1) * ggA P D = ggA P D * m0A P D Y := by
    rw [raising_constant_eq_shift, raising_constant_eq_shift]
    exact absLG3 _ _ _ _ nG hbG hGb _ _ (by ring)
  rw [mA_eq, mA_eq, t22]
  exact lowering_intertwine_gamma _ _ _ _ _ _ _ hLG (kappa_commute_raising_constant P D _ _) (upper_shift_commute_coordinate hSh hR P D Y h0 h1) (sc_Um hSc P D _ _)
    (kap_comm_sc P D _ _).symm cGGi
end Formalism.FourierDecayAlt.P.MAx1.D7
