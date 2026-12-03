-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.compA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:07:37.586586+00:00
-- url     : https://prove2.me/submissions/f11c9997-a764-497e-b3a9-e2dbf194dbe8

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_ed.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_constant_eq_shift
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_d7.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_nab
import Theorems.hex_90.hex_fb.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_kap
import Theorems.hex_6b.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lowering_constant_eq_shift
import Theorems.hex_63.hex_61.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absW
import Theorems.hex_2d.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absA
import Theorems.hex_45.hex_56.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absNb
import Theorems.hex_49.hex_82.Thm_Formalism_FourierDecayAlt_P_Fr6_mG
import Theorems.hex_44.hex_d6.Thm_Formalism_FourierDecayAlt_P_Fr6_mGi
import Theorems.hex_ed.hex_74.Thm_Formalism_FourierDecayAlt_P_Fr9_mG
import Theorems.hex_dc.hex_2e.Thm_Formalism_FourierDecayAlt_P_Fr9_mGi
import Theorems.hex_98.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_constant_eq_shift
import Theorems.hex_db.hex_1b.Thm_Formalism_FourierDecayAlt_P_Mx7_absA
import Theorems.hex_6c.hex_94.Thm_Formalism_FourierDecayAlt_P_Mx7_absNb
import Theorems.hex_f9.hex_bb.Thm_Formalism_FourierDecayAlt_P_Mx7_absW
import Theorems.hex_c0.hex_ca.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_kap
import Theorems.hex_6b.hex_f8.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_nab
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_b0.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_constant_eq_shift
import Theorems.hex_b6.hex_19.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_kap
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
theorem _root_.solution (hLN : LevNab) (hLF : LevFns) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (u v : ℂ) :
    (ggA P D * xA P D u * l0A P D u) * (ggA P D * xA P D v * l0A P D v) =
      (ggA P D * xA P D v * l0A P D v) * (ggA P D * xA P D u * l0A P D u) := by
  obtain ⟨_, _, hNzb, _, hNG, hNGi, _⟩ := hLN P D
  obtain ⟨hcomm, _, _, _, _, _, hGGi, hGiG, _⟩ := hLF P D
  have mzb : zbA P D ∈ fnsA P D := by unfold fnsA; simp
  have mG : ggA P D ∈ fnsA P D := by unfold fnsA; simp
  have mGi : ggiA P D ∈ fnsA P D := by unfold fnsA; simp
  have hGb : ggA P D * (zbA P D * ggiA P D) = zbA P D := by
    rw [← mul_assoc, hcomm _ mG _ mzb, mul_assoc, hGGi, mul_one]
  have hbG : (zbA P D * ggiA P D) * ggA P D = ggA P D * (zbA P D * ggiA P D) := by
    rw [hGb, mul_assoc, hGiG, mul_one]
  have hNb : nabA P D * (zbA P D * ggiA P D) = (zbA P D * ggiA P D) * nabA P D - (zbA P D * ggiA P D) * (zbA P D * ggiA P D) :=
    absNb _ _ _ hNzb hNGi (hcomm _ mGi _ mzb)
  have cX : ∀ w : ℂ, Commute (xA P D w) (ggA P D) ∧ Commute (xA P D w) (zbA P D * ggiA P D) ∧ Commute (xA P D w) (nabA P D) ∧
      Commute (xA P D w) (zbA P D) := fun w =>
    ⟨kap_comm_sc P D _ _, (kap_comm_sc P D _ _).mul_right (kap_comm_sc P D _ _), kap_comm_nab P D _, kap_comm_sc P D _ _⟩
  have hXX : xA P D u * xA P D v = xA P D v * xA P D u := (kap_comm_kap P D _ _).eq
  rw [lowering_constant_eq_shift, lowering_constant_eq_shift,
    absA _ _ _ _ _ _ hNG hbG (cX v).1 (cX v).2.1 (cX v).2.2.1 (cX v).2.2.2,
    absA _ _ _ _ _ _ hNG hbG (cX u).1 (cX u).2.1 (cX u).2.2.1 (cX u).2.2.2,
    absW _ _ _ _ hGb hNb, absW _ _ _ _ hGb hNb, hXX,
    add_comm (u + 1 / 2) (v + 1 / 2), mul_comm (u + 1 / 2) (v + 1 / 2)]
end Formalism.FourierDecayAlt.P.MAx1.D7
