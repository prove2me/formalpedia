-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D7.compB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:21:33.43962+00:00
-- url     : https://prove2.me/submissions/dcb74658-5456-4770-996d-68b4c0e0f2d7

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_78.hex_fd.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_weighted_sum_difference_identity
import Theorems.hex_ed.hex_f2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_constant_eq_shift
import Theorems.hex_06.hex_02.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_sc
import Theorems.hex_d7.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_kap_comm_nab
import Theorems.hex_85.hex_fd.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_xC_eq
import Theorems.hex_c4.hex_0a.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_shift_x_identity
import Theorems.hex_6b.hex_5e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_lowering_constant_eq_shift
import Theorems.hex_2a.hex_2e.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_weighted_sum_difference_identity
import Theorems.hex_db.hex_d3.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_mul_assoc_commute_middle
import Theorems.hex_79.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_absCombo
import Theorems.hex_2f.hex_fd.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_weighted_sum_difference_identity
import Theorems.hex_98.hex_6b.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_constant_eq_shift
import Theorems.hex_35.hex_15.Thm_Formalism_FourierDecayAlt_P_Mx7_absCombo
import Theorems.hex_6b.hex_f8.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_nab
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_b0.hex_f3.Thm_Formalism_FourierDecayAlt_P_Mx7_lowering_constant_eq_shift
import Theorems.hex_fa.hex_e9.Thm_Formalism_FourierDecayAlt_P_Mx7_mul_assoc_commute_middle
import Theorems.hex_80.hex_73.Thm_Formalism_FourierDecayAlt_P_Mx7_shift_x_identity
import Theorems.hex_c6.hex_82.Thm_Formalism_FourierDecayAlt_P_Mx7_weighted_sum_difference_identity
import Theorems.hex_49.hex_30.Thm_Formalism_FourierDecayAlt_P_Mx7_xC_eq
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
theorem _root_.solution (hSc : SSScalar) (hSh : SSShift) (hN : NabSS) (hR : RhoUp) (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)] (u v : ℂ) (l : ℕ)
    (hl : l ∈ Icc 1 (P.k - 1)) :
    (ggA P D * xA P D u * l0A P D u) * (SS P D l * kap P D fun π => xEx P {l} π v) +
      (SS P D l * kap P D fun π => xEx P {l} π u) * (ggA P D * xA P D v * l0A P D v) =
    (ggA P D * xA P D v * l0A P D v) * (SS P D l * kap P D fun π => xEx P {l} π u) +
      (SS P D l * kap P D fun π => xEx P {l} π v) * (ggA P D * xA P D u * l0A P D u) := by
  have hNS := (hN P D l hl).1
  have hbS : (zbA P D * ggiA P D) * SS P D l = SS P D l * (zbA P D * ggiA P D) :=
    ((hSc P D l D.zbP).mul_right (hSc P D l (D.ggiP P.TT))).eq.symm
  have hSG : SS P D l * ggA P D = ggA P D * SS P D l := (hSc P D l (D.ggP P.TT)).eq
  have cE : ∀ w : ℂ, Commute (kap P D fun π => xEx P {l} π w) (nabA P D) ∧
      Commute (kap P D fun π => xEx P {l} π w) (zbA P D * ggiA P D) ∧
      (kap P D fun π => xEx P {l} π w) * ggA P D = ggA P D * kap P D fun π => xEx P {l} π w := fun w =>
    ⟨kap_comm_nab P D _, (kap_comm_sc P D _ _).mul_right (kap_comm_sc P D _ _), (kap_comm_sc P D _ _).eq⟩
  rw [lowering_constant_eq_shift, lowering_constant_eq_shift,
    weighted_sum_difference_identity _ _ _ _ _ _ _ hNS hbS (shift_x_identity hSh hR P D l hl u) hSG (cE v).1 (cE v).2.1,
    weighted_sum_difference_identity _ _ _ _ _ _ _ hNS hbS (shift_x_identity hSh hR P D l hl v) hSG (cE u).1 (cE u).2.1,
    mul_assoc_commute_middle _ _ _ _ _ (cE u).2.2, mul_assoc_commute_middle _ _ _ _ _ (cE v).2.2, ← mul_add, ← mul_add]
  refine congrArg (fun t => SS P D l * ggA P D * t) ?_
  unfold xA
  rw [← map_mul, ← map_mul, ← map_mul, ← map_mul]
  apply absCombo
  · funext π
    simp only [Pi.add_apply, Pi.mul_apply]
    rw [xC_eq P π u l hl, xC_eq P π v l hl]; ring
  · funext π
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    rw [xC_eq P π u l hl, xC_eq P π v l hl]; ring
end Formalism.FourierDecayAlt.P.MAx1.D7
