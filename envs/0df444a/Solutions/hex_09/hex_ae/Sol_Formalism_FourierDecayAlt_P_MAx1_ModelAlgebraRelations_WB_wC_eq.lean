-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB.wC_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:06:51.585328+00:00
-- url     : https://prove2.me/submissions/82c6da31-dd0c-41e8-986a-df352056dbd5

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_c5.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_good1
import Theorems.hex_5b.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_weight_model_identity
import Theorems.hex_ea.hex_87.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_q_eval
import Theorems.hex_28.hex_c4.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_good1
import Theorems.hex_ac.hex_45.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_WB_x_eval_shift_prod
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_85.hex_5d.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_good1
import Theorems.hex_0e.hex_cd.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_q_eval
import Theorems.hex_ab.hex_5a.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_weight_model_identity
import Theorems.hex_f9.hex_ed.Thm_Formalism_FourierDecayAlt_P_Mx6_WB_x_eval_shift_prod
import Theorems.hex_05.hex_3b.Thm_Formalism_FourierDecayAlt_P_Mx6_good1
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB
open Matrix Finset Polynomial  Formalism.FourierDecayAlt
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB
theorem _root_.solution (P : Par) (hP : P.OK) (π : Ty P) (u : ℂ) (hu : Good P u) :
    wC P π u = qC P u / xC P π (u + 1) +
      ∑ l ∈ Icc 1 (P.k - 1), ((Nrm P l π : ℝ) : ℂ) * xEx P {l} π u / (u + (rho P π l : ℂ) + 1) := by
  have e1 := (weight_model_identity P hP π).eval u
  have hx1 : ∏ i ∈ Icc 1 (P.k - 1), (u + (rc P π i + 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 (fun i hi => by rw [← add_assoc]; exact good1 hu π i hi)
  rw [q_eval] at e1
  rw [x_eval_shift_prod]
  show (wNum P π /ₘ coordinatePolynomial P π).eval u = _
  apply mul_right_cancel₀ hx1
  rw [e1, add_mul, div_mul_cancel₀ _ hx1, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [← Finset.mul_prod_erase (Icc 1 (P.k - 1)) (fun i => u + (rc P π i + 1)) hl]
  have a1 := good1 hu π l hl
  have a2 : u + (rc P π l + 1) = u + rc P π l + 1 := by ring
  have a3 : xEx P {l} π u = ∏ j ∈ (Icc 1 (P.k - 1)).erase l, (u + rc P π j) := by
    unfold xEx rc
    rw [Finset.sdiff_singleton_eq_erase]
  have a4 : (rho P π l : ℂ) = rc P π l := rfl
  rw [a2, a3, a4]
  field_simp
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.WB
