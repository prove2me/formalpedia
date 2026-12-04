-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.D5.star_quartic_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:40:25.749942+00:00
-- url     : https://prove2.me/submissions/20ab70db-38e0-4394-9122-20252442b1d4

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_4f.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_kap
import Theorems.hex_66.hex_c1.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_xEx
import Theorems.hex_54.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_xEx_up
import Theorems.hex_36.hex_50.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_ss
import Theorems.hex_7a.hex_c2.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_kap_sss
import Theorems.hex_52.hex_58.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_ss
import Theorems.hex_11.hex_e2.Thm_Formalism_FourierDecayAlt_P_Mx5_kap_sss
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_f2.hex_3a.Thm_Formalism_FourierDecayAlt_P_Mx5_star_xEx
import Theorems.hex_d6.hex_d2.Thm_Formalism_FourierDecayAlt_P_Mx5_xEx_up
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_f4.hex_7c.Thm_Formalism_FourierDecayAlt_P_Mx6_xEx_up
import Theorems.hex_de.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_star_kap
import Theorems.hex_c9.hex_7b.Thm_Formalism_FourierDecayAlt_P_Mx7_xEx_up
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
theorem _root_.solution (Y : ℂ) : star (S4 P D Y) = S4 P D (star Y) := by
  unfold S4
  simp only [star_sum]
  rw [Finset.sum_comm' (s' := fun y => (Icc 1 (P.k - 1)).erase y) (t' := Icc 1 (P.k - 1))
    (fun x y => by
      simp only [mem_erase]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨b.symm, a⟩, c⟩, fun ⟨⟨a, b⟩, c⟩ => ⟨b, a.symm, c⟩⟩)]
  refine sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  rw [star_mul, star_mul, star_star, star_kap]
  simp only [star_xEx]
  rw [Finset.pair_comm l j]
  exact ((kap_sss P D j _ (xEx_up P j _ (by simp) _)).mul_right (kap_ss P D l _ (xEx_up P l _ (by simp) _))).eq
end Formalism.FourierDecayAlt.P.MAx1.D5
