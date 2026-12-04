-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.commutator_t22_m
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T10:23:11.539585+00:00
-- url     : https://prove2.me/submissions/39f5d424-35d5-4014-ad76-1e55f40fae9c

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_f8.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_star_t22
import Theorems.hex_f0.hex_07.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_good_star
import Theorems.hex_db.hex_f0.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_lowering_relation_diagonal_left
import Theorems.hex_58.hex_b0.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_t22
import Theorems.hex_5d.hex_3d.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_lA
import Theorems.hex_09.hex_80.Thm_Formalism_FourierDecayAlt_P_Mx5_star_t22
import Theorems.hex_86.hex_d6.Thm_Formalism_FourierDecayAlt_P_Mx6_good_star
import Theorems.hex_fc.hex_1f.Thm_Formalism_FourierDecayAlt_P_Mx6_lowering_relation_diagonal_left
import Theorems.hex_ee.hex_0a.Thm_Formalism_FourierDecayAlt_P_Mx6_star_lA
import Theorems.hex_97.hex_21.Thm_Formalism_FourierDecayAlt_P_Mx6_star_t22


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
open Matrix Finset Polynomial
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
theorem _root_.solution (u v : ℂ) (hu : Good P u) (hv : Good P v) :
    (u - v) • (t22 P D u * mt P D v - mt P D v * t22 P D u) = (mt P D u - mt P D v) * t22 P D u := by
  have h := congrArg star (lowering_relation_diagonal_left P D (star u) (star v) (good_star P hu) (good_star P hv))
  simp only [star_smul, star_sub, star_mul, star_neg, star_star, star_t22, star_lA] at h
  simp only [mul_sub, sub_mul, smul_sub] at h ⊢
  linear_combination (norm := module) (-1 : ℂ) • h
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
