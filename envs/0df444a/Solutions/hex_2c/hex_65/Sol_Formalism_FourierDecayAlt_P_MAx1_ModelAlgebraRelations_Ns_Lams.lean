-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.Ns_Lams
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T09:54:45.333158+00:00
-- url     : https://prove2.me/submissions/58520a0f-d49a-4afe-bd4a-0ea8961ebf73

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_88.hex_47.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_Lam
import Theorems.hex_5b.hex_bc.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_cz_sc
import Theorems.hex_7d.hex_58.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_Lams_sc
import Theorems.hex_50.hex_32.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_N
import Theorems.hex_12.hex_d9.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_star_cc
import Theorems.hex_fe.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_N_Lam
import Theorems.hex_cb.hex_7d.Thm_Formalism_FourierDecayAlt_P_Mx6_Lams_sc
import Theorems.hex_09.hex_83.Thm_Formalism_FourierDecayAlt_P_Mx6_N_Lam
import Theorems.hex_6b.hex_98.Thm_Formalism_FourierDecayAlt_P_Mx6_cz_sc
import Theorems.hex_af.hex_23.Thm_Formalism_FourierDecayAlt_P_Mx6_star_Lam
import Theorems.hex_6d.hex_4e.Thm_Formalism_FourierDecayAlt_P_Mx6_star_N
import Theorems.hex_01.hex_08.Thm_Formalism_FourierDecayAlt_P_Mx6_star_cc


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
theorem _root_.solution (hS : NabSS) (u : ℂ) : nabsA P D * Lams P D u = Lams P D u * nabsA P D + cz P D * Lams P D u := by
  have h := congrArg star (N_Lam P D hS (star u))
  rw [star_mul, star_sub, star_mul, star_mul, star_Lam, star_N, star_cc] at h
  rw [h, cz_sc, Lams_sc]; abel
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations
