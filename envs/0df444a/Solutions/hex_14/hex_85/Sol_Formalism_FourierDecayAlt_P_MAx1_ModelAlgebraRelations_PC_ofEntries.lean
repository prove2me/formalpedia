-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC.ofEntries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:45.681491+00:00
-- url     : https://prove2.me/submissions/35902442-23a2-4525-9655-ed1cd2633336

import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_51.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateCommuteRaisingConstant
import Theorems.hex_1d.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_kronecker_E1_E2_apply
import Theorems.hex_c9.hex_74.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_kronecker_embed_mul_apply
import Theorems.hex_cf.hex_b7.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_Pf_mul_apply
import Theorems.hex_cb.hex_d2.Thm_Formalism_FourierDecayAlt_P_MAx1_ModelAlgebraRelations_PC_mul_Pf_apply
import Theorems.hex_7a.hex_d4.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_Pf_mul_apply
import Theorems.hex_dd.hex_2d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_kronecker_E1_E2_apply
import Theorems.hex_21.hex_28.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_kronecker_embed_mul_apply
import Theorems.hex_43.hex_78.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_mul_Pf_apply
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_79.hex_b8.Thm_Formalism_FourierDecayAlt_P_Wd2_Pf_mul_apply
import Theorems.hex_81.hex_68.Thm_Formalism_FourierDecayAlt_P_Wd2_kronecker_E1_E2_apply
import Theorems.hex_6b.hex_0d.Thm_Formalism_FourierDecayAlt_P_Wd2_kronecker_embed_mul_apply
import Theorems.hex_dc.hex_4f.Thm_Formalism_FourierDecayAlt_P_Wd2_mul_Pf_apply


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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx1 Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC
open Matrix Finset Polynomial  Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.W
open Formalism.FourierDecayAlt.M hiding A sc kap pA pbA cA ciA cbA cbiA zA ziA zbA zbiA ggA ggiA nabA nabsA IsModelLevel SS l0A m0A xA weightedSumBis S12 S4 t22 t21 t12 t11 QQr eeA startM siteA FrameConcl Pr Op mulOp fnP mk cP ciP cbP cbiP zP ziP zbP zbiP ggP ggiP pP pbP dzP dzbP gg coord euler lA mA fnsA zfnsA sitesFrom QQlev LevFns LevP LevPb LevPP LevNab LevNabs StarGens SSScalar SSShift SSNorm SSComm SSMixed NabSS Curvature QQNormal QQHerm QQRTTEntries QQRTT QQRTTOfEntries QQDet T21Commute QQLeading QQZeta StartIsStart StartOK LevelExists LevelStar SitesOKM ChainM LowerCommutes LowerStart StartIsStartAssemble StartAssemble LevelAssemble ModelFrame ModelAssemble CutAdm
open Formalism.FourierDecayAlt.MA
noncomputable section
variable (P : Par) (D : DAlg P.r) [Fact (D.Laws P.TT)]
namespace Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC
theorem _root_.solution : QQRTTOfEntries := by
  intro H P D _ hP Y Y'
  apply Matrix.ext
  rintro ⟨i, k⟩ ⟨j, l⟩
  rw [Matrix.mul_assoc, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.smul_apply, Pf_mul_apply, mul_Pf_apply, kronecker_E1_E2_apply, kronecker_E1_E2_apply, kronecker_embed_mul_apply,
    kronecker_embed_mul_apply]
  have h := H P D hP Y' Y i j k l
  rw [smul_sub] at h
  rw [sub_eq_sub_iff_sub_eq_sub]
  exact h
end Formalism.FourierDecayAlt.P.MAx1.ModelAlgebraRelations.PC
