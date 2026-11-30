-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.rel1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:14.689451+00:00
-- url     : https://prove2.me/submissions/79d64669-37d4-48f2-8766-6b35d002f124

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_e7.hex_2e.Thm_Formalism_FourierDecayAlt_P_Fr6_smul_cancel
import Theorems.hex_b1.hex_7a.Thm_Formalism_YangianSpanCharacter_P_smul_cancel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.YangianSpanCharacter.T Formalism.YangianSpanCharacter.Y Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Fr6
set_option linter.unusedSimpArgs false
variable {B : Type} [Ring B] [Algebra ℂ B]
namespace Formalism.FourierDecayAlt.P.Fr6
theorem _root_.solution {D : ℂ} (hD : D ≠ 0) (T m m' η : B) (hm : m' = m + D • η)
    (r1 : D • (T * m - m * T) = T * m - T * m') : m * T = T * (m + η) := by
  subst hm
  apply smul_cancel hD
  linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) -r1
end Formalism.FourierDecayAlt.P.Fr6
