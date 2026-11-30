-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Fr6.L_mat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T04:41:07.353938+00:00
-- url     : https://prove2.me/submissions/d87d9c58-d08d-46f7-a91f-50a7291a3b3f

import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_54.hex_86.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TransferMatrixFactorization
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a2.hex_0e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbedLoweringConstant
import Theorems.hex_c8.hex_27.Thm_Formalism_FourierDecayAlt_P_Fr6_matrix2_congr
import Theorems.hex_11.hex_6f.Thm_Formalism_FourierDecayAlt_P_Fr6_entA
import Theorems.hex_58.hex_46.Thm_Formalism_FourierDecayAlt_P_Fr6_entE
import Theorems.hex_ca.hex_85.Thm_Formalism_FourierDecayAlt_P_Fr6_entC
import Theorems.hex_bc.hex_a4.Thm_Formalism_FourierDecayAlt_P_Fr6_entD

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
theorem _root_.solution (D : ℂ) (hD : D ≠ 0) (hD1 : D - 1 ≠ 0)
    (zi zbi G β κ lam l0 ea e dd t xa xai la l η F τ s T : B)
    (hl0 : l0 = lam - D • β) (he : e = ea + D • dd) (hla : la = lam + κ * ea) (hl : l = l0 + κ * e)
    (hη : η = -β + κ * dd)
    (hτ : F * τ = T * F) (hs : F * s = T * l * F)
    (hTzi : T * zi = zi * T) (hTw : T * (zbi * G) = zbi * G * T)
    (c1 : la * T = T * (la + η)) (c3 : (l + η) * la = (la + η) * l) (hconj : xai * e * xa = e + dd)
    (hlzi : lam * zi = zi * lam + zi * zi) (hβzi : β * zi = zi * β) (hκzi : κ * zi = zi * κ)
    (heazi : ea * zi = zi * ea) (hddzi : dd * zi = zi * dd) (htzi : t * zi = zi * t)
    (hκw : κ * (zbi * G) = zi) (hz : zi + κ * t = β)
    (hlw : lam * (zbi * G) = zbi * G * (lam - β)) (hβw : β * (zbi * G) = zbi * G * β)
    (hκw' : κ * (zbi * G) = zbi * G * κ) (heaw : ea * (zbi * G) = zbi * G * ea)
    (hddw : dd * (zbi * G) = zbi * G * dd) :
    (!![zi, 0; 0, zbi] * !![1, 0; G * la, G]) *
        (!![F, 0; 0, F] * ((D - 1)⁻¹ • !![(D - 1) • s, -τ; 0, D • s])) =
      !![T, 0; 0, T] * (!![(D / (D - 1)) • 1, 0; 0, 1] *
        (!![l0 + κ * (e - dd + t), κ * (-(D⁻¹ • 1)); 0, l0 + κ * (xai * e * xa)] *
        ((!![zi, 0; 0, zbi] * !![1, 0; G * la, G]) * !![F, 0; 0, F]))) := by
  have hlη : l = la + D • η := by
    subst hl hla hη he hl0
    ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))
  have hA := entA D hD hD1 zi (zbi * G) β κ lam l0 ea e dd t la l hl0 he hla hl hlzi hβzi hκzi heazi hddzi htzi hκw hz
  have hE := entE D (zbi * G) β κ lam l0 ea e dd xa xai l η hl0 he hl hη hconj hlw hβw hκw' heaw hddw
  have hC := entC D hD1 (zbi * G) la l η T _ hlη c1 hTw hE
  have hDD := entD (zbi * G) la l η T _ c1 c3 hTw hE
  simp only [Matrix.mul_fin_two, Matrix.smul_of, Matrix.smul_cons, Matrix.smul_empty]
  refine matrix2_congr ?_ ?_ ?_ ?_
  · linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) zi * hs - T * hA * F - hTzi * l * F
  · linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) -(D - 1)⁻¹ • (zi * hτ) + (D - 1)⁻¹ • (T * hκw * F) + (D - 1)⁻¹ • (hTzi * F)
  · linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) zbi * G * la * hs + hDD * F
  · linear_combination (norm := ((try simp only [mul_assoc, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, neg_mul, mul_neg, mul_one, one_mul, smul_add, smul_sub, smul_neg, smul_smul, mul_zero, zero_mul, add_zero, zero_add, smul_zero, sub_zero, zero_sub, neg_neg, neg_zero, Algebra.algebraMap_eq_smul_one]); (match_scalars <;> first | ring1 | (field_simp; ring1) | field_simp))) -(D - 1)⁻¹ • (zbi * G * la * hτ) + ((D - 1)⁻¹ * D) • (zbi * G * hs) + hC * F
end Formalism.FourierDecayAlt.P.Fr6
