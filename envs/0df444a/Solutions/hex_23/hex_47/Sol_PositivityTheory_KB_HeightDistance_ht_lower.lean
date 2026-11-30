-- Prove2me | solution 1 for PositivityTheory.KB.HeightDistance.ht_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:21:09.32104+00:00
-- url     : https://prove2.me/submissions/344b093c-82b5-4250-b880-b85913555483

import Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
import Definitions.hex_c3.hex_17.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_ContinuousHt
import Theorems.hex_64.hex_ad.Thm_PositivityTheory_KB_HeightDistance_lm_prod_le
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_04.hex_cb.Thm_PositivityTheory_KB_HeightDistance_lm_iv_pos
import Theorems.hex_33.hex_a7.Thm_PositivityTheory_KB_HeightDistance_lm_tp_pos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv


section
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
private theorem re_star_dotProduct_self_eq_nsq (v : Fin N → ℂ) : (star v ⬝ᵥ v).re = nsq v := by
  unfold nsq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
private theorem actL_one_eq_hB_iv (x : Gp L N) : actL x (one L N) = hB (iv x) := by
  apply Subtype.ext
  funext w
  show (((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᴴ * 1 *
      (((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) =
    (((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      (((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
  rw [Matrix.mul_one]
private theorem lam_hB_eq_lm (B : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) : lam (hB B) = lm B := by
  unfold lam lm
  refine iInf_congr fun y => ?_
  show qR (hB B) (toR y.1) = tv B y.1
  unfold qR tv
  refine Finset.sum_congr rfl fun w _ => ?_
  show (star (toR y.1 w) ⬝ᵥ ((B w)ᴴ * B w) *ᵥ toR y.1 w).re = nsq (B w *ᵥ toR y.1 w)
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec, re_star_dotProduct_self_eq_nsq]
private theorem dualH_hB_iv_eq_hB_tp (x : Gp L N) : dualH (hB (iv x)) = hB (tp x) := by
  apply Subtype.ext
  funext w
  show (((((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      (((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))⁻¹)ᵀ =
    ((x w : Matrix (Fin N) (Fin N) ℂ)ᵀ)ᴴ * (x w : Matrix (Fin N) (Fin N) ℂ)ᵀ
  have hinv : ((((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᴴ *
      (((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ))⁻¹ =
      (x w : Matrix (Fin N) (Fin N) ℂ) * (x w : Matrix (Fin N) (Fin N) ℂ)ᴴ := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ),
      Units.inv_mul, Matrix.one_mul, ← Matrix.conjTranspose_mul, Units.mul_inv,
      Matrix.conjTranspose_one]
  rw [hinv, Matrix.transpose_mul]
  rfl
private theorem ht_eq_inv_lm_iv_mul_lm_tp (x : Gp L N) : ht x = (lm (iv x) * lm (tp x))⁻¹ := by
  unfold ht
  rw [actL_one_eq_hB_iv, dualH_hB_iv_eq_hB_tp, lam_hB_eq_lm, lam_hB_eq_lm]
end PositivityTheory.KB.HeightDistance
end
end

set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT
open scoped ComplexOrder
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
namespace PositivityTheory.KB.HeightDistance
theorem _root_.solution [IsTotallyComplex L] (hN : 1 ≤ N) :
    ∃ c, 0 < c ∧ ∀ x : Gp L N, c ≤ ht x := by
  refine ⟨(max 1 ((I0 L N : ℝ) ^ 2))⁻¹, by positivity, fun x => ?_⟩
  have ha := lm_iv_pos hN x
  have hb := lm_tp_pos hN x
  rw [ht_eq_inv_lm_iv_mul_lm_tp]
  exact inv_anti₀ (mul_pos ha hb) (lm_prod_le hN x)
end PositivityTheory.KB.HeightDistance
