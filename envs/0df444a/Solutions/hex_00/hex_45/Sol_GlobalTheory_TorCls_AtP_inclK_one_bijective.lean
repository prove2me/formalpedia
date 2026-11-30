-- Prove2me | solution 1 for GlobalTheory.TorCls.AtP.inclK_one_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:38.035163+00:00
-- url     : https://prove2.me/submissions/68b46a5a-7ade-402f-8584-7c33a0dd8f47

import Mathlib
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormGroupToPadicPointsDegreeOneEqUnitaryPoints
import Definitions.hex_65.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQrOneBijective
import Theorems.hex_b2.hex_ac.Thm_GlobalTheory_TorCls_AtP_algebraMap_qr_one_bijective
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.TorCls
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.TorCls GlobalTheory.TorCls.AtP
variable {p : ℕ} [Fact p.Prime]
namespace GlobalTheory.TorCls.AtP
theorem _root_.solution (K : IntermediateField ℚ_[p] (PadicAlgCl p)) :
    Function.Bijective (inclK p K 1) := by
  let e : ℚ_[p] ≃ₐ[ℚ_[p]] Qr p 1 := AlgEquiv.ofBijective (Algebra.ofId ℚ_[p] (Qr p 1)) algebraMap_qr_one_bijective
  let E : K ≃ₐ[ℚ_[p]] KQ p K 1 :=
    (Algebra.TensorProduct.rid ℚ_[p] ℚ_[p] K).symm.trans (Algebra.TensorProduct.congr AlgEquiv.refl e)
  have h : ∀ a, inclK p K 1 a = E a := by
    intro a
    change a ⊗ₜ[ℚ_[p]] (1 : Qr p 1) = Algebra.TensorProduct.congr AlgEquiv.refl e ((Algebra.TensorProduct.rid ℚ_[p] ℚ_[p] K).symm a)
    rw [Algebra.TensorProduct.rid_symm_apply, Algebra.TensorProduct.congr_apply, Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have : (inclK p K 1 : K → KQ p K 1) = E := funext h
  rw [this]; exact E.bijective
end GlobalTheory.TorCls.AtP
