-- Prove2me | solution 1 for GroundTheory.Global.eq_of_add_mul_genY_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:40:38.337688+00:00
-- url     : https://prove2.me/submissions/f16fce30-1ff8-40a5-8d74-5c02709c6bf1

import Mathlib
import Definitions.hex_86.hex_8e.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeGalois
import Definitions.hex_a4.hex_e8.Def_GroundTheory_GlobalFields_ComplexMultiplication_BaseChangeField
import Theorems.hex_b1.hex_1f.Thm_GroundTheory_Arith_Abelian_genY_not_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open Polynomial WeierstrassCurve IntermediateField GroundTheory.Arith.Abelian
open WeierstrassCurve.Affine (Point equation_iff)
universe u
namespace GroundTheory.Global
theorem _root_.solution {K : Type*} [Field K] {W : WeierstrassCurve K}
    {a b a' b' : W.toAffine.FunctionField} (ha : a ∈ K⟮genX W⟯) (hb : b ∈ K⟮genX W⟯)
    (ha' : a' ∈ K⟮genX W⟯) (hb' : b' ∈ K⟮genX W⟯)
    (h : a + b * genY W = a' + b' * genY W) : a = a' ∧ b = b' := by
  by_cases hbb : b = b'
  · subst hbb
    exact ⟨add_right_cancel h, rfl⟩
  · exfalso
    apply genY_not_mem W
    have hne : b - b' ≠ 0 := sub_ne_zero.mpr hbb
    have e : genY W = (a' - a) / (b - b') := by
      rw [eq_div_iff hne]
      linear_combination h
    rw [e]
    exact div_mem (sub_mem ha' ha) (sub_mem hb hb')
end GroundTheory.Global
