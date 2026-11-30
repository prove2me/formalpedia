-- Prove2me | solution 1 for P2M_DirectedMap_Dihomotopy_hcomp__apply_630b54ac2032
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T08:28:47.456076+00:00
-- url     : https://prove2.me/submissions/a7c4f49f-98d0-4e04-8e2f-def41a065d12

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
import Theorems.hex_26.hex_11.Thm_Dipath_cast_apply
import Theorems.hex_5a.hex_c2.Thm_DirectedMap_DihomotopyRel_trans_apply
import Theorems.hex_b9.hex_f2.Thm_DirectedMap_DihomotopyWith_trans_apply
import Theorems.hex_dd.hex_dc.Thm_DirectedMap_Dihomotopy_trans_apply


set_option autoImplicit true
universe u v
open DirectedSpace DirectedUnitInterval unitIAux DirectedMap
open scoped unitInterval
noncomputable section
open DirectedMap
open DirectedMap.Dihomotopy
variable {X : dTopCat} {f g : D(I, X)}
variable {x₀ x₁ x₂ y₀ y₁ y₂ : X}
variable {p₀ : Dipath x₀ x₁} {p₁ : Dipath x₁ x₂} {q₀ : Dipath y₀ y₁} {q₁ : Dipath y₁ y₂}
namespace DirectedMap.Dihomotopy
theorem _root_.solution (F : Dihomotopy p₀.toDirectedMap q₀.toDirectedMap) (G : Dihomotopy p₁.toDirectedMap q₁.toDirectedMap)
  (h : (F.eval_at_right 1).toDirectedMap = (G.eval_at_right 0).toDirectedMap) (t₁ t₂ : I) :
    (hcomp' F G h) (t₁, t₂) =
    if h : (t₂ : ℝ) ≤ 1/2 then
      F.eval_at_left t₁ ⟨2 * t₂, (unitInterval.mul_pos_mem_iff two_pos).2 ⟨t₂.2.1, h⟩⟩
    else
      G.eval_at_left t₁ ⟨2 * t₂ - 1, unitInterval.two_mul_sub_one_mem_iff.2 ⟨(not_le.1 h).le, t₂.2.2⟩⟩ := by
  unfold hcomp'
  rw [cast_apply, flip_apply, trans_apply]
  split_ifs
  · rw [cast_apply, flip_apply]
    rfl
  · rw [flip_apply]
    rfl
end DirectedMap.Dihomotopy
