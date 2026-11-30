-- Prove2me | Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
-- name    : Lean4_dihomotopy_flip
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:28:08.362323+00:00
-- url     : https://prove2.me/theorems/64ac2e41-e686-5feb-8b88-50fadbf01dd2
-- title:
--   dihomotopy flip
-- statement:
--   Definitions and structural lemmas for dihomotopy flip, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_flip.lean

import Definitions.hex_5c.hex_7a.Def_Lean4_directed_homotopy
import Theorems.hex_26.hex_11.Thm_Dipath_cast_apply
import Theorems.hex_5a.hex_c2.Thm_DirectedMap_DihomotopyRel_trans_apply
import Theorems.hex_b9.hex_f2.Thm_DirectedMap_DihomotopyWith_trans_apply
import Theorems.hex_dd.hex_dc.Thm_DirectedMap_Dihomotopy_trans_apply
import Theorems.hex_06.hex_c3.Thm_DirectedMap_coe_coe
import Theorems.hex_da.hex_95.Thm_DirectedMap_coe_comp
import Theorems.hex_ec.hex_b3.Thm_DirectedMap_coe_const
import Theorems.hex_5b.hex_4e.Thm_DirectedMap_coe_id
import Theorems.hex_3f.hex_c5.Thm_DirectedMap_coe_to_continuous_map
import Theorems.hex_22.hex_c2.Thm_DirectedMap_comp_apply
import Theorems.hex_3e.hex_7c.Thm_DirectedMap_comp_assoc
import Theorems.hex_90.hex_66.Thm_DirectedMap_comp_const
import Theorems.hex_59.hex_2e.Thm_DirectedMap_comp_id
import Theorems.hex_1f.hex_2c.Thm_DirectedMap_const_apply
import Theorems.hex_4a.hex_c6.Thm_DirectedMap_const_comp
import Theorems.hex_0a.hex_f6.Thm_DirectedMap_ext
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
attribute [local simp] DirectedMap.coe_coe
attribute [local simp] DirectedMap.coe_comp
attribute [local simp] DirectedMap.coe_const
attribute [local simp] DirectedMap.coe_id
attribute [local simp] DirectedMap.coe_to_continuous_map
attribute [local simp] DirectedMap.comp_apply
attribute [local simp] DirectedMap.comp_assoc
attribute [local simp] DirectedMap.comp_const
attribute [local simp] DirectedMap.comp_id
attribute [local simp] DirectedMap.const_apply
attribute [local simp] DirectedMap.const_comp
attribute [local simp] DirectedMap.id_apply
attribute [local simp] DirectedMap.id_comp
attribute [local simp] DirectedMap.prod_const_fst_apply
attribute [local simp] DirectedMap.prod_const_snd_apply
attribute [local simp] DirectedMap.toFun_eq_coe
attribute [local simp] Fraction.Fraction_coe
attribute [local simp] Fraction.ofPos_coe


set_option autoImplicit true
universe u v
open DirectedSpace DirectedUnitInterval unitIAux DirectedMap
open scoped unitInterval
noncomputable section
namespace DirectedMap
namespace Dihomotopy
variable {X : dTopCat} {f g : D(I, X)}
def flip (F : Dihomotopy f g) : Dihomotopy (F.eval_at_right 0).toDirectedMap (F.eval_at_right 1).toDirectedMap :=
{
  toContinuousMap := ⟨fun t => F (t.2, t.1),
    F.continuous_toFun.comp (continuous_snd.prodMk continuous_fst)⟩
  directed_toFun := fun ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ γ ⟨h₁, h₂⟩ => by
      let γ' : Dipath (y₀, x₀) (y₁, x₁) := {
        toPath := {
          toContinuousMap := ⟨fun t => ((γ t).2, (γ t).1),
            (continuous_snd.prodMk continuous_fst).comp γ.continuous⟩
          source' := by simp
          target' := by simp
        }
        dipath_toPath := ⟨h₂, h₁⟩
      }
      exact F.directed_toFun γ'.toPath γ'.dipath_toPath
  map_zero_left := fun x => rfl
  map_one_left := fun x => rfl
}
lemma flip_apply (F : Dihomotopy f g) (t₀ t₁ : I) :
  F.flip (t₀, t₁) = F (t₁, t₀) := rfl
variable {x₀ x₁ x₂ y₀ y₁ y₂ : X}
variable {p₀ : Dipath x₀ x₁} {p₁ : Dipath x₁ x₂} {q₀ : Dipath y₀ y₁} {q₁ : Dipath y₁ y₂}
def hcomp' (F : Dihomotopy p₀.toDirectedMap q₀.toDirectedMap) (G : Dihomotopy p₁.toDirectedMap q₁.toDirectedMap)
  (h : (F.eval_at_right 1).toDirectedMap = (G.eval_at_right 0).toDirectedMap) :
    Dihomotopy (p₀.trans p₁).toDirectedMap (q₀.trans q₁).toDirectedMap :=
  ((F.flip.cast rfl h).trans G.flip).flip.cast
    (by
      apply DirectedMap.ext
      intro t
      show ((F.flip.cast rfl h).trans G.flip) (t, 0) = (p₀.trans p₁) t
      rw [trans_apply, Dipath.trans_apply]
      split_ifs
      · rw [cast_apply, flip_apply]
        exact F.map_zero_left _
      · rw [flip_apply]
        exact G.map_zero_left _
    )
    (by
      apply DirectedMap.ext
      intro t
      show ((F.flip.cast rfl h).trans G.flip) (t, 1) = (q₀.trans q₁) t
      rw [trans_apply, Dipath.trans_apply]
      split_ifs
      · rw [cast_apply, flip_apply]
        exact F.map_one_left _
      · rw [flip_apply]
        exact G.map_one_left _
    )
end Dihomotopy
end DirectedMap


