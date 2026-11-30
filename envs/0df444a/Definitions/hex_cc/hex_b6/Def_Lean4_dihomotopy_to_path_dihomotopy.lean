-- Prove2me | Definitions.hex_cc.hex_b6.Def_Lean4_dihomotopy_to_path_dihomotopy
-- name    : Lean4_dihomotopy_to_path_dihomotopy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:53:51.622273+00:00
-- url     : https://prove2.me/theorems/ccb62973-84b2-510f-a7e5-081339aa4c8c
-- title:
--   dihomotopy to path dihomotopy
-- statement:
--   Definitions and structural lemmas for dihomotopy to path dihomotopy, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/dihomotopy_to_path_dihomotopy.lean

import Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
import Definitions.hex_64.hex_ac.Def_Lean4_dihomotopy_flip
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
import Theorems.hex_d5.hex_67.Thm_P2M_DirectedMap_Dihomotopy_hcomp__apply_one_right_9f8b4578935e
import Theorems.hex_b9.hex_80.Thm_P2M_DirectedMap_Dihomotopy_hcomp__apply_zero_right_76dd4f12bbf3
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
universe u
open DirectedMap
open scoped unitInterval
noncomputable section
namespace DirectedMap
namespace Dihomotopy
variable {X : dTopCat} {x y : X} (γ : Dipath x y)
def MinDirected : D(I × I, I) where
  toFun := fun t => min t.1 t.2
  continuous_toFun := Continuous.subtype_mk
    (continuous_min.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
    (fun t => ⟨le_min t.1.2.1 t.2.2.1,
      le_trans (min_le_left _ _) t.1.2.2⟩)
  directed_toFun := fun t₀ t₁ γ ⟨h₁, h₂⟩ a b hab => le_min (min_le_of_left_le (h₁ hab)) (min_le_of_right_le (h₂ hab))
def MaxDirected : D(I × I, I) where
  toFun := fun t => max t.1 t.2
  continuous_toFun := Continuous.subtype_mk
    (continuous_max.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)))
    (fun t => ⟨le_trans t.1.2.1 (le_max_left _ _),
      max_le t.1.2.2 t.2.2.2⟩)
  directed_toFun := fun t₀ t₁ γ ⟨h₁, h₂⟩ a b hab => max_le (le_max_of_le_left (h₁ hab)) (le_max_of_le_right (h₂ hab))
def SourceToPath : Dihomotopy (Dipath.refl x).toDirectedMap γ.toDirectedMap where
  toDirectedMap := γ.toDirectedMap.comp MinDirected
  map_zero_left := fun t => by
    show γ (min 0 t) = _
    have : min 0 t = 0 := min_eq_left t.2.1
    rw [this, γ.source]
    rfl
  map_one_left := fun t => by
    show γ (min 1 t) = _
    have : min 1 t = t := min_eq_right t.2.2
    rw [this]
    rfl
def PathToTarget : Dihomotopy γ.toDirectedMap (Dipath.refl y).toDirectedMap where
  toDirectedMap := γ.toDirectedMap.comp MaxDirected
  map_zero_left := fun t => by
    show γ (max 0 t) = _
    have : max 0 t = t := max_eq_right t.2.1
    rw [this]
    rfl
  map_one_left := fun t => by
    show γ (max 1 t) = _
    have : max 1 t = 1 := max_eq_left t.2.2
    rw [this, γ.target]
    rfl
end Dihomotopy
end DirectedMap
namespace DihomToPathDihom
variable {X : dTopCat} {f g : D(I, X)}
def dihom_to_dihom_of_paths (F : Dihomotopy f g) :
    Dihomotopy (Dipath.of_directedMap f).toDirectedMap (Dipath.of_directedMap g).toDirectedMap where
  toDirectedMap := F.toDirectedMap
  map_zero_left := fun x => by rw [F.map_zero_left]; rfl
  map_one_left := fun x => by rw [F.map_one_left]; rfl
def dihom_to_path_dihom (F : Dihomotopy f g) : Dipath.Dihomotopy
    (((Dipath.refl (f 0)).trans (Dipath.of_directedMap f)).trans (F.eval_at_right 1))
    (((F.eval_at_right 0).trans (Dipath.of_directedMap g)).trans (Dipath.refl (g 1))) where
  toDihomotopy :=
      Dihomotopy.hcomp'
      (
      Dihomotopy.hcomp'
        (DirectedMap.Dihomotopy.SourceToPath (F.eval_at_right 0))
        (dihom_to_dihom_of_paths F)
        (by
          apply DirectedMap.ext
          intro s
          show F ((min s 1), 0) = F (s, 0)
          rw [min_eq_left]
          exact s.2.2
        )
      )
      (DirectedMap.Dihomotopy.PathToTarget (F.eval_at_right 1))
      (
        by
          apply DirectedMap.ext
          intro s
          show (Dihomotopy.hcomp' _ _ _) (s, 1) = _
          rw [Dihomotopy.hcomp'_apply_one_right]
          show F (s, _ ) = F ((max s 0), 1)
          rw [max_eq_left]
          exact s.2.1
      )
  prop' := fun t x hx => by
    cases hx
    case inl hx => -- x = 0
      subst hx
      show (Dihomotopy.hcomp' _ _ _) (t, 0) = _
      rw [Dihomotopy.hcomp'_apply_zero_right]
      rw [Dihomotopy.hcomp'_apply_zero_right]
      simp
      show F (min t 0, 0) = f 0
      rw [min_eq_right]
      simp
      exact t.2.1
    case inr hx =>
      rw [Set.mem_singleton_iff] at hx
      subst hx
      show (Dihomotopy.hcomp' _ _ _) (t, 1) = _
      rw [Dihomotopy.hcomp'_apply_one_right]
      simp
      show F (max t 1, 1) = g 1
      rw [max_eq_right]
      simp
      exact t.2.2
end DihomToPathDihom


