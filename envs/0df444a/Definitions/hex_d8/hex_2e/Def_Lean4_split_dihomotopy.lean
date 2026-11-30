-- Prove2me | Definitions.hex_d8.hex_2e.Def_Lean4_split_dihomotopy
-- name    : Lean4_split_dihomotopy
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:29:47.711432+00:00
-- url     : https://prove2.me/theorems/d82e44d6-28f0-50f7-9043-0815f936c5bf
-- title:
--   split dihomotopy
-- statement:
--   Definitions and structural lemmas for split dihomotopy, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/split_dihomotopy.lean

import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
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
import Theorems.hex_92.hex_ff.Thm_DirectedMap_id_apply
import Theorems.hex_0b.hex_71.Thm_DirectedMap_id_comp
import Theorems.hex_88.hex_70.Thm_DirectedMap_prod_const_fst_apply
import Theorems.hex_b6.hex_9e.Thm_DirectedMap_prod_const_snd_apply
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_16.hex_4d.Thm_Fraction_Fraction_coe
import Theorems.hex_29.hex_e6.Thm_Fraction_ofPos_coe
import Theorems.hex_55.hex_be.Thm_interp_left_mem_I
import Theorems.hex_ad.hex_52.Thm_unitIAux_le_one
import Theorems.hex_6e.hex_5a.Thm_unitIAux_zero_le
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
open DirectedMap
open scoped unitInterval
namespace SplitDihomotopy
variable {X : dTopCat}
abbrev DirectedFst (T : I) : D(I, I) := directed_interpolate_const (unitIAux.zero_le T)
@[simp]
lemma directedFst_apply (T t : I) : DirectedFst T t = ⟨_, unitInterval.mul_mem T.2 t.2⟩ := by
  apply Subtype.coe_inj.mp
  show (σ t : ℝ) * 0 + t * T = T * t
  ring
abbrev DirectedSnd (T : I) : D(I, I) := directed_interpolate_const (unitIAux.le_one T)
@[simp]
lemma directedSnd_apply (T t : I) : DirectedSnd T t = ⟨_, interp_left_mem_I T t⟩ := by
  apply Subtype.coe_inj.mp
  show (1 - t : ℝ) * T + t * 1 = (1 - T : ℝ) * t + T
  ring
def FirstPartVerticallyDihomotopy {x y : X} {γ₁ γ₂ : Dipath x y} (F : Dipath.Dihomotopy γ₁ γ₂) (T : I) :
    Dipath.Dihomotopy γ₁ (F.eval T) where
  toDirectedMap := F.toDirectedMap.comp (DirectedMap.prod_map_mk' (DirectedFst T) (DirectedMap.id I))
  map_zero_left := fun x => by show F (DirectedFst T 0, x) = γ₁ x; simp
  map_one_left := fun x => by show F (DirectedFst T 1, x) = F (T, x); simp
  prop' := fun t z hz => F.prop' _ z hz
def SecondPartVerticallyDihomotopy {x y : X} {γ₁ γ₂ : Dipath x y} (F : Dipath.Dihomotopy γ₁ γ₂) (T : I) :
    Dipath.Dihomotopy (F.eval T) γ₂ where
  toDirectedMap := F.toDirectedMap.comp (DirectedMap.prod_map_mk' (DirectedSnd T) (DirectedMap.id I))

  map_zero_left := fun x => by show F (DirectedSnd T 0, x) = F (T, x); simp
  map_one_left := fun x => by show F (DirectedSnd T 1, x) = γ₂ x; simp
  prop' := fun t z hz => by
      show F (DirectedSnd T t, z) = F (T, z)
      have : F (T, z) = _ := (F.prop' T z hz)
      rw [this]
      exact (F.prop' _ z hz)
def FirstPartHorizontallyDihomotopy {f g : D(I, X)} (F : Dihomotopy f g) (T : I) :
    Dihomotopy (SplitDipath.FirstPart (Dipath.of_directedMap f) T).toDirectedMap
               (SplitDipath.FirstPart (Dipath.of_directedMap g) T).toDirectedMap where
  toDirectedMap := F.toDirectedMap.comp (DirectedMap.prod_map_mk' (DirectedMap.id I) (DirectedFst T))
  map_zero_left := fun x => by
    show F (0, DirectedFst T x) = SplitDipath.FirstPart (Dipath.of_directedMap f) T x
    simp
    rfl
  map_one_left := fun x => by
    show F (1, DirectedFst T x) = SplitDipath.FirstPart (Dipath.of_directedMap g) T x
    simp
    rfl
def SecondPartHorizontallyDihomotopy {f g : D(I, X)} (F : Dihomotopy f g) (T : I) :
    Dihomotopy (SplitDipath.SecondPart (Dipath.of_directedMap f) T).toDirectedMap
               (SplitDipath.SecondPart (Dipath.of_directedMap g) T).toDirectedMap where
  toDirectedMap := F.toDirectedMap.comp (DirectedMap.prod_map_mk' (DirectedMap.id I) (DirectedSnd T))
  map_zero_left := fun x => by
    show F (0, DirectedSnd T x) = SplitDipath.SecondPart (Dipath.of_directedMap f) T x
    simp
    rfl
  map_one_left := fun x => by
    show F (1, DirectedSnd T x) = SplitDipath.SecondPart (Dipath.of_directedMap g) T x
    simp
    rfl
end SplitDihomotopy


