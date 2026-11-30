-- Prove2me | Definitions.hex_3a.hex_20.Def_Lean4_fundamental_category
-- name    : Lean4_fundamental_category
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:30:52.215497+00:00
-- url     : https://prove2.me/theorems/3a2090e8-3963-5829-8c55-11b546abc3c8
-- title:
--   fundamental category
-- statement:
--   Definitions and structural lemmas for fundamental category, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fundamental_category.lean

import Mathlib.CategoryTheory.Category.Basic
import Mathlib.CategoryTheory.Category.Cat
import Definitions.hex_14.hex_c7.Def_Lean4_directed_path_homotopy
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Theorems.hex_a8.hex_84.Thm_Dipath_Dihomotopic_comp_lift
import Theorems.hex_31.hex_12.Thm_Dipath_Dihomotopic_map_lift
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
import Theorems.hex_58.hex_f3.Thm_DirectedUnitInterval_directed_of_monotone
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
open DirectedMap
open CategoryTheory
universe u v
variable {X : Type u} {Y : Type v} [DirectedSpace X] [DirectedSpace Y] {x₀ x₁ : X}
open scoped unitInterval
noncomputable section
namespace Dipath
namespace Dihomotopy
open Path.Homotopy
section assoc
lemma transAssocReparamAux_directed : DirectedMap.Directed
  ({ toFun := fun t => ⟨transAssocReparamAux t, transAssocReparamAux_mem_I t⟩} : C(I, I)) := by
  apply DirectedUnitInterval.directed_of_monotone _
  intros x y hxy
  unfold transAssocReparamAux
  simp
  have : (x : ℝ) ≤ (y : ℝ) := hxy
  split_ifs with h₀ h₁ h₂ h₃ h₄ h₅
  · linarith
  · linarith
  · push_neg at h₂
    have : 0 ≤ (y : ℝ) := le_trans (by norm_num) (le_of_lt h₂)
    have : 1 ≤ (y : ℝ) + 1 := by linarith
    calc 2 * (x : ℝ)
      _ ≤ 2 * 4⁻¹ := (mul_le_mul_iff_of_pos_left (by norm_num)).mpr h₀
      _ = (2⁻¹ : ℝ) * 1 := by norm_num
      _ ≤ (2⁻¹ : ℝ) * (↑y + 1) := (mul_le_mul_iff_of_pos_left (by norm_num)).mpr this
  · linarith
  · linarith
  · push_neg at h₅
    calc (x : ℝ) + (4⁻¹ : ℝ)
      _ = 4⁻¹ + ↑x := by ring
      _ ≤ 4⁻¹ + 2⁻¹ := add_le_add_right h₃ 4⁻¹
      _ = 2⁻¹ + 4⁻¹ := by ring
      _ = 2⁻¹ * (2⁻¹ + 1) := by norm_num
      _ ≤ 2⁻¹ * (↑y + 1) := (mul_le_mul_iff_of_pos_left (by norm_num)).mpr (by linarith)
  · linarith
  · linarith
  · apply (mul_le_mul_iff_of_pos_left (show 0 < (2⁻¹ : ℝ) by norm_num)).mpr
    linarith [Subtype.coe_le_coe.mpr hxy]
def transAssocReparamAuxMap : D(I, I) where
  toFun := fun t => ⟨transAssocReparamAux t, transAssocReparamAux_mem_I t⟩
  directed_toFun := transAssocReparamAux_directed
lemma trans_assoc_reparam_directed {x₀ x₁ x₂ x₃ : X} (p : Dipath x₀ x₁) (q : Dipath x₁ x₂) (r : Dipath x₂ x₃) :
    (p.trans q).trans r = (p.trans (q.trans r)).reparam
      transAssocReparamAuxMap
      (Subtype.ext transAssocReparamAux_zero)
      (Subtype.ext transAssocReparamAux_one) := by
  ext t
  have : (p.trans q).trans r t =  (p.toPath.trans q.toPath).trans r.toPath t := rfl
  rw [this, trans_assoc_reparam p.toPath q.toPath r.toPath]
  rfl
def trans_assoc {x₀ x₁ x₂ x₃ : X} (p : Dipath x₀ x₁) (q : Dipath x₁ x₂) (r : Dipath x₂ x₃) :
    ((p.trans q).trans r).Dihomotopic (p.trans (q.trans r)) := by
  have := Dihomotopic.reparam (p.trans (q.trans r)) transAssocReparamAuxMap
    (Subtype.ext transAssocReparamAux_zero)
    (Subtype.ext transAssocReparamAux_one)
  rw [←trans_assoc_reparam_directed] at this
  exact Relation.EqvGen.symm _ _ this
end assoc
end Dihomotopy
end Dipath
@[ext]
structure FundamentalCategory (X : Type u) where
  as : X
namespace FundamentalCategory
@[simps]
def equiv (X : Type*) : FundamentalCategory X ≃ X where
  toFun x := x.as
  invFun x := .mk x
  left_inv _ := rfl
  right_inv _ := rfl
@[simp]
lemma isEmpty_iff (X : Type*) :
    IsEmpty (FundamentalCategory X) ↔ IsEmpty X :=
  equiv _ |>.isEmpty_congr
instance (X : Type*) [IsEmpty X] :
    IsEmpty (FundamentalCategory X) :=
  equiv _ |>.isEmpty
@[simp]
lemma nonempty_iff (X : Type*) :
    Nonempty (FundamentalCategory X) ↔ Nonempty X :=
  equiv _ |>.nonempty_congr
instance (X : Type*) [Nonempty X] :
    Nonempty (FundamentalCategory X) :=
  equiv _ |>.nonempty
@[simp]
lemma subsingleton_iff (X : Type*) :
    Subsingleton (FundamentalCategory X) ↔ Subsingleton X :=
  equiv _ |>.subsingleton_congr
instance (X : Type*) [Subsingleton X] :
    Subsingleton (FundamentalCategory X) :=
  equiv _ |>.subsingleton
instance {X : Type u} [Inhabited X] : Inhabited (FundamentalCategory X) :=
  ⟨⟨default⟩⟩
attribute [local instance] Dipath.Dihomotopic.setoid
instance : CategoryTheory.Category (FundamentalCategory X) where
  Hom x y := Dipath.Dihomotopic.Quotient x.as y.as
  id x := ⟦Dipath.refl x.as⟧
  comp {_ _ _} := Dipath.Dihomotopic.Quotient.comp
  id_comp {x _} f :=
    Quotient.inductionOn f fun a =>
      show ⟦(Dipath.refl x.as).trans a⟧ = ⟦a⟧ from Quotient.sound (Relation.EqvGen.rel _ _ ⟨Dipath.Dihomotopy.refl_trans a⟩)
  comp_id {_ y} f :=
    Quotient.inductionOn f fun a =>
      show ⟦a.trans (Dipath.refl y.as)⟧ = ⟦a⟧ from Quotient.sound (Relation.EqvGen.symm _ _ (Relation.EqvGen.rel _ _ ⟨Dipath.Dihomotopy.trans_refl a⟩))
  assoc {_ _ _ _} f g h :=
    Quotient.inductionOn₃ f g h fun p q r =>
      show ⟦(p.trans q).trans r⟧ = ⟦p.trans (q.trans r)⟧ from
        Quotient.sound (Dipath.Dihomotopy.trans_assoc p q r)
@[reducible]
def fundamentalCategoryFunctor : dTopCat ⥤ CategoryTheory.Cat where
      obj X := { α := FundamentalCategory X }
      map f := { toFunctor := {
      obj := fun x => ⟨f x.as⟩
      map := fun {X Y} p => by exact p.mapFn f
      map_id := fun X => by
        change Dipath.Dihomotopic.Quotient.mapFn
          ⟦Dipath.refl X.as⟧ f = ⟦Dipath.refl (f X.as)⟧
        rw [← Dipath.Dihomotopic.map_lift]
        congr 1
      map_comp := fun {x y z} p q => by
        refine Quotient.inductionOn₂ p q fun a b => ?_
        change Dipath.Dihomotopic.Quotient.mapFn
          (Dipath.Dihomotopic.Quotient.comp ⟦a⟧ ⟦b⟧) f =
          Dipath.Dihomotopic.Quotient.comp ⟦a.map f⟧ ⟦b.map f⟧
        rw [←Dipath.Dihomotopic.comp_lift a b,
          ←Dipath.Dihomotopic.map_lift (a.trans b) f,
          Dipath.map_trans,
          ←Dipath.Dihomotopic.comp_lift]
    }}

      map_id X := by
        apply CategoryTheory.Cat.ext
        simp only
        change _ = 𝟭 (FundamentalCategory X)
        congr
        ext x y p
        refine' Quotient.inductionOn p fun q => _
        rw [← Dipath.Dihomotopic.map_lift]
        conv_rhs => rw [←q.map_id]
        rfl

      map_comp f g := by
        apply CategoryTheory.Cat.ext
        simp only
        congr
        ext x y p
        refine' Quotient.inductionOn p fun q => _
        simp only [Quotient.map_mk, Dipath.map_map, Quotient.eq']
        rfl
scoped notation "dπ" => FundamentalCategory.fundamentalCategoryFunctor
scoped notation "dπₓ" => FundamentalCategory.fundamentalCategoryFunctor.obj
scoped notation "dπₘ" => FundamentalCategory.fundamentalCategoryFunctor.map
@[reducible]
def toTop {X : dTopCat} (x : dπₓ X) : X := x.as
@[reducible]
def fromTop {X : dTopCat} (x : X) : dπₓ X := ⟨x⟩
@[reducible]
def toPath {X : dTopCat} {x₀ x₁ : dπₓ X} (p : x₀ ⟶ x₁) :
  Dipath.Dihomotopic.Quotient (X := X) x₀.as x₁.as := p
@[reducible]
def fromPath {X : dTopCat} {x₀ x₁ : X} (p : Dipath.Dihomotopic.Quotient x₀ x₁) :
  FundamentalCategory.mk x₀ ⟶ FundamentalCategory.mk x₁ := p
end FundamentalCategory


