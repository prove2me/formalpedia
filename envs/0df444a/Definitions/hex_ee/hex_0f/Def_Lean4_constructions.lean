-- Prove2me | Definitions.hex_ee.hex_0f.Def_Lean4_constructions
-- name    : Lean4_constructions
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T08:17:54.769737+00:00
-- url     : https://prove2.me/theorems/ee0f1dc5-2b2a-5aa4-9851-38650dbfd950
-- title:
--   constructions
-- statement:
--   Definitions and structural lemmas for constructions, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/constructions.lean

import Definitions.hex_8e.hex_5b.Def_Lean4_directed_map
import Definitions.hex_60.hex_38.Def_Lean4_monotone_path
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
import Theorems.hex_91.hex_88.Thm_DirectedMap_toFun_eq_coe
import Theorems.hex_ce.hex_88.Thm_monotone_path_bounded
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
attribute [local simp] DirectedMap.toFun_eq_coe


set_option autoImplicit true
open DirectedMap
open scoped unitInterval
universe u v
def DirectedSpace.Preorder (α : Type u) [TopologicalSpace α] [Preorder α] :
    DirectedSpace α where
  IsDipath := fun {x y : α} γ => Monotone ↑γ
  isDipath_constant := fun x _ _ _ => le_refl x
  isDipath_concat := by
    intros x y z γ₁ γ₂ hγ₁ hγ₂ a b hab
    rw [Path.trans_apply, Path.trans_apply]
    split_ifs with h₁ h₂ h₂
    · -- a ≤ 1/2 and b ≤ 1/2, so use monotonicity of γ₁
      apply hγ₁
      simp
      exact hab
    · -- a ≤ 1/2 and b > 1/2, so use that γ₁ ≤ y ≤ γ₂
      exact le_trans (monotone_path_bounded hγ₁ _).2 (monotone_path_bounded hγ₂ _).1
    · -- Impossible, as 1/2 < a and b ≤ 1/2 and a ≤ b
      exact False.elim (h₁ (le_trans hab h₂))
    · -- a > 1/2 and b > 1/2, so use monotonicity of γ₂
      apply hγ₂
      simp
      exact hab

  isDipath_reparam := fun {x y : α} γ t₀ t₁ f hf_mono hγ_mono a b hab => hγ_mono (hf_mono hab)
def DirectedSpace.Induced {α : Type u} {β : Type v} [TopologicalSpace α] [hβ : DirectedSpace β]
  {f : α → β} (hf : Continuous f) : DirectedSpace α where
  IsDipath := fun {x y : α} γ => IsDipath (γ.map hf)
  isDipath_constant := fun x => isDipath_constant (f x)
  isDipath_concat := by
    rintro x y z γ₁ γ₂ hγ₁ hγ₂
    rw [Path.map_trans γ₁ γ₂ hf]
    exact isDipath_concat hγ₁ hγ₂
  isDipath_reparam := fun {x y : α} γ t₀ t₁ φ hφ_mono hγ => by
    exact isDipath_reparam hφ_mono hγ
instance DirectedSubspace {α : Type u} {p : α → Prop} [DirectedSpace α] :
  DirectedSpace (Subtype p) :=
  DirectedSpace.Induced continuous_induced_dom
section subtype
lemma directed_induced {α : Type u} {β : Type v} [TopologicalSpace α] [hβ : DirectedSpace β]
  (f : C(α, β)) :
  @DirectedMap.Directed α β (DirectedSpace.Induced f.continuous_toFun) hβ f := fun _ _ _ hγ => hγ
def DirectedSubtypeInclusion  {α : Type u} (p : α → Prop) [DirectedSpace α] : D(Subtype p, α) where
  toFun := λ x => ↑x
  continuous_toFun := continuous_induced_dom
  directed_toFun := directed_induced _
def DirectedSubsetInclusion {α : Type u} [t : DirectedSpace α] {X Y : Set α} (h : X ⊆ Y) : D(X, Y) where
  toFun := Set.inclusion h
  continuous_toFun := continuous_inclusion h
  directed_toFun := by
    intros x y γ γ_dipath
    have cont_X := @continuous_induced_dom {x // x ∈ X} α (fun p => ↑p)
    have cont_Y := @continuous_induced_dom {x // x ∈ Y} α (fun p => ↑p)
    have cont_X_Y : Continuous (Set.inclusion h) := continuous_inclusion h
    show IsDipath ((γ.map cont_X_Y).map cont_Y)
    have : (γ.map cont_X) = ((γ.map cont_X_Y).map cont_Y) := by { ext; rfl }
    rw [←this]
    exact γ_dipath
end subtype
instance DirectedProduct {α : Type u} {β : Type v} [t₁ : DirectedSpace α] [t₂ : DirectedSpace β] :
  DirectedSpace (α × β) where
  IsDipath := fun {x y : α × β} γ => (IsDipath (γ.map continuous_fst) ∧ IsDipath (γ.map continuous_snd))
  isDipath_constant := fun ⟨x₁, x₂⟩ => ⟨isDipath_constant x₁, isDipath_constant x₂⟩
  isDipath_concat := by
      rintro _ _ _ p q ⟨p₁_dipath, p₂_dipath⟩ ⟨q₁_dipath, q₂_dipath⟩
      convert (And.intro (isDipath_concat p₁_dipath q₁_dipath) (isDipath_concat p₂_dipath q₂_dipath))
      rw [Path.map_trans]
      rw [Path.map_trans]
  isDipath_reparam := fun {a b : α × β} γ t₀ t₁ φ hφ_mono ⟨γ₁_dipath, γ₂_dipath⟩ =>
      ⟨isDipath_reparam hφ_mono γ₁_dipath, isDipath_reparam hφ_mono γ₂_dipath⟩
def directed_fst {α β : Type*} [DirectedSpace α] [DirectedSpace β] : D(α × β, α) where
  toFun := fun x => x.1
  directed_toFun := fun _ _ γ ⟨hγ₁, _⟩ => hγ₁
def directed_snd {α β : Type*} [DirectedSpace α] [DirectedSpace β] : D(α × β, β) where
  toFun := fun x => x.2
  directed_toFun := fun _ _ γ ⟨_, hγ₂⟩ => hγ₂
section prod
variable {α β γ δ : Type*}  [DirectedSpace α] [DirectedSpace β] [DirectedSpace γ] [DirectedSpace δ]
protected def DirectedMap.prod_map_mk (f : D(α, β)) (g : D(α, γ)) : D(α, β × γ) where
  toFun := fun x => (f x, g x)
  directed_toFun := fun x y γ hγ => ⟨f.directed_toFun γ hγ, g.directed_toFun γ hγ⟩
protected def DirectedMap.prod_map_mk' (f : D(α, γ)) (g : D(β, δ)) : D(α × β, γ × δ) where
  toFun := fun x => (f x.1, g x.2)
  directed_toFun := fun x y γ ⟨hγ₁, hγ₂⟩ => ⟨f.directed_toFun _ hγ₁, g.directed_toFun _ hγ₂⟩
def DirectedMap.prod_const_fst (F : D(α × β, γ)) (a : α) : D(β, γ) :=
  F.comp (DirectedMap.prod_map_mk (DirectedMap.const β a) (DirectedMap.id β))
def DirectedMap.prod_const_snd (F : D(α × β, γ)) (t : β) : D(α, γ) :=
  F.comp (DirectedMap.prod_map_mk (DirectedMap.id α) (DirectedMap.const α t))
end prod


