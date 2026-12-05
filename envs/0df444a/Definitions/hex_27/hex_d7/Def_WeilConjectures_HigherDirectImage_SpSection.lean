-- Prove2me | Definitions.hex_27.hex_d7.Def_WeilConjectures_HigherDirectImage_SpSection
-- name    : WeilConjectures_HigherDirectImage_SpSection
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:08.187105+00:00
-- url     : https://prove2.me/theorems/27d76bc8-4e11-5a83-9b26-2a24c61d33be
-- title:
--   A finite stalk is realized on an étale neighbourhood
-- statement:
--   The file introduces `germ` (the image of a section in a stalk) and proves that finitely many germs, and their additive relations, are realized on a common étale neighbourhood.
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ca.hex_44.Def_WeilConjectures_HigherDirectImage_SpLift

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A finite stalk is realized on an étale neighbourhood -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.HigherDirectImage.Sp

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
  (F : SmallEtaleAbelianSheaf S)

local notation "Φ" => Scheme.pointSmallEtale s

/-- The germ of a section in the stalk at a geometric point. -/
abbrev germ (V : Nbhd s) (z : ToType (F.obj.obj (op V.1))) :
    ToType ((Scheme.pointSmallEtale s).sheafFiber.obj F) :=
  (Φ).toPresheafFiber V.1 V.2 F.obj z

lemma germ_map {V V' : Nbhd s} (a : V' ⟶ V) (z : ToType (F.obj.obj (op V.1))) :
    germ s F V' (F.obj.map a.1.op z) = germ s F V z := by
  have h := ConcreteCategory.congr_hom ((Φ).toPresheafFiber_w a.1 V'.2 F.obj) z
  simp only [ConcreteCategory.comp_apply] at h
  rw [germ, h, a.2]

lemma exists_sections_finset (Q : Finset (ToType ((Φ).sheafFiber.obj F))) :
    ∃ (V : Nbhd s) (a : ToType ((Φ).sheafFiber.obj F) → ToType (F.obj.obj (op V.1))),
      ∀ m ∈ Q, germ s F V (a m) = m := by
  classical
  induction Q using Finset.induction_on with
  | empty =>
    obtain ⟨V⟩ : Nonempty (Nbhd s) := IsCofiltered.nonempty
    exact ⟨V, fun _ ↦ 0, by simp⟩
  | insert m Q _ ih =>
    obtain ⟨V, a, ha⟩ := ih
    obtain ⟨X, x, z, hz⟩ := (Φ).toPresheafFiber_jointly_surjective (P := F.obj) m
    let Y : Nbhd s := ⟨X, x⟩
    let V' := IsCofiltered.min V Y
    let a' : ToType ((Φ).sheafFiber.obj F) → ToType (F.obj.obj (op V'.1)) := fun n ↦
      if n = m then F.obj.map (IsCofiltered.minToRight V Y).1.op z
      else F.obj.map (IsCofiltered.minToLeft V Y).1.op (a n)
    refine ⟨V', a', fun n hn ↦ ?_⟩
    by_cases h : n = m
    · subst h
      simp only [a', if_pos rfl]
      rw [germ_map]
      exact hz
    · simp only [a', if_neg h]
      rw [germ_map]
      exact ha n ((Finset.mem_insert.1 hn).resolve_left h)

lemma exists_sections_add [Finite (ToType ((Φ).sheafFiber.obj F))]
    (Q : Finset (ToType ((Φ).sheafFiber.obj F) × ToType ((Φ).sheafFiber.obj F))) :
    ∃ (V : Nbhd s) (a : ToType ((Φ).sheafFiber.obj F) → ToType (F.obj.obj (op V.1))),
      (∀ m, germ s F V (a m) = m) ∧ ∀ p ∈ Q, a (p.1 + p.2) = a p.1 + a p.2 := by
  classical
  have : Fintype (ToType ((Φ).sheafFiber.obj F)) := Fintype.ofFinite _
  induction Q using Finset.induction_on with
  | empty =>
    obtain ⟨V, a, ha⟩ := exists_sections_finset s F Finset.univ
    exact ⟨V, a, fun m ↦ ha m (Finset.mem_univ m), by simp⟩
  | insert p Q _ ih =>
    obtain ⟨V, a, ha, hQ⟩ := ih
    have hg : (Φ).toPresheafFiber V.1 V.2 F.obj (a (p.1 + p.2)) =
        (Φ).toPresheafFiber V.1 V.2 F.obj (a p.1 + a p.2) := by
      rw [map_add]
      change germ s F V _ = germ s F V _ + germ s F V _
      rw [ha, ha, ha]
    obtain ⟨Y, f, y, hy, hf⟩ := ((Φ).toPresheafFiber_eq_iff' (P := F.obj) V.1 V.2 _ _).1 hg
    let Y' : Nbhd s := ⟨Y, y⟩
    let b : Y' ⟶ V := ⟨f, hy⟩
    refine ⟨Y', fun n ↦ F.obj.map f.op (a n), fun m ↦ ?_, fun q hq ↦ ?_⟩
    · exact (germ_map s F b (a m)).trans (ha m)
    · rcases Finset.mem_insert.1 hq with rfl | hq
      · simpa [map_add] using hf
      · simp only [hQ q hq, map_add]

end WeilConjectures.HigherDirectImage.Sp


