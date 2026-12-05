-- Prove2me | Definitions.hex_20.hex_ba.Def_WeilConjectures_Etale_TorsorBasicHeavy
-- name    : WeilConjectures_Etale_TorsorBasicHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:25.082416+00:00
-- url     : https://prove2.me/theorems/20bacb89-99a1-5846-af45-fccb1a857650
-- title:
--   First cohomology classes are killed on a covering, via torsors
-- statement:
--   On a site $(\mathcal C,J)$ with Ext groups: for a short exact sequence $0\to S_1\to S_2\to S_3\to0$ of abelian sheaves and $s\in S_3(T)$, the restriction along $a:U\to T$ of the connecting class $\delta(s)\in\operatorname{Ext}^1(\mathbb Z[T],S_1)$ vanishes iff $s|_U$ lifts to $S_2(U)$ (`restrict_extClass_eq_zero_iff`). With enough injectives, every $\xi\in\operatorname{Ext}^1(\mathbb Z[T],M)$ is the connecting class of a section of the cokernel of an injective hull (`exists_torsor`), hence vanishes on some covering sieve of $T$ (`exists_covering_restrict_eq_zero`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 4.3 (tag 03AJ): isomorphism classes of $H$-torsors correspond to $H^1(\mathcal C,H)$, p. 4. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Theorems.hex_ec.hex_66.Thm_WeilConjectures_Etale_Torsor_delta_eq_zero_iff

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # First cohomology classes are killed on a covering, via torsors -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale.Torsor

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

universe u

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

theorem restrict_extClass_eq_zero_iff {S : ShortComplex (Sheaf J Ab.{u + 1})}
    (hS : S.ShortExact) {T U : C} (a : U ⟶ T) (s : ToType (S.X₃.obj.obj (op T))) :
    (Ext.mk₀ ((freeSheafFunctor J).map a)).comp (delta J hS s) (zero_add 1) = 0 ↔
      ∃ x : ToType (S.X₂.obj.obj (op U)), S.g.hom.app (op U) x = S.X₃.obj.map a.op s := by
  rw [restrict_delta, delta_eq_zero_iff]

section Inj

variable [EnoughInjectives (Sheaf J Ab.{u + 1})]

theorem exists_torsor (M : Sheaf J Ab.{u + 1}) {T : C} (ξ : Ext (freeSheaf J T) M 1) :
    ∃ s : ToType ((torsorSeq J M).X₃.obj.obj (op T)), ∀ {U : C} (a : U ⟶ T),
      ((Ext.mk₀ ((freeSheafFunctor J).map a)).comp ξ (zero_add 1) = 0 ↔
        ∃ x : ToType ((torsorSeq J M).X₂.obj.obj (op U)),
          (torsorSeq J M).g.hom.app (op U) x = (torsorSeq J M).X₃.obj.map a.op s) := by
  obtain ⟨s, rfl⟩ := exists_section_extClass J (torsorSeq_shortExact J M) ξ
  exact ⟨s, fun a ↦ restrict_extClass_eq_zero_iff J _ a s⟩

theorem exists_covering_restrict_eq_zero (M : Sheaf J Ab.{u + 1}) {T : C}
    (ξ : Ext (freeSheaf J T) M 1) :
    ∃ R ∈ J T, ∀ {U : C} (a : U ⟶ T), R a →
      (Ext.mk₀ ((freeSheafFunctor J).map a)).comp ξ (zero_add 1) = 0 := by
  obtain ⟨s, hs⟩ := exists_torsor J M ξ
  refine ⟨_, imageSieve_mem J (torsorSeq_shortExact J M) s, fun a ha ↦ (hs a).2 ?_⟩
  obtain ⟨x, hx⟩ := ha
  exact ⟨x, hx⟩

end Inj

variable {J}

end WeilConjectures.Etale.Torsor


