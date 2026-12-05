-- Prove2me | Definitions.hex_79.hex_fc.Def_WeilConjectures_Etale_FreeSheafComplement
-- name    : WeilConjectures_Etale_FreeSheafComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:45:25.200205+00:00
-- url     : https://prove2.me/theorems/79fcd282-870f-5a9d-8420-9c4079321732
-- title:
--   Surjectivity on sections from the vanishing of $\operatorname{Ext}^1$
-- statement:
--   Let $(\mathcal C,J)$ be a site (objects in universe $u+1$, morphisms in $u$) with sheafification and Ext groups of abelian sheaves, and $0\to S_1\to S_2\to S_3\to 0$ a short exact sequence of abelian sheaves.
--   - If $\operatorname{Ext}^1(\mathbb Z[U],S_1)=0$ for an object $U$, then $S_2(U)\to S_3(U)$ is surjective (`surjective_app_of_ext_one`).
--   - If $T$ is a final object and $H^1(S_1)=0$, then $S_2(T)\to S_3(T)$ is surjective (`surjective_app_terminal_of_H_one`).
--
--   These two statements complement the published bundle on free sheaves.
-- source:
--   Long exact sequence of $\operatorname{Ext}(\mathbb Z[U],-)$; auxiliary lemmas of this formalization. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf
import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on sections from the vanishing of $\operatorname{Ext}^1$ -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian

namespace WeilConjectures.Etale

universe u

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}]

variable [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]

theorem surjective_app_of_ext_one {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)
    (U : C) (h : Subsingleton (Ext (freeSheaf J U) S.X₁ 1)) :
    Function.Surjective (S.g.hom.app (op U)) := by
  intro s
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ (freeSheaf J U) hS
    ((extFreeZeroEquiv J U S.X₃).symm s) (zero_add 1) (Subsingleton.elim _ _)
  refine ⟨extFreeZeroEquiv J U S.X₂ x, ?_⟩
  rw [← extFreeZeroEquiv_comp, hx, Equiv.apply_symm_apply]

theorem surjective_app_terminal_of_H_one {S : ShortComplex (Sheaf J Ab.{u + 1})}
    (hS : S.ShortExact) {T : C} (hT : IsTerminal T) (h : Subsingleton (S.X₁.H 1)) :
    Function.Surjective (S.g.hom.app (op T)) := by
  intro s
  obtain ⟨x, hx⟩ := Ext.covariant_sequence_exact₃ _ hS
    ((Sheaf.H.equiv₀ S.X₃ hT).symm s) (zero_add 1) (Subsingleton.elim _ _)
  refine ⟨Sheaf.H.equiv₀ S.X₂ hT x, ?_⟩
  rw [Sheaf.H.equiv₀_naturality]
  change (Sheaf.H.equiv₀ S.X₃ hT) (x.comp (Ext.mk₀ S.g) (add_zero 0)) = s
  rw [hx, AddEquiv.apply_symm_apply]

end WeilConjectures.Etale


