-- Prove2me | Definitions.hex_24.hex_0d.Def_WeilConjectures_P1Proper_HigherDirectImageExactnessComplement
-- name    : WeilConjectures_P1Proper_HigherDirectImageExactnessComplement
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:06:51.576831+00:00
-- url     : https://prove2.me/theorems/240d8338-ad51-5cd5-9c9f-e2c1abdd3e9f
-- title:
--   Exactness of the long exact sequence of higher direct images at the third term
-- statement:
--   For a short exact sequence $0\to G_1\to G_2\to G_3\to0$ of abelian sheaves on $Y_{\text{ét}}$ and $f:Y\to X$, the sequence $R^qf_*G_2\to R^qf_*G_3\to R^{q+1}f_*G_1$ is exact (and its presheaf version before sheafification).
-- source:
--   Stacks Project, chapter Derived Categories (chapter PDF compiled 2026-07-14), Lemma 16.6 (tag 05TE), p. 58. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bb.hex_12.Def_WeilConjectures_Etale_HigherDirectImageComplement
import Definitions.hex_2f.hex_a7.Def_WeilConjectures_P1Proper_HigherDirectImageExactness

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exactness of the long exact sequence of higher direct images at the third term -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.P1Proper.JShriek

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

universe u v

section Generic

variable {C : Type (u + 1)} [Category.{u} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {C' : Type (u + 1)} [Category.{u} C'] (Φ : C' ⥤ C)
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

lemma scPre₃_exact (q : ℕ) : (scPre₃ J Φ hS q).Exact := by
  refine exact_of_evaluation _ fun U ↦ ?_
  rw [ShortComplex.ab_exact_iff]
  intro x hx
  exact Ext.covariant_sequence_exact₃ _ hS x rfl hx

end Generic

section Higher

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {S : ShortComplex (SmallEtaleAbelianSheaf Y)}
  (hS : S.ShortExact)

theorem exact₃ (q : ℕ) : (sc₃ f hS q).Exact :=
  (scPre₃_exact (smallEtaleSiteTopology Y) (smallEtaleBaseChange f) hS q).map _

end Higher

end WeilConjectures.P1Proper.JShriek


