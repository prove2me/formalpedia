-- Prove2me | Definitions.hex_ec.hex_2e.Def_WeilConjectures_CurveTrace_HcBasicHeavy2
-- name    : WeilConjectures_CurveTrace_HcBasicHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:17:57.003833+00:00
-- url     : https://prove2.me/theorems/ec2eec2f-1b15-5316-80ad-b218a8377e09
-- title:
--   The closed term has no higher cohomology when $Z$ is finite over a separably closed field
-- statement:
--   If $Z\to\operatorname{Spec}k$ is finite with $k$ separably closed, the third term $i_*i^{*}F$ of the excision sequence has $H^{q+1}=0$ (`subsingleton_H_X₃`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 59.2 (tag 03QU): étale cohomology of $\operatorname{Spec}K$ is Galois cohomology of the absolute Galois group, p. 92. Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_32.hex_e0.Def_WeilConjectures_CurveTrace_HcCoeffHeavy2
import Definitions.hex_3b.hex_7f.Def_WeilConjectures_CurveTrace_HcBasic

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The closed term has no higher cohomology when $Z$ is finite over a separably closed field -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

section Abstract

universe u

variable {C : Type (u + 1)} [Category.{u} C] {J : GrothendieckTopology C}
  [HasSheafify J Ab.{u + 1}] [HasExt.{u + 1} (Sheaf J Ab.{u + 1})]
  {S : ShortComplex (Sheaf J Ab.{u + 1})} (hS : S.ShortExact)

variable {G : Type*} [AddCommGroup G] (e : S.X₃.H 0 ≃+ G)

end Abstract

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

section FiniteZ

variable {k : Type} [Field k] [IsSepClosed k] (c : X ⟶ Spec (CommRingCat.of k))
  [IsFinite (i ≫ c)]

include c in

theorem subsingleton_H_X₃ (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Subsingleton ((excisionComplex i F).X₃.H (q + 1)) :=
  have := subsingleton_H_succ_of_isFinite (i ≫ c) ((smallEtalePullback i).obj F) q
  (HClosedEquiv i _ (q + 1)).toEquiv.subsingleton

end FiniteZ

end WeilConjectures.CurveTrace


