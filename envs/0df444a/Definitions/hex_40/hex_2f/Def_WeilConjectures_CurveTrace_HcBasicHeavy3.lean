-- Prove2me | Definitions.hex_40.hex_2f.Def_WeilConjectures_CurveTrace_HcBasicHeavy3
-- name    : WeilConjectures_CurveTrace_HcBasicHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:20:42.299267+00:00
-- url     : https://prove2.me/theorems/402f651a-1cb7-5b1d-a11b-cb78812174fe
-- title:
--   Compactly supported cohomology equals cohomology in degrees at least two
-- statement:
--   If $Z$ is finite over a separably closed field, `HcEquivOfTwoLe i F q`: $H^{q+2}_c\cong H^{q+2}(X,F)$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L): the exact sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$, p. 116. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_ea.hex_c7.Thm_WeilConjectures_Etale_excision_shortExact
import Definitions.hex_ec.hex_2e.Def_WeilConjectures_CurveTrace_HcBasicHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compactly supported cohomology equals cohomology in degrees at least two -/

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

/-- Compactly supported cohomology agrees with cohomology in degrees at least two. -/
def HcEquivOfTwoLe (F : SmallEtaleAbelianSheaf X) (q : ℕ) : Hc i F (q + 2) ≃+ F.H (q + 2) :=
  equivOfSubsingleton (WeilConjectures.Etale.excision_shortExact i F) q (subsingleton_H_X₃ i c F q)
    (subsingleton_H_X₃ i c F (q + 1))

end FiniteZ

end WeilConjectures.CurveTrace


