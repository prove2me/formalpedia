-- Prove2me | Definitions.hex_12.hex_df.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeIterated
-- name    : WeilConjectures_CurveTrace_PerfectGodementBaseChangeIterated
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:54.19308+00:00
-- url     : https://prove2.me/theorems/12df1156-70f6-58b1-873d-6e03d33240f3
-- title:
--   Iterated Godement quotients and terms under an isomorphism
-- statement:
--   `quotientIterBaseChange f q`, `termBaseChange f q`: the comparisons of the $q$-th iterated quotient and of the $q$-th term of the Godement complex along an isomorphism $f$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ee.hex_f8.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeQuotient
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Iterated Godement quotients and terms under an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open CategoryTheory.Functor
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

/-- The comparison of iterated Godement quotients along an isomorphism. -/
def quotientIterBaseChange : (q : ℕ) →
    quotientIter Y q ⋙ smallEtalePullback f ⟶ smallEtalePullback f ⋙ quotientIter X q
  | 0 => 𝟙 (smallEtalePullback f)
  | q + 1 =>
    (Functor.associator (quotientIter Y q) (quotient Y) (smallEtalePullback f)).hom ≫
      whiskerLeft (quotientIter Y q) (quotientBaseChange f) ≫
      (Functor.associator (quotientIter Y q) (smallEtalePullback f) (quotient X)).inv ≫
      whiskerRight (quotientIterBaseChange q) (quotient X) ≫
      (Functor.associator (smallEtalePullback f) (quotientIter X q) (quotient X)).hom

theorem quotientIterBaseChange_succ (q : ℕ) (F : SmallEtaleAbelianSheaf Y) :
    (quotientIterBaseChange f (q + 1)).app F =
      quotientBaseChangeMap f ((quotientIter Y q).obj F) ≫
        (quotient X).map ((quotientIterBaseChange f q).app F) := by
  simp only [quotientIterBaseChange, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp, Category.comp_id]
  rfl

/-- The comparison of terms of the Godement complex along an isomorphism. -/
def termBaseChange (q : ℕ) :
    Normalized.termFunctor Y q ⋙ smallEtalePullback f ⟶
      smallEtalePullback f ⋙ Normalized.termFunctor X q :=
  (Functor.associator (quotientIter Y q) (step Y) (smallEtalePullback f)).hom ≫
    whiskerLeft (quotientIter Y q) (stepBaseChange f) ≫
    (Functor.associator (quotientIter Y q) (smallEtalePullback f) (step X)).inv ≫
    whiskerRight (quotientIterBaseChange f q) (step X) ≫
    (Functor.associator (smallEtalePullback f) (quotientIter X q) (step X)).hom

theorem termBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf Y) :
    (termBaseChange f q).app F =
      (stepBaseChange f).app ((quotientIter Y q).obj F) ≫
        (step X).map ((quotientIterBaseChange f q).app F) := by
  simp only [termBaseChange, NatTrans.comp_app, Functor.associator_hom_app,
    Functor.associator_inv_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Category.id_comp, Category.comp_id]

end WeilConjectures.CurveTrace.Godement


