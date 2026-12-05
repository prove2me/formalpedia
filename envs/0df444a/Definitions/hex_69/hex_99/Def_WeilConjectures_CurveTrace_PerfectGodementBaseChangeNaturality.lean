-- Prove2me | Definitions.hex_69.hex_99.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeNaturality
-- name    : WeilConjectures_CurveTrace_PerfectGodementBaseChangeNaturality
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:26:33.674017+00:00
-- url     : https://prove2.me/theorems/6999d777-0f18-545e-8832-491a408aea0a
-- title:
--   Naturality of the Godement comparison
-- statement:
--   The comparison of Godement complexes along an isomorphism is natural in the sheaf, and in degree $0$ it is compatible with the unit.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a1.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of the Godement comparison -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

theorem normalizedComplexBaseChange_naturality {F H : SmallEtaleAbelianSheaf Y}
    (a : F ⟶ H) :
    ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((Normalized.complexFunctor Y).map a) ≫ normalizedComplexBaseChange f H =
      normalizedComplexBaseChange f F ≫
        (Normalized.complexFunctor X).map ((smallEtalePullback f).map a) := by
  ext q : 1
  change (smallEtalePullback f).map ((Normalized.termFunctor Y q).map a) ≫
      (termBaseChange f q).app H =
    (termBaseChange f q).app F ≫ (Normalized.termFunctor X q).map ((smallEtalePullback f).map a)
  exact (termBaseChange f q).naturality a

theorem termBaseChange_zero_unit (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback f).map ((unit Y).app F) ≫ (termBaseChange f 0).app F =
      (unit X).app ((smallEtalePullback f).obj F) := by
  simp only [termBaseChange_app, quotientIterBaseChange, quotientIter,
    Functor.id_obj, NatTrans.id_app, CategoryTheory.Functor.map_id, Category.comp_id]
  exact stepBaseChange_unit f F

end WeilConjectures.CurveTrace.Godement


