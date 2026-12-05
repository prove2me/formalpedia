-- Prove2me | Definitions.hex_1c.hex_65.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackComplex
-- name    : WeilConjectures_CurveTrace_PerfectGodementPullbackComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:44:09.702385+00:00
-- url     : https://prove2.me/theorems/1c65b04e-a695-5590-bf97-a6337daccd79
-- title:
--   Global sections of Godement complexes under pullback
-- statement:
--   For an isomorphism of schemes $f:X\to Y$: `natSectionsPullback f F`: the map from global sections of the Godement complex of $F$ to those of $f^{*}F$, termwise the pullback of sections followed by the Godement comparison, natural in $F$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_65.hex_26.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackSections
import Definitions.hex_14.hex_5b.Def_WeilConjectures_CurveTrace_PerfectNormalizedGroupComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of Godement complexes under pullback -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

/-- The map of global sections of Godement complexes along an isomorphism. -/
def natSectionsPullback (F : SmallEtaleAbelianSheaf Y) :
    (Normalized.natSectionsFunctor Y).obj F ⟶
      (Normalized.natSectionsFunctor X).obj ((smallEtalePullback f).obj F) :=
  (NatTrans.mapHomologicalComplex (sectionsPullback f) (ComplexShape.up ℕ)).app
      (Normalized.complex Y F) ≫
    ((Functor.mapHomologicalComplexCompIso
      (Iso.refl (smallEtalePullback f ⋙ CompactSupportModel.sectionsFunctor))
        (ComplexShape.up ℕ)).app (Normalized.complex Y F)).inv ≫
    ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex
      (ComplexShape.up ℕ)).map (normalizedComplexBaseChange f F)

theorem natSectionsPullback_f (F : SmallEtaleAbelianSheaf Y) (q : ℕ) :
    (natSectionsPullback f F).f q =
      (sectionsPullback f).app ((Normalized.termFunctor Y q).obj F) ≫
        (CompactSupportModel.sectionsFunctor (X := X)).map ((termBaseChange f q).app F) := by
  simp [natSectionsPullback]
  change (sectionsPullback f).app ((Normalized.termFunctor Y q).obj F) ≫
    𝟙 _ ≫ CompactSupportModel.sectionsFunctor.map ((termBaseChange f q).app F) = _
  rw [Category.id_comp]
  rfl

theorem natSectionsPullback_naturality {F H : SmallEtaleAbelianSheaf Y} (a : F ⟶ H) :
    (Normalized.natSectionsFunctor Y).map a ≫ natSectionsPullback f H =
      natSectionsPullback f F ≫
        (Normalized.natSectionsFunctor X).map ((smallEtalePullback f).map a) := by
  ext q : 1
  change CompactSupportModel.sectionsFunctor.map ((Normalized.termFunctor Y q).map a) ≫
      (natSectionsPullback f H).f q =
    (natSectionsPullback f F).f q ≫ CompactSupportModel.sectionsFunctor.map
      ((Normalized.termFunctor X q).map ((smallEtalePullback f).map a))
  rw [natSectionsPullback_f, natSectionsPullback_f]
  have hs := (sectionsPullback f).naturality ((Normalized.termFunctor Y q).map a)
  change CompactSupportModel.sectionsFunctor.map ((Normalized.termFunctor Y q).map a) ≫
      (sectionsPullback f).app ((Normalized.termFunctor Y q).obj H) =
    (sectionsPullback f).app ((Normalized.termFunctor Y q).obj F) ≫
      CompactSupportModel.sectionsFunctor.map
        ((smallEtalePullback f).map ((Normalized.termFunctor Y q).map a)) at hs
  have ht : (smallEtalePullback f).map ((Normalized.termFunctor Y q).map a) ≫
      (termBaseChange f q).app H =
    (termBaseChange f q).app F ≫
      (Normalized.termFunctor X q).map ((smallEtalePullback f).map a) :=
    (termBaseChange f q).naturality a
  rw [← Category.assoc, hs, Category.assoc, ← Functor.map_comp, ht,
    Functor.map_comp, ← Category.assoc]

end WeilConjectures.CurveTrace.Godement


