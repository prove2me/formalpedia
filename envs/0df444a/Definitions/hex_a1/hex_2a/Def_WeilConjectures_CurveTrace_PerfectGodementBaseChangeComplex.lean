-- Prove2me | Definitions.hex_a1.hex_2a.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeComplex
-- name    : WeilConjectures_CurveTrace_PerfectGodementBaseChangeComplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:10:38.255397+00:00
-- url     : https://prove2.me/theorems/a12a068f-0e34-53e0-81d9-db4cdfcfa116
-- title:
--   The comparison of Godement complexes under an isomorphism
-- statement:
--   `normalizedComplexBaseChange f F`: the map from $f^{*}$ of the normalized Godement complex of $F$ to that of $f^{*}F$, compatible with the boundaries.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_df.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeIterated

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison of Godement complexes under an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

theorem termBaseChange_boundary (q : ℕ) (F : SmallEtaleAbelianSheaf Y) :
    (smallEtalePullback f).map ((Normalized.boundary Y q).app F) ≫
        (termBaseChange f (q + 1)).app F =
      (termBaseChange f q).app F ≫
        (Normalized.boundary X q).app ((smallEtalePullback f).obj F) := by
  let A := (quotientIter Y q).obj F
  let B := (quotientIter X q).obj ((smallEtalePullback f).obj F)
  let u := (quotientIterBaseChange f q).app F
  let v := (quotientIterBaseChange f (q + 1)).app F
  have hu : (unit X).app ((smallEtalePullback f).obj ((quotient Y).obj A)) ≫
      (step X).map v = v ≫ (unit X).app ((quotient X).obj B) :=
    ((unit X).naturality v).symm
  have hp : (quotientProjection X).app ((smallEtalePullback f).obj A) ≫
      (quotient X).map u = (step X).map u ≫ (quotientProjection X).app B :=
    ((quotientProjection X).naturality u).symm
  calc
    _ = (smallEtalePullback f).map ((quotientProjection Y).app A) ≫
        ((smallEtalePullback f).map ((unit Y).app ((quotient Y).obj A)) ≫
          (stepBaseChange f).app ((quotient Y).obj A)) ≫ (step X).map v := by
      simp only [Normalized.boundary_app, termBaseChange_app, Functor.map_comp,
        Category.assoc]
      rfl
    _ = (smallEtalePullback f).map ((quotientProjection Y).app A) ≫
        (unit X).app ((smallEtalePullback f).obj ((quotient Y).obj A)) ≫
          (step X).map v := by rw [stepBaseChange_unit]
    _ = (smallEtalePullback f).map ((quotientProjection Y).app A) ≫
        v ≫ (unit X).app ((quotient X).obj B) := by rw [hu]
    _ = (smallEtalePullback f).map ((quotientProjection Y).app A) ≫
        quotientBaseChangeMap f A ≫ (quotient X).map u ≫
          (unit X).app ((quotient X).obj B) := by
      rw [show v = quotientBaseChangeMap f A ≫ (quotient X).map u from
        quotientIterBaseChange_succ f q F, Category.assoc]
    _ = (stepBaseChange f).app A ≫
        (quotientProjection X).app ((smallEtalePullback f).obj A) ≫
          (quotient X).map u ≫ (unit X).app ((quotient X).obj B) := by
      rw [← Category.assoc, ← Category.assoc, quotientBaseChange_projection]
      simp only [Category.assoc]
    _ = (stepBaseChange f).app A ≫ (step X).map u ≫
        (quotientProjection X).app B ≫ (unit X).app ((quotient X).obj B) := by
      rw [← Category.assoc ((quotientProjection X).app _), hp]
      simp only [Category.assoc]
    _ = _ := by
      simp only [Normalized.boundary_app, termBaseChange_app, Category.assoc]
      rfl

/-- The comparison of Godement complexes along an isomorphism. -/
def normalizedComplexBaseChange (F : SmallEtaleAbelianSheaf Y) :
    ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (Normalized.complex Y F) ⟶
      Normalized.complex X ((smallEtalePullback f).obj F) :=
  CochainComplex.ofHom (fun q => (termBaseChange f q).app F) (by
    intro q
    simpa only [Functor.mapHomologicalComplex_obj_d, Normalized.complex,
      CochainComplex.of_d] using (termBaseChange_boundary f q F).symm)

end WeilConjectures.CurveTrace.Godement


