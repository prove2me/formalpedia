-- Prove2me | Definitions.hex_00.hex_63.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeAugmentation
-- name    : WeilConjectures_CurveTrace_PerfectGodementBaseChangeAugmentation
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:29:27.814649+00:00
-- url     : https://prove2.me/theorems/006322cf-7607-5d09-b89c-dab10807f34b
-- title:
--   The Godement complex commutes with pullback along an isomorphism
-- statement:
--   For an isomorphism $f:X\to Y$, the comparison of $f^{*}$ of the normalized Godement complex of $F$ with that of $f^{*}F$ respects augmentations and is a quasi-isomorphism (instance `normalizedComplexBaseChange_quasiIso`).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_69.hex_99.Def_WeilConjectures_CurveTrace_PerfectGodementBaseChangeNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement complex commutes with pullback along an isomorphism -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]

theorem normalizedComplexBaseChange_augmentation (F : SmallEtaleAbelianSheaf Y) :
    ((singleMapHomologicalComplex (smallEtalePullback f) (ComplexShape.up ℕ) 0).inv.app F) ≫
      ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).map
        (Normalized.augmentation Y F) ≫ normalizedComplexBaseChange f F =
      Normalized.augmentation X ((smallEtalePullback f).obj F) := by
  apply from_single_hom_ext
  simp only [comp_f, singleMapHomologicalComplex_inv_app_self,
    Functor.mapHomologicalComplex_map_f, Normalized.augmentation_zero]
  change (𝟙 _ ≫ (smallEtalePullback f).map (𝟙 F)) ≫
    (smallEtalePullback f).map ((unit Y).app F) ≫ (termBaseChange f 0).app F = _
  rw [CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  exact termBaseChange_zero_unit f F

/-- The Godement base change comparison is a quasi-isomorphism. Registered as an instance. -/
instance normalizedComplexBaseChange_quasiIso (F : SmallEtaleAbelianSheaf Y) :
    QuasiIso (normalizedComplexBaseChange f F) := by
  let a := ((singleMapHomologicalComplex (smallEtalePullback f) (ComplexShape.up ℕ) 0).inv.app F) ≫
    ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (Normalized.augmentation Y F)
  have : QuasiIso (a ≫ normalizedComplexBaseChange f F) := by
    rw [show a ≫ normalizedComplexBaseChange f F =
      Normalized.augmentation X ((smallEtalePullback f).obj F) from
        normalizedComplexBaseChange_augmentation f F]
    infer_instance
  exact quasiIso_of_comp_left a (normalizedComplexBaseChange f F)

end WeilConjectures.CurveTrace.Godement


