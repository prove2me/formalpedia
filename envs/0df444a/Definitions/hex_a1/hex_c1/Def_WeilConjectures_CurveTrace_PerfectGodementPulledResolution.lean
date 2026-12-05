-- Prove2me | Definitions.hex_a1.hex_c1.Def_WeilConjectures_CurveTrace_PerfectGodementPulledResolution
-- name    : WeilConjectures_CurveTrace_PerfectGodementPulledResolution
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:31:47.696929+00:00
-- url     : https://prove2.me/theorems/a1c17c24-e866-534f-a5e7-2b107736afd4
-- title:
--   The pulled-back Godement resolution as a resolution
-- statement:
--   For an isomorphism of schemes $f:X\to Y$: `pulledNormalizedNat`, `pulledNormalizedPlus`: $f^{*}$ of the Godement resolution of $F$; `pulledNormalizedAugmentationNat`, `pulledNormalizedAugmentationPlus`: its augmentations from $f^{*}F$, quasi-isomorphisms (instances); `pulledNormalizedComparisonPlus`: the comparison with the Godement resolution of $f^{*}F$, compatible with augmentations.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_d7.Def_WeilConjectures_CurveTrace_AcyclicComparisonNaturality
import Definitions.hex_54.hex_dc.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackResolution

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pulled-back Godement resolution as a resolution -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f] (F : SmallEtaleAbelianSheaf Y)

/-- The pullback of the Godement resolution, indexed by natural numbers. -/
abbrev pulledNormalizedNat :=
  ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).obj (Normalized.complex Y F)

/-- The augmentation of the pulled-back Godement resolution. -/
def pulledNormalizedAugmentationNat :
    (CochainComplex.single₀ (SmallEtaleAbelianSheaf X)).obj ((smallEtalePullback f).obj F) ⟶
      pulledNormalizedNat f F :=
  (singleMapHomologicalComplex (smallEtalePullback f) (ComplexShape.up ℕ) 0).inv.app F ≫
    ((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).map
      (Normalized.augmentation Y F)

/-- The pulled-back augmentation is a quasi-isomorphism. Registered as an instance. -/
instance pulledNormalizedAugmentationNat_quasiIso : QuasiIso (pulledNormalizedAugmentationNat f F) := by
  dsimp only [pulledNormalizedAugmentationNat]
  infer_instance

/-- The pulled-back Godement resolution as a bounded-below complex. -/
abbrev pulledNormalizedPlus : CochainComplex.Plus (SmallEtaleAbelianSheaf X) :=
  ⟨pulledNormalizedExtended f F, 0, inferInstance⟩

/-- The augmentation of the pulled-back resolution as bounded-below complexes. -/
def pulledNormalizedAugmentationPlus :
    DerivedResolution.singlePlus ((smallEtalePullback f).obj F) ⟶ pulledNormalizedPlus f F :=
  ObjectProperty.homMk
    ((extendSingleIso ComplexShape.embeddingUpNat ((smallEtalePullback f).obj F) 0 (0 : ℤ) rfl).inv ≫
      extendMap (pulledNormalizedAugmentationNat f F) ComplexShape.embeddingUpNat)

/-- The bounded-below augmentation is a quasi-isomorphism. Registered as an instance. -/
instance pulledNormalizedAugmentationPlus_quasiIso : QuasiIso (pulledNormalizedAugmentationPlus f F).hom := by
  change QuasiIso
    ((extendSingleIso ComplexShape.embeddingUpNat ((smallEtalePullback f).obj F) 0 (0 : ℤ) rfl).inv ≫
      extendMap (pulledNormalizedAugmentationNat f F) ComplexShape.embeddingUpNat)
  infer_instance

/-- The comparison of the pulled-back resolution with the Godement resolution of the pullback. -/
def pulledNormalizedComparisonPlus :
    pulledNormalizedPlus f F ⟶ Normalized.plus X ((smallEtalePullback f).obj F) :=
  ObjectProperty.homMk (extendMap (normalizedComplexBaseChange f F) ComplexShape.embeddingUpNat)

theorem pulledNormalizedAugmentation_compare :
    pulledNormalizedAugmentationPlus f F ≫ pulledNormalizedComparisonPlus f F =
      Normalized.augmentationPlus X ((smallEtalePullback f).obj F) := by
  have h : pulledNormalizedAugmentationNat f F ≫ normalizedComplexBaseChange f F =
      Normalized.augmentation X ((smallEtalePullback f).obj F) := by
    simpa only [pulledNormalizedAugmentationNat, Category.assoc] using
      normalizedComplexBaseChange_augmentation f F
  ext : 1
  change ((extendSingleIso ComplexShape.embeddingUpNat ((smallEtalePullback f).obj F) 0 (0 : ℤ) rfl).inv ≫
      extendMap (pulledNormalizedAugmentationNat f F) ComplexShape.embeddingUpNat) ≫
      extendMap (normalizedComplexBaseChange f F) ComplexShape.embeddingUpNat =
    (extendSingleIso ComplexShape.embeddingUpNat ((smallEtalePullback f).obj F) 0 (0 : ℤ) rfl).inv ≫
      extendMap (Normalized.augmentation X ((smallEtalePullback f).obj F)) ComplexShape.embeddingUpNat
  rw [Category.assoc, ← extendMap_comp]
  exact congrArg (fun a =>
    (extendSingleIso ComplexShape.embeddingUpNat ((smallEtalePullback f).obj F) 0 (0 : ℤ) rfl).inv ≫
      extendMap a ComplexShape.embeddingUpNat) h

end WeilConjectures.CurveTrace.Godement


