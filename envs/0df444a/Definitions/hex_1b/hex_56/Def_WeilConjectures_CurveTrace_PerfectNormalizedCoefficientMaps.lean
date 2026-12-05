-- Prove2me | Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
-- name    : WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:42:20.572466+00:00
-- url     : https://prove2.me/theorems/1b561bc9-48f8-5611-9754-74257b6fdb81
-- title:
--   Coefficient maps between Godement resolutions
-- statement:
--   For $a:F\to H$: `singleCoefficientMap`: $a$ between single complexes; `plusCoefficientMap`: the induced map of Godement resolutions, compatible with augmentations.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ca.hex_47.Def_WeilConjectures_CurveTrace_PerfectAcyclicCoefficientNaturality
import Definitions.hex_45.hex_e3.Def_WeilConjectures_CurveTrace_PerfectNormalizedDerived

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Coefficient maps between Godement resolutions -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement.Normalized

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0}) {F H : SmallEtaleAbelianSheaf X} (a : F ⟶ H)

/-- A map of sheaves as a map of single complexes. -/
def singleCoefficientMap : DerivedResolution.singlePlus F ⟶ DerivedResolution.singlePlus H :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor (SmallEtaleAbelianSheaf X) 0).map a)

/-- The induced map of Godement resolutions. -/
def plusCoefficientMap : plus X F ⟶ plus X H :=
  ObjectProperty.homMk (extendMap ((complexFunctor X).map a) ComplexShape.embeddingUpNat)

theorem augmentationPlus_coefficient_naturality :
    singleCoefficientMap X a ≫ augmentationPlus X H =
      augmentationPlus X F ≫ plusCoefficientMap X a := by
  ext : 1
  apply HomologicalComplex.from_single_hom_ext
  simp only [comp_f]
  change a ≫ ((extendSingleIso ComplexShape.embeddingUpNat H 0 (0 : ℤ) rfl).inv ≫
      extendMap (augmentation X H) ComplexShape.embeddingUpNat).f 0 =
    ((extendSingleIso ComplexShape.embeddingUpNat F 0 (0 : ℤ) rfl).inv ≫
      extendMap (augmentation X F) ComplexShape.embeddingUpNat).f 0 ≫
        (extendMap ((complexFunctor X).map a) ComplexShape.embeddingUpNat).f 0
  simp only [comp_f, extendSingleIso_inv_f]
  rw [extendMap_f (augmentation X H) ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl,
    extendMap_f (augmentation X F) ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl,
    extendMap_f ((complexFunctor X).map a) ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl]
  simp only [complexFunctor, Category.assoc, Iso.inv_hom_id_assoc, augmentation_zero,
    singleObjXSelf]
  change a ≫ (unit X).app H ≫ _ = (unit X).app F ≫ (step X).map a ≫ _
  have h : a ≫ (unit X).app H = (unit X).app F ≫ (step X).map a :=
    (unit X).naturality a
  simpa only [Category.assoc] using congrArg
    (fun b : F ⟶ (step X).obj H =>
      b ≫ ((complex X H).extendXIso ComplexShape.embeddingUpNat (i := 0) (i' := 0) rfl).inv) h

end WeilConjectures.CurveTrace.Godement.Normalized


