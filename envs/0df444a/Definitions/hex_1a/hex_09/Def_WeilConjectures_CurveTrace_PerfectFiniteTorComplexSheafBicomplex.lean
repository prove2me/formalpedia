-- Prove2me | Definitions.hex_1a.hex_09.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBicomplex
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBicomplex
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:45:24.236906+00:00
-- url     : https://prove2.me/theorems/1a099f28-79d6-5f7f-b434-35bf41138a6c
-- title:
--   The Godement double complex of a complex of étale sheaves
-- statement:
--   - `normalizedSheafFunctor X`: the Godement resolution as a functor to $\mathbb Z$-indexed complexes, additive (instance); `normalizedSheafAugmentation`: its augmentation.
--   - `sheafBicomplexFunctor X`: applied termwise to a complex $K$, a double complex; `singleColumnBicomplexFunctor`: $K$ as a one-column double complex; `sheafBicomplexAugmentation`: the map between them; totals exist (instance).
--   - `sheafTotalResolution X K`: the total complex, the Godement resolution of $K$; `sheafTotalUnitOnSingles`: the induced map of totals.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_b5.hex_dc.Def_WeilConjectures_CurveTrace_PerfectComponentsNativeCoproduct
import Definitions.hex_96.hex_33.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexTotal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement double complex of a complex of étale sheaves -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0})

/-- The Godement resolution as a functor to `ℤ`-indexed complexes. -/
def normalizedSheafFunctor : SmallEtaleAbelianSheaf X ⥤
    CochainComplex (SmallEtaleAbelianSheaf X) ℤ :=
  Godement.Normalized.complexFunctor X ⋙
    ComplexShape.embeddingUpNat.extendFunctor (SmallEtaleAbelianSheaf X)

/-- The Godement resolution functor is additive. Registered as an instance. -/
instance normalizedSheafFunctor_additive : (normalizedSheafFunctor X).Additive := by
  letI := ParallelComponents.Coproduct.normalizedFunctor_additive X
  unfold normalizedSheafFunctor
  infer_instance

/-- The augmentation of the Godement resolution as a natural transformation. -/
def normalizedSheafAugmentation :
    CochainComplex.singleFunctor (SmallEtaleAbelianSheaf X) 0 ⟶ normalizedSheafFunctor X where
  app F := (Godement.Normalized.augmentationPlus X F).hom
  naturality F H f := by
    exact congrArg
      (fun a : DerivedResolution.singlePlus F ⟶ Godement.Normalized.plus X H => a.hom)
      (Godement.Normalized.augmentationPlus_coefficient_naturality X f)

/-- The Godement double complex of a complex of sheaves. -/
def sheafBicomplexFunctor : CochainComplex (SmallEtaleAbelianSheaf X) ℤ ⥤
    HomologicalComplex₂ (SmallEtaleAbelianSheaf X) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (normalizedSheafFunctor X).mapHomologicalComplex (ComplexShape.up ℤ)

/-- A complex as a double complex concentrated in one row. -/
def singleColumnBicomplexFunctor : CochainComplex (SmallEtaleAbelianSheaf X) ℤ ⥤
    HomologicalComplex₂ (SmallEtaleAbelianSheaf X) (ComplexShape.up ℤ) (ComplexShape.up ℤ) :=
  (CochainComplex.singleFunctor (SmallEtaleAbelianSheaf X) 0).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The augmentation from the one-row double complex to the Godement double complex. -/
def sheafBicomplexAugmentation : singleColumnBicomplexFunctor X ⟶ sheafBicomplexFunctor X :=
  (normalizedSheafAugmentation X).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Double complexes of étale sheaves have total complexes. Registered as an instance. -/
instance sheafBicomplex_hasTotal
    (B : HomologicalComplex₂ (SmallEtaleAbelianSheaf X) (ComplexShape.up ℤ) (ComplexShape.up ℤ)) :
    B.HasTotal (ComplexShape.up ℤ) := by
  letI : HasColimitsOfSize.{1,1} (SmallEtaleAbelianSheaf X) :=
    IsGrothendieckAbelian.hasColimits (SmallEtaleAbelianSheaf X)
  letI : HasColimitsOfSize.{0,0} (SmallEtaleAbelianSheaf X) :=
    hasColimitsOfSizeShrink.{0,0} (SmallEtaleAbelianSheaf X)
  intro q
  infer_instance

/-- The total complex of the Godement double complex. -/
def sheafTotalResolution (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) :
    CochainComplex (SmallEtaleAbelianSheaf X) ℤ :=
  ((sheafBicomplexFunctor X).obj K).total (ComplexShape.up ℤ)

/-- The map of totals induced by the augmentation. -/
def sheafTotalUnitOnSingles (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) :
    ((singleColumnBicomplexFunctor X).obj K).total (ComplexShape.up ℤ) ⟶
      sheafTotalResolution X K :=
  HomologicalComplex₂.total.map ((sheafBicomplexAugmentation X).app K) (ComplexShape.up ℤ)

end WeilConjectures.CurveTrace.CoefficientComplex


