-- Prove2me | Definitions.hex_9f.hex_63.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkRetraction
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkRetraction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:18:52.696706+00:00
-- url     : https://prove2.me/theorems/9f63f7ab-a827-54f5-a99d-e47230f1b7d6
-- title:
--   Naturality of the pointwise retractions
-- statement:
--   Extension of single complexes is natural, and the retractions of the stalk resolutions are natural in the sheaf.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_9b.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkTransport

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Naturality of the pointwise retractions -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000

theorem singleExtension_hom_naturality {C : Type*} [CategoryTheory.Category C]
    [Preadditive C] [HasZeroObject C] {A B : C} (f : A ⟶ B) :
    extendMap ((CochainComplex.single₀ C).map f) ComplexShape.embeddingUpNat ≫
        (extendSingleIso ComplexShape.embeddingUpNat B 0 (0 : ℤ) rfl).hom =
      (extendSingleIso ComplexShape.embeddingUpNat A 0 (0 : ℤ) rfl).hom ≫
        (CochainComplex.singleFunctor C 0).map f := by
  apply HomologicalComplex.to_single_hom_ext
  simp [comp_f, extendMap_f, extendSingleIso_hom_f, single_map_f_self,
    singleObjXSelf, CochainComplex.singleFunctor, CochainComplex.singleFunctors]

variable (X : Scheme.{0}) (x : X)

theorem fibreExtendedRetraction_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    fibreExtendedMap X x f ≫ fibreExtendedRetraction X x H =
      fibreExtendedRetraction X x F ≫
        extendMap ((CochainComplex.single₀ Ab.{1}).map ((sf (point X x)).map f))
          ComplexShape.embeddingUpNat := by
  dsimp only [fibreExtendedMap, fibreExtendedRetraction]
  rw [← extendMap_comp, ← extendMap_comp]
  exact congrArg (fun a => extendMap a ComplexShape.embeddingUpNat)
    (fibreNatRetraction_naturality X x f)

theorem fibreActualRowRetraction_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    fibreActualRowMap X x f ≫ fibreActualRowRetraction X x H =
      fibreActualRowRetraction X x F ≫
        (CochainComplex.singleFunctor Ab.{1} 0).map ((sf (point X x)).map f) := by
  dsimp only [fibreActualRowRetraction]
  rw [← Category.assoc, fibreActualRowIso_naturality]
  simp only [Category.assoc]
  rw [← Category.assoc (fibreExtendedMap X x f), fibreExtendedRetraction_naturality]
  simp only [Category.assoc]
  rw [show extendMap ((CochainComplex.single₀ Ab.{1}).map ((sf (point X x)).map f))
      ComplexShape.embeddingUpNat ≫ (fibreSingleExtensionIso X x H).hom =
        (fibreSingleExtensionIso X x F).hom ≫
          (CochainComplex.singleFunctor Ab.{1} 0).map ((sf (point X x)).map f) from
    singleExtension_hom_naturality ((sf (point X x)).map f)]

end WeilConjectures.CurveTrace.CoefficientComplex


