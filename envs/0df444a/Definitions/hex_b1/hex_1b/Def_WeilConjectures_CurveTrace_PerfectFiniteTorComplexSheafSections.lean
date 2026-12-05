-- Prove2me | Definitions.hex_b1.hex_1b.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSections
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:04:56.135126+00:00
-- url     : https://prove2.me/theorems/b11bfeda-7325-54fe-91ec-d23ad8a35601
-- title:
--   Global sections of the Godement double complex
-- statement:
--   `normalizedSheafSectionsIso`: global sections of the Godement resolution, as a functor; `sectionSheafBicomplexFunctorIso`, `sectionSheafBicomplexIso`: global sections of the Godement double complex of $K$ are the double complex of global sections of the Godement resolutions of its terms.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 1000000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_94.hex_72.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSectionsNaturality

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of the Godement double complex -/

noncomputable section
set_option autoImplicit false
open CategoryTheory HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
attribute [local irreducible] normalizedSheafFunctor sectionsFunctor
variable (X : Scheme.{0})

/-- Global sections of the Godement resolution as a natural isomorphism. -/
def normalizedSheafSectionsIso : normalizedSheafFunctor X ⋙
    (CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      sectionsFunctor X :=
  NatIso.ofComponents
    (F := normalizedSheafFunctor X ⋙
      (CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ))
    (G := sectionsFunctor X) (normalizedSheafSectionsComponent X)
    (fun {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) => normalizedSheafSectionsComponent_naturality X f)

/-- Global sections of the Godement double complex, functorially. -/
def sectionSheafBicomplexFunctorIso : sheafBicomplexFunctor X ⋙
    ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).mapHomologicalComplex
      (ComplexShape.up ℤ) ≅ bicomplexFunctor X :=
  Functor.mapHomologicalComplexCompIso (normalizedSheafSectionsIso X) (ComplexShape.up ℤ)

/-- Global sections of the Godement double complex of a complex. -/
def sectionSheafBicomplexIso (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) :
    (((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj ((sheafBicomplexFunctor X).obj K) ≅
      (bicomplexFunctor X).obj K :=
  (sectionSheafBicomplexFunctorIso X).app K

end WeilConjectures.CurveTrace.CoefficientComplex


