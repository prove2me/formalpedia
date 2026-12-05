-- Prove2me | Definitions.hex_f6.hex_3c.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafTotalSections
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafTotalSections
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T04:45:25.16389+00:00
-- url     : https://prove2.me/theorems/f63cec16-01e7-5722-b2ac-1b6a1e39cd2c
-- title:
--   Global sections of the total Godement resolution
-- statement:
--   `sheafTotalSectionsIso X K a`: for $K$ in degrees $\ge a$, global sections of its total Godement resolution are the total complex of the double complex of global sections.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 200000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_70.hex_f8.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBounds
import Definitions.hex_b1.hex_1b.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafSections
import Definitions.hex_a8.hex_cb.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalFiniteFunctorIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Global sections of the total Godement resolution -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 200000
attribute [local irreducible] normalizedSheafFunctor sectionsFunctor
variable (X : Scheme.{0})

set_option maxHeartbeats 800000 in

/-- Global sections of the total Godement resolution as a total complex. -/
def sheafTotalSectionsIso (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ)
    (a : ℤ) [K.IsStrictlyGE a] :
    ((CompactSupportModel.sectionsFunctor (X := X)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (sheafTotalResolution X K) ≅ (abelianTotalFunctor X).obj K :=
  ResolutionChart.TotalFiniteFunctor.totalFunctorIso CompactSupportModel.sectionsFunctor
    ((sheafBicomplexFunctor X).obj K) a 0 (sheafBicomplex_vanish X K a) ≪≫
    HomologicalComplex₂.total.mapIso (sectionSheafBicomplexIso X K) (ComplexShape.up ℤ)

end WeilConjectures.CurveTrace.CoefficientComplex


