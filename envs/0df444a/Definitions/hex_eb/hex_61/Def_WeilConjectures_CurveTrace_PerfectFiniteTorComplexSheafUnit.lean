-- Prove2me | Definitions.hex_eb.hex_61.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafUnit
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafUnit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:02:44.782348+00:00
-- url     : https://prove2.me/theorems/eb611a31-cadf-57b0-8a23-eacfb9eaddac
-- title:
--   The total Godement resolution is a resolution, checked at points
-- statement:
--   For $K$ in degrees $\ge a$: the one-row double complex vanishes outside $i\ge a$, $j\ge0$; `fibreSingleTotalIso`, `fibreSheafTotalIso`: stalks at a canonical point commute with the totals; the map of totals is a quasi-isomorphism at every point, hence a quasi-isomorphism.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1a.hex_2a.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexPointQuasiIso
import Definitions.hex_70.hex_f8.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBounds
import Definitions.hex_a9.hex_54.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkTotal
import Definitions.hex_a8.hex_cb.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalFiniteFunctorIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The total Godement resolution is a resolution, checked at points -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0})

theorem singleColumnBicomplex_vanish
    (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) (a : ℤ) [K.IsStrictlyGE a]
    (i j : ℤ) (h : i < a ∨ j < 0) :
    IsZero ((((singleColumnBicomplexFunctor X).obj K).X i).X j) := by
  rcases h with hi | hj
  · exact (HomologicalComplex.eval _ (.up ℤ) j).map_isZero
      ((CochainComplex.singleFunctor (SmallEtaleAbelianSheaf X) 0).map_isZero
        (K.isZero_of_isStrictlyGE a i hi))
  · exact HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (K.X i) j (by omega)

/-- The stalk of the total of the one-row double complex. -/
def fibreSingleTotalIso (x : X)
    (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    ((sf (point X x)).mapHomologicalComplex (.up ℤ)).obj
      (((singleColumnBicomplexFunctor X).obj K).total (.up ℤ)) ≅
        (fibreOriginalSingleBicomplex X x K).total (.up ℤ) :=
  ResolutionChart.TotalFiniteFunctor.totalFunctorIso (sf (point X x))
    ((singleColumnBicomplexFunctor X).obj K) a 0 (singleColumnBicomplex_vanish X K a)

/-- The stalk of the total Godement resolution. -/
def fibreSheafTotalIso (x : X)
    (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    ((sf (point X x)).mapHomologicalComplex (.up ℤ)).obj (sheafTotalResolution X K) ≅
      (fibreOriginalBicomplex X x K).total (.up ℤ) :=
  ResolutionChart.TotalFiniteFunctor.totalFunctorIso (sf (point X x))
    ((sheafBicomplexFunctor X).obj K) a 0 (sheafBicomplex_vanish X K a)

theorem pointSheafTotalUnitOnSingles_quasiIso (x : X)
    (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    QuasiIso (((sf (point X x)).mapHomologicalComplex (.up ℤ)).map
      (sheafTotalUnitOnSingles X K)) := by
  have he := ResolutionChart.TotalFiniteFunctor.totalFunctorIso_naturality
    (sf (point X x)) a 0 (singleColumnBicomplex_vanish X K a)
    ((sheafBicomplexAugmentation X).app K) a 0 (sheafBicomplex_vanish X K a)
  change ((sf (point X x)).mapHomologicalComplex (.up ℤ)).map
      (sheafTotalUnitOnSingles X K) ≫ (fibreSheafTotalIso X x K a).hom =
    (fibreSingleTotalIso X x K a).hom ≫
      HomologicalComplex₂.total.map (fibreOriginalBicomplexUnit X x K) (.up ℤ) at he
  letI := fibreOriginalBicomplexUnit_total_quasiIso X x K
  letI : QuasiIso (((sf (point X x)).mapHomologicalComplex (.up ℤ)).map
      (sheafTotalUnitOnSingles X K) ≫ (fibreSheafTotalIso X x K a).hom) := by
    rw [he]
    infer_instance
  exact quasiIso_of_comp_right _ (fibreSheafTotalIso X x K a).hom

theorem sheafTotalUnitOnSingles_quasiIso
    (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    QuasiIso (sheafTotalUnitOnSingles X K) :=
  quasiIso_of_pointwise X _ (fun x => pointSheafTotalUnitOnSingles_quasiIso X x K a)

end WeilConjectures.CurveTrace.CoefficientComplex


