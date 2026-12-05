-- Prove2me | Definitions.hex_a9.hex_54.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkTotal
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkTotal
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:51:53.114891+00:00
-- url     : https://prove2.me/theorems/a9548381-f007-5e3b-a964-74a13335f41d
-- title:
--   At a point, a complex is homotopy equivalent to its total Godement resolution
-- statement:
--   For a complex $K$ and a canonical point $x$: `fibreOriginalSingleBicomplex`, `fibreOriginalBicomplex`: the stalks of the one-row and of the Godement double complexes; `fibreOriginalBicomplexUnit`, `fibreOriginalBicomplexRetraction`; `fibreOriginalTotalHomotopy`, `fibreOriginalTotalEquiv`: a homotopy equivalence between their totals, so the unit is a quasi-isomorphism at $x$.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_85.hex_7d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkFunctor
import Definitions.hex_da.hex_21.Def_WeilConjectures_CurveTrace_PerfectResolutionChartTotalContractionHomotopy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # At a point, a complex is homotopy equivalent to its total Godement resolution -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0}) (x : X)
  (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ)

/-- The stalk of the one-row double complex. -/
abbrev fibreOriginalSingleBicomplex : HomologicalComplex₂ Ab.{1} (.up ℤ) (.up ℤ) :=
  ((fibreOriginalSingleFunctor X x).mapHomologicalComplex (.up ℤ)).obj K

/-- The stalk of the Godement double complex. -/
abbrev fibreOriginalBicomplex : HomologicalComplex₂ Ab.{1} (.up ℤ) (.up ℤ) :=
  ((fibreOriginalRowFunctor X x).mapHomologicalComplex (.up ℤ)).obj K

/-- The stalk of the augmentation of double complexes. -/
def fibreOriginalBicomplexUnit :
    fibreOriginalSingleBicomplex X x K ⟶ fibreOriginalBicomplex X x K :=
  ((fibreOriginalRowUnit X x).mapHomologicalComplex (.up ℤ)).app K

/-- The retraction of double complexes at a point. -/
def fibreOriginalBicomplexRetraction :
    fibreOriginalBicomplex X x K ⟶ fibreOriginalSingleBicomplex X x K :=
  ((fibreOriginalRowRetraction X x).mapHomologicalComplex (.up ℤ)).app K

theorem fibreOriginalBicomplexUnit_retraction :
    fibreOriginalBicomplexUnit X x K ≫ fibreOriginalBicomplexRetraction X x K = 𝟙 _ := by
  change (((fibreOriginalRowUnit X x).mapHomologicalComplex (.up ℤ)) ≫
    ((fibreOriginalRowRetraction X x).mapHomologicalComplex (.up ℤ))).app K = _
  rw [← NatTrans.mapHomologicalComplex_comp, fibreOriginalRowUnit_retraction,
    NatTrans.mapHomologicalComplex_id]
  rfl

/-- The homotopy on totals at a point. -/
def fibreOriginalTotalHomotopy :
    Homotopy (𝟙 ((fibreOriginalBicomplex X x K).total (.up ℤ)))
      (HomologicalComplex₂.total.map (fibreOriginalBicomplexRetraction X x K) (.up ℤ) ≫
        HomologicalComplex₂.total.map (fibreOriginalBicomplexUnit X x K) (.up ℤ)) := by
  simpa only [HomologicalComplex₂.total.map_comp, HomologicalComplex₂.total.map_id] using
    ResolutionChart.TotalContraction.totalHomotopy
      (f := 𝟙 (fibreOriginalBicomplex X x K))
      (g := fibreOriginalBicomplexRetraction X x K ≫ fibreOriginalBicomplexUnit X x K)
      (fun i => fibreOriginalRowHomotopy X x (K.X i))
      (fun i i' j j' => fibreOriginalRowHomotopy_naturality X x (K.d i i') j j')

/-- The homotopy equivalence of totals at a point. -/
def fibreOriginalTotalEquiv :
    HomotopyEquiv ((fibreOriginalSingleBicomplex X x K).total (.up ℤ))
      ((fibreOriginalBicomplex X x K).total (.up ℤ)) where
  hom := HomologicalComplex₂.total.map (fibreOriginalBicomplexUnit X x K) (.up ℤ)
  inv := HomologicalComplex₂.total.map (fibreOriginalBicomplexRetraction X x K) (.up ℤ)
  homotopyHomInvId := Homotopy.ofEq (by
    rw [← HomologicalComplex₂.total.map_comp, fibreOriginalBicomplexUnit_retraction,
      HomologicalComplex₂.total.map_id])
  homotopyInvHomId := (fibreOriginalTotalHomotopy X x K).symm

theorem fibreOriginalBicomplexUnit_total_quasiIso :
    QuasiIso (HomologicalComplex₂.total.map (fibreOriginalBicomplexUnit X x K) (.up ℤ)) :=
  (fibreOriginalTotalEquiv X x K).quasiIso_hom

end WeilConjectures.CurveTrace.CoefficientComplex


