-- Prove2me | Definitions.hex_d3.hex_83.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkContraction
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkContraction
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:15.161142+00:00
-- url     : https://prove2.me/theorems/d383451e-a23d-5b6e-a189-f549afdb5414
-- title:
--   A contracting homotopy at each point
-- statement:
--   `fibreContractionStep X x q F`: at a canonical point, the map from the $(q+1)$-st to the $q$-th term of the stalk of the Godement resolution; it is natural, and with the differential satisfies $dh+hd=\mathrm{id}$ in positive degrees.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ac.hex_9b.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkCokernel
import Definitions.hex_2f.hex_a4.Def_WeilConjectures_CurveTrace_PerfectGodementNormalized

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A contracting homotopy at each point -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0}) (x : X)

/-- One step of the contracting homotopy of the stalk of the Godement resolution. -/
def fibreContractionStep (q : ℕ) (F : SmallEtaleAbelianSheaf X) :
    (sf (point X x)).obj ((Normalized.termFunctor X (q + 1)).obj F) ⟶
      (sf (point X x)).obj ((Normalized.termFunctor X q).obj F) :=
  fibreUnitRetraction X x ((quotientIter X (q + 1)).obj F) ≫
    fibreCokernelSection X x ((quotientIter X q).obj F)

@[reassoc]
theorem fibreContractionStep_naturality (q : ℕ)
    {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    (sf (point X x)).map ((Normalized.termFunctor X (q + 1)).map f) ≫
      fibreContractionStep X x q H =
    fibreContractionStep X x q F ≫
      (sf (point X x)).map ((Normalized.termFunctor X q).map f) := by
  dsimp only [fibreContractionStep, Normalized.termFunctor, Functor.comp_map]
  rw [fibreUnitRetraction_naturality_assoc]
  rw [Category.assoc]
  congr 1
  exact fibreCokernelSection_naturality X x ((quotientIter X q).map f)

@[reassoc]
theorem fibreBoundary_contractionStep (q : ℕ) (F : SmallEtaleAbelianSheaf X) :
    (sf (point X x)).map ((Normalized.boundary X q).app F) ≫ fibreContractionStep X x q F =
      𝟙 _ - fibreUnitRetraction X x ((quotientIter X q).obj F) ≫
        (sf (point X x)).map ((unit X).app ((quotientIter X q).obj F)) := by
  rw [Normalized.boundary_app, Functor.map_comp]
  dsimp only [fibreContractionStep]
  dsimp only [Normalized.termFunctor, quotientIter, Functor.comp_obj]
  simp only [Category.assoc, fibreUnitRetraction_unit_assoc, Category.id_comp]
  exact fibreProjection_section X x ((quotientIter X q).obj F)

@[reassoc]
theorem fibreContractionStep_boundary (q : ℕ) (F : SmallEtaleAbelianSheaf X) :
    fibreContractionStep X x q F ≫ (sf (point X x)).map ((Normalized.boundary X q).app F) =
      fibreUnitRetraction X x ((quotientIter X (q + 1)).obj F) ≫
        (sf (point X x)).map ((unit X).app ((quotientIter X (q + 1)).obj F)) := by
  rw [Normalized.boundary_app, Functor.map_comp]
  dsimp only [fibreContractionStep]
  rw [Category.assoc, fibreCokernelSection_projection_assoc]

theorem fibreContractionStep_identity (q : ℕ) (F : SmallEtaleAbelianSheaf X) :
    (sf (point X x)).map ((Normalized.boundary X (q + 1)).app F) ≫
        fibreContractionStep X x (q + 1) F +
      fibreContractionStep X x q F ≫ (sf (point X x)).map ((Normalized.boundary X q).app F) = 𝟙 _ := by
  rw [fibreBoundary_contractionStep, fibreContractionStep_boundary]
  exact sub_add_cancel _ _

end WeilConjectures.CurveTrace.CoefficientComplex


