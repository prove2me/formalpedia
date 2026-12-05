-- Prove2me | Definitions.hex_92.hex_73.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkHomotopy
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkHomotopy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:19.152149+00:00
-- url     : https://prove2.me/theorems/92735fa8-991d-52d9-ba3c-b6a8deccf277
-- title:
--   The contracting homotopy of the stalk resolution
-- statement:
--   `fibreNatHomotopyComponent`, `fibreNatHomotopy`: the contraction steps assemble into a homotopy from the identity of the stalk of the Godement complex to retraction followed by augmentation, natural in the sheaf.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_da.hex_bb.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkRows

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The contracting homotopy of the stalk resolution -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0}) (x : X) (F : SmallEtaleAbelianSheaf X)

theorem fibreNatResolution_d (q : ℕ) : (fibreNatResolution X x F).d q (q + 1) =
    (sf (point X x)).map ((Normalized.boundary X q).app F) := by
  simp only [fibreNatResolution, Functor.mapHomologicalComplex_obj_d,
    Normalized.complex, CochainComplex.of_d]

/-- A component of the homotopy on the stalk of the Godement complex. -/
def fibreNatHomotopyComponent (i j : ℕ) :
    (fibreNatResolution X x F).X i ⟶ (fibreNatResolution X x F).X j :=
  if h : i = j + 1 then ((fibreNatResolution X x F).XIsoOfEq h).hom ≫
    fibreContractionStep X x j F else 0

@[simp] theorem fibreNatHomotopyComponent_succ (q : ℕ) :
    fibreNatHomotopyComponent X x F (q + 1) q = fibreContractionStep X x q F := by
  simp only [fibreNatHomotopyComponent, dif_pos rfl, dite_true, ite_true, XIsoOfEq_rfl, Iso.refl_hom, Category.id_comp]

/-- The homotopy on the stalk of the Godement complex. -/
def fibreNatHomotopy : Homotopy (𝟙 (fibreNatResolution X x F))
    (fibreNatRetraction X x F ≫ fibreNatAugmentation X x F) where
  hom := fibreNatHomotopyComponent X x F
  zero i j hij := by
    dsimp only [fibreNatHomotopyComponent]
    rw [dif_neg (by intro h; exact hij (by change j + 1 = i; omega))]
  comm i := by
    rw [dNext_eq _ (show (ComplexShape.up ℕ).Rel i (i + 1) from rfl)]
    cases i with
    | zero =>
        rw [prevD_eq_zero _ 0 (by simp)]
        simp only [fibreNatHomotopyComponent_succ, fibreNatResolution_d, comp_f,
          fibreNatRetraction_zero, fibreNatAugmentation_zero, id_f, add_zero]
        rw [fibreBoundary_contractionStep]
        dsimp only [quotientIter, Functor.id_obj]
        simp only [sub_add_cancel]
        rfl
    | succ q =>
        rw [prevD_eq _ (show (ComplexShape.up ℕ).Rel q (q + 1) from rfl)]
        simp only [fibreNatHomotopyComponent_succ, fibreNatResolution_d, comp_f,
          fibreNatRetraction_succ, zero_comp, id_f, add_zero]
        exact (fibreContractionStep_identity X x q F).symm

theorem fibreNatHomotopy_naturality {H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) (i j : ℕ) :
    (((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℕ)).map
      ((Normalized.complexFunctor X).map f)).f i ≫ (fibreNatHomotopy X x H).hom i j =
    (fibreNatHomotopy X x F).hom i j ≫
      (((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((Normalized.complexFunctor X).map f)).f j := by
  change _ ≫ fibreNatHomotopyComponent X x H i j = fibreNatHomotopyComponent X x F i j ≫ _
  by_cases h : i = j + 1
  · subst i
    simp only [fibreNatHomotopyComponent_succ]
    exact fibreContractionStep_naturality X x j f
  · simp only [fibreNatHomotopyComponent, dif_neg h, comp_zero, zero_comp]

end WeilConjectures.CurveTrace.CoefficientComplex


