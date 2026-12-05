-- Prove2me | Definitions.hex_da.hex_bb.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkRows
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkRows
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:22.743703+00:00
-- url     : https://prove2.me/theorems/dabb737c-8207-52fd-be24-7fb4fa570325
-- title:
--   The stalk of the Godement complex with augmentation and retraction
-- statement:
--   At a canonical point: `fibreNatResolution`: the stalk of the Godement complex; `fibreNatAugmentation`: the stalk of the unit in degree $0$; `fibreNatRetraction`: the projection to the $x$-component in degree $0$, zero above; the retraction splits the augmentation, naturally.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d3.hex_83.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkContraction
import Definitions.hex_1b.hex_56.Def_WeilConjectures_CurveTrace_PerfectNormalizedCoefficientMaps

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk of the Godement complex with augmentation and retraction -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.CoefficientComplex
open Godement
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 500000
variable (X : Scheme.{0}) (x : X)

/-- The stalk at a point of the Godement complex. -/
abbrev fibreNatResolution (F : SmallEtaleAbelianSheaf X) : CochainComplex Ab.{1} ℕ :=
  ((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℕ)).obj (Normalized.complex X F)

/-- The stalk of the augmentation. -/
def fibreNatAugmentation (F : SmallEtaleAbelianSheaf X) :
    (CochainComplex.single₀ Ab.{1}).obj ((sf (point X x)).obj F) ⟶ fibreNatResolution X x F :=
  (CochainComplex.fromSingle₀Equiv _ _).symm
    ⟨(sf (point X x)).map ((unit X).app F), by
      change (sf (point X x)).map ((unit X).app F) ≫
        (sf (point X x)).map ((Normalized.complex X F).d 0 1) = 0
      rw [← Functor.map_comp, Normalized.unit_boundary, Functor.map_zero]⟩

@[simp] theorem fibreNatAugmentation_zero (F : SmallEtaleAbelianSheaf X) :
    (fibreNatAugmentation X x F).f 0 = (sf (point X x)).map ((unit X).app F) :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- The retraction of the stalk complex onto the stalk of the sheaf. -/
def fibreNatRetraction (F : SmallEtaleAbelianSheaf X) :
    fibreNatResolution X x F ⟶
      (CochainComplex.single₀ Ab.{1}).obj ((sf (point X x)).obj F) :=
  (CochainComplex.toSingle₀Equiv _ _).symm (fibreUnitRetraction X x F)

@[simp] theorem fibreNatRetraction_zero (F : SmallEtaleAbelianSheaf X) :
    (fibreNatRetraction X x F).f 0 = fibreUnitRetraction X x F :=
  CochainComplex.toSingle₀Equiv_symm_apply_f_zero _

@[simp] theorem fibreNatRetraction_succ (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    (fibreNatRetraction X x F).f (q + 1) = 0 :=
  CochainComplex.toSingle₀Equiv_symm_apply_f_succ _ _

theorem fibreNatAugmentation_eq_mapped (F : SmallEtaleAbelianSheaf X) :
    fibreNatAugmentation X x F =
      ((singleMapHomologicalComplex (sf (point X x)) (ComplexShape.up ℕ) 0).app F).inv ≫
        ((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℕ)).map
          (Normalized.augmentation X F) := by
  apply HomologicalComplex.from_single_hom_ext
  simp [fibreNatAugmentation, singleMapHomologicalComplex, Normalized.augmentation_zero]

theorem fibreNatAugmentation_retraction (F : SmallEtaleAbelianSheaf X) :
    fibreNatAugmentation X x F ≫ fibreNatRetraction X x F = 𝟙 _ := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [comp_f, fibreNatAugmentation_zero, fibreNatRetraction_zero, id_f]
  exact fibreUnitRetraction_unit X x F

theorem fibreNatRetraction_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    ((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℕ)).map
        ((Normalized.complexFunctor X).map f) ≫ fibreNatRetraction X x H =
      fibreNatRetraction X x F ≫ (CochainComplex.single₀ Ab.{1}).map ((sf (point X x)).map f) := by
  apply HomologicalComplex.to_single_hom_ext
  simp only [comp_f, fibreNatRetraction_zero, CochainComplex.single₀_map_f_zero]
  exact fibreUnitRetraction_naturality X x f

end WeilConjectures.CurveTrace.CoefficientComplex


