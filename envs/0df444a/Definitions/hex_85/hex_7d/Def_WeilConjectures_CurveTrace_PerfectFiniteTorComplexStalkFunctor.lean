-- Prove2me | Definitions.hex_85.hex_7d.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkFunctor
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkFunctor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:48:43.265887+00:00
-- url     : https://prove2.me/theorems/857d0471-7171-50af-9466-c970a3a383a2
-- title:
--   The pointwise homotopy equivalence, as functors
-- statement:
--   At a canonical point: `fibreOriginalSingleFunctor`, `fibreOriginalRowFunctor`: the stalk of the sheaf in degree $0$ and of its Godement resolution; `fibreOriginalRowUnit`, `fibreOriginalRowRetraction`: natural maps with retraction composite the identity; `fibreOriginalRowHomotopy`: a natural homotopy for the other composite.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1a.hex_09.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexSheafBicomplex
import Definitions.hex_a6.hex_89.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkAugmentation
import Definitions.hex_9f.hex_63.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkRetraction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pointwise homotopy equivalence, as functors -/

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

/-- The stalk of a sheaf placed in degree zero, as a functor. -/
abbrev fibreOriginalSingleFunctor : SmallEtaleAbelianSheaf X ⥤ CochainComplex Ab.{1} ℤ :=
  CochainComplex.singleFunctor (SmallEtaleAbelianSheaf X) 0 ⋙
    (sf (point X x)).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The stalk of the Godement resolution, as a functor. -/
abbrev fibreOriginalRowFunctor : SmallEtaleAbelianSheaf X ⥤ CochainComplex Ab.{1} ℤ :=
  normalizedSheafFunctor X ⋙ (sf (point X x)).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The natural augmentation at a point. -/
def fibreOriginalRowUnit : fibreOriginalSingleFunctor X x ⟶ fibreOriginalRowFunctor X x :=
  Functor.whiskerRight (normalizedSheafAugmentation X)
    ((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℤ))

/-- The natural retraction at a point. -/
def fibreOriginalRowRetraction : fibreOriginalRowFunctor X x ⟶ fibreOriginalSingleFunctor X x where
  app F := fibreActualRowRetraction X x F ≫
    ((singleMapHomologicalComplex (sf (point X x)) (ComplexShape.up ℤ) 0).app F).inv
  naturality F H f := by
    dsimp only [Functor.comp_map]
    rw [← Category.assoc]
    erw [fibreActualRowRetraction_naturality]
    simp only [Category.assoc]
    exact congrArg (fun a => fibreActualRowRetraction X x F ≫ a)
      ((singleMapHomologicalComplex (sf (point X x)) (ComplexShape.up ℤ) 0).inv.naturality f)

theorem fibreOriginalRowUnit_app (F : SmallEtaleAbelianSheaf X) :
    (fibreOriginalRowUnit X x).app F =
      ((singleMapHomologicalComplex (sf (point X x)) (ComplexShape.up ℤ) 0).app F).hom ≫
        fibreActualRowAugmentation X x F := by
  rw [fibreActualRowAugmentation_eq_mapped]
  simp only [← Category.assoc, Iso.hom_inv_id, Category.id_comp]
  rfl

theorem fibreOriginalRowUnit_retraction :
    fibreOriginalRowUnit X x ≫ fibreOriginalRowRetraction X x = 𝟙 _ := by
  apply NatTrans.ext
  funext F
  rw [NatTrans.comp_app, fibreOriginalRowUnit_app]
  dsimp only [fibreOriginalRowRetraction]
  simp only [Category.assoc]
  rw [← Category.assoc (fibreActualRowAugmentation X x F),
    fibreActualRowAugmentation_retraction]
  simp
  rfl

/-- The natural homotopy at a point. -/
def fibreOriginalRowHomotopy (F : SmallEtaleAbelianSheaf X) :
    Homotopy (𝟙 ((fibreOriginalRowFunctor X x).obj F))
      ((fibreOriginalRowRetraction X x).app F ≫ (fibreOriginalRowUnit X x).app F) :=
  (fibreActualRowHomotopy X x F).trans (Homotopy.ofEq (by
    rw [fibreOriginalRowUnit_app]
    simp only [fibreOriginalRowRetraction, Category.assoc, Iso.inv_hom_id_assoc]))

theorem fibreOriginalRowHomotopy_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H)
    (i j : ℤ) :
    ((fibreOriginalRowFunctor X x).map f).f i ≫ (fibreOriginalRowHomotopy X x H).hom i j =
      (fibreOriginalRowHomotopy X x F).hom i j ≫ ((fibreOriginalRowFunctor X x).map f).f j := by
  simpa only [fibreOriginalRowHomotopy, Homotopy.trans_hom, Homotopy.ofEq_hom,
    Pi.add_apply, Pi.zero_apply, add_zero, fibreOriginalRowFunctor, fibreActualRow,
    fibreActualRowMap, normalizedSheafFunctor, Functor.comp_map, Functor.comp_obj,
    ComplexShape.Embedding.extendFunctor_obj, ComplexShape.Embedding.extendFunctor_map,
    Godement.Normalized.extended] using
    fibreActualRowHomotopy_naturality X x f i j

end WeilConjectures.CurveTrace.CoefficientComplex


