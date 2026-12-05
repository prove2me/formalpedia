-- Prove2me | Definitions.hex_25.hex_9b.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkTransport
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkTransport
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:17:48.387185+00:00
-- url     : https://prove2.me/theorems/259b3396-a01f-5819-a194-6720abecead2
-- title:
--   The stalk of the extended Godement resolution
-- statement:
--   `fibreActualRow`, `fibreActualRowIso`: the stalk of the extended Godement resolution and its identification with the extension of the stalk complex; `fibreSingleExtensionIso`; `fibreActualRowAugmentation`, `fibreActualRowRetraction`, `fibreActualRowHomotopy`: the transported augmentation, retraction and homotopy; `fibreActualRowMap`: functoriality.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
import Definitions.hex_ac.hex_bc.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkExtend

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk of the extended Godement resolution -/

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

/-- The stalk of the extended Godement resolution. -/
abbrev fibreActualRow (F : SmallEtaleAbelianSheaf X) : CochainComplex Ab.{1} ℤ :=
  ((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℤ)).obj (Normalized.extended X F)

/-- The stalk of the extended resolution as the extended stalk complex. -/
def fibreActualRowIso (F : SmallEtaleAbelianSheaf X) :
    fibreActualRow X x F ≅ fibreExtendedResolution X x F :=
  mapExtendIso (sf (point X x)) (Normalized.complex X F)

/-- The extension of a single complex. -/
def fibreSingleExtensionIso (F : SmallEtaleAbelianSheaf X) :
    fibreExtendedSingle X x F ≅ (CochainComplex.singleFunctor Ab.{1} 0).obj ((sf (point X x)).obj F) :=
  extendSingleIso ComplexShape.embeddingUpNat ((sf (point X x)).obj F) 0 (0 : ℤ) rfl

/-- The augmentation of the stalk of the extended resolution. -/
def fibreActualRowAugmentation (F : SmallEtaleAbelianSheaf X) :
    (CochainComplex.singleFunctor Ab.{1} 0).obj ((sf (point X x)).obj F) ⟶ fibreActualRow X x F :=
  (fibreSingleExtensionIso X x F).inv ≫ fibreExtendedAugmentation X x F ≫ (fibreActualRowIso X x F).inv

/-- The retraction of the stalk of the extended resolution. -/
def fibreActualRowRetraction (F : SmallEtaleAbelianSheaf X) :
    fibreActualRow X x F ⟶ (CochainComplex.singleFunctor Ab.{1} 0).obj ((sf (point X x)).obj F) :=
  (fibreActualRowIso X x F).hom ≫ fibreExtendedRetraction X x F ≫ (fibreSingleExtensionIso X x F).hom

theorem fibreActualRowAugmentation_retraction (F : SmallEtaleAbelianSheaf X) :
    fibreActualRowAugmentation X x F ≫ fibreActualRowRetraction X x F = 𝟙 _ := by
  simp only [fibreActualRowAugmentation, fibreActualRowRetraction, Category.assoc,
    Iso.inv_hom_id_assoc]
  rw [← Category.assoc (fibreExtendedAugmentation X x F),
    fibreExtendedAugmentation_retraction]
  simp

/-- The homotopy on the stalk of the extended resolution. -/
def fibreActualRowHomotopy (F : SmallEtaleAbelianSheaf X) :
    Homotopy (𝟙 (fibreActualRow X x F))
      (fibreActualRowRetraction X x F ≫ fibreActualRowAugmentation X x F) where
  hom i j := (fibreActualRowIso X x F).hom.f i ≫ (fibreExtendedHomotopy X x F).hom i j ≫
    (fibreActualRowIso X x F).inv.f j
  zero i j hij := by rw [(fibreExtendedHomotopy X x F).zero i j hij, zero_comp, comp_zero]
  comm i := by
    simpa only [Homotopy.compLeft, Homotopy.compRight,
      fibreActualRowRetraction, fibreActualRowAugmentation, Category.assoc,
      Iso.hom_inv_id_assoc, Category.id_comp, Category.comp_id, Iso.hom_inv_id] using
      (((fibreExtendedHomotopy X x F).compLeft (fibreActualRowIso X x F).hom).compRight
        (fibreActualRowIso X x F).inv).comm i

/-- The map of stalks of extended resolutions induced by a map of sheaves. -/
def fibreActualRowMap {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    fibreActualRow X x F ⟶ fibreActualRow X x H :=
  ((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℤ)).map
    (extendMap ((Normalized.complexFunctor X).map f) ComplexShape.embeddingUpNat)

theorem fibreActualRowIso_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    fibreActualRowMap X x f ≫ (fibreActualRowIso X x H).hom =
      (fibreActualRowIso X x F).hom ≫ fibreExtendedMap X x f :=
  mapExtendIso_naturality (sf (point X x)) ((Normalized.complexFunctor X).map f)

theorem fibreActualRowIso_inv_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    fibreExtendedMap X x f ≫ (fibreActualRowIso X x H).inv =
      (fibreActualRowIso X x F).inv ≫ fibreActualRowMap X x f := by
  apply (cancel_mono (fibreActualRowIso X x H).hom).1
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [fibreActualRowIso_naturality, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]

theorem fibreActualRowHomotopy_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H)
    (i j : ℤ) :
    (fibreActualRowMap X x f).f i ≫ (fibreActualRowHomotopy X x H).hom i j =
      (fibreActualRowHomotopy X x F).hom i j ≫ (fibreActualRowMap X x f).f j := by
  have hi := congrArg (fun a => a.f i) (fibreActualRowIso_naturality X x f)
  have hj := congrArg (fun a => a.f j) (fibreActualRowIso_inv_naturality X x f)
  simp only [comp_f] at hi hj
  have hh := congrArg (fun k => (fibreActualRowIso X x F).hom.f i ≫ k ≫
      (fibreActualRowIso X x H).inv.f j) (fibreExtendedHomotopy_naturality X x f i j)
  simp only [Category.assoc] at hh
  dsimp only [fibreActualRowHomotopy]
  calc
    _ = (fibreActualRowIso X x F).hom.f i ≫ (fibreExtendedMap X x f).f i ≫
        (fibreExtendedHomotopy X x H).hom i j ≫ (fibreActualRowIso X x H).inv.f j := by
      rw [← Category.assoc, hi]
      simp only [Category.assoc]
    _ = (fibreActualRowIso X x F).hom.f i ≫ (fibreExtendedHomotopy X x F).hom i j ≫
        (fibreExtendedMap X x f).f j ≫ (fibreActualRowIso X x H).inv.f j := hh
    _ = _ := by rw [hj]; simp only [Category.assoc]

end WeilConjectures.CurveTrace.CoefficientComplex


