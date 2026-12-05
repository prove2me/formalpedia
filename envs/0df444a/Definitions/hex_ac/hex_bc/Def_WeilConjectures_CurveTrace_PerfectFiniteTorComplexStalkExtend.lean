-- Prove2me | Definitions.hex_ac.hex_bc.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkExtend
-- name    : WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkExtend
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T21:00:47.418159+00:00
-- url     : https://prove2.me/theorems/acbc11d7-f7dc-5a9b-9d63-bf8f762f0fe4
-- title:
--   The stalk of the Godement resolution is homotopic to the stalk of the sheaf
-- statement:
--   At a canonical point: `fibreExtendedResolution`, `fibreExtendedSingle`: the stalk of the extended Godement resolution and of the sheaf in degree $0$; `fibreExtendedAugmentation`, `fibreExtendedRetraction`: maps between them composing to the identity; `fibreExtendedHomotopy`: a natural homotopy from the identity to their other composite; `fibreExtendedMap`: functoriality.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 500000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Proposition 4.2.3 (iii) and 4.2.9: the stalks of the Godement resolution are canonically split resolutions, so a complex is pointwise homotopy equivalent to its Godement resolution, pp. 212-214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_73.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexStalkHomotopy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The stalk of the Godement resolution is homotopic to the stalk of the sheaf -/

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
abbrev fibreExtendedResolution (F : SmallEtaleAbelianSheaf X) : CochainComplex Ab.{1} ℤ :=
  (fibreNatResolution X x F).extend ComplexShape.embeddingUpNat

/-- The stalk of the sheaf placed in degree zero. -/
abbrev fibreExtendedSingle (F : SmallEtaleAbelianSheaf X) : CochainComplex Ab.{1} ℤ :=
  ((CochainComplex.single₀ Ab.{1}).obj ((sf (point X x)).obj F)).extend ComplexShape.embeddingUpNat

/-- The stalk of the augmentation. -/
def fibreExtendedAugmentation (F : SmallEtaleAbelianSheaf X) :
    fibreExtendedSingle X x F ⟶ fibreExtendedResolution X x F :=
  extendMap (fibreNatAugmentation X x F) ComplexShape.embeddingUpNat

/-- The retraction of the stalk of the augmentation. -/
def fibreExtendedRetraction (F : SmallEtaleAbelianSheaf X) :
    fibreExtendedResolution X x F ⟶ fibreExtendedSingle X x F :=
  extendMap (fibreNatRetraction X x F) ComplexShape.embeddingUpNat

theorem fibreExtendedAugmentation_retraction (F : SmallEtaleAbelianSheaf X) :
    fibreExtendedAugmentation X x F ≫ fibreExtendedRetraction X x F = 𝟙 _ := by
  rw [fibreExtendedAugmentation, fibreExtendedRetraction, ← extendMap_comp,
    fibreNatAugmentation_retraction, extendMap_id]

/-- The homotopy contracting the stalk of the resolution onto the stalk of the sheaf. -/
def fibreExtendedHomotopy (F : SmallEtaleAbelianSheaf X) :
    Homotopy (𝟙 (fibreExtendedResolution X x F))
      (fibreExtendedRetraction X x F ≫ fibreExtendedAugmentation X x F) where
  hom := ((fibreNatHomotopy X x F).extend ComplexShape.embeddingUpNat).hom
  zero := ((fibreNatHomotopy X x F).extend ComplexShape.embeddingUpNat).zero
  comm i := by
    simpa only [extendMap_id, extendMap_comp, fibreExtendedResolution,
      fibreExtendedRetraction, fibreExtendedAugmentation] using
      ((fibreNatHomotopy X x F).extend ComplexShape.embeddingUpNat).comm i

/-- The map of stalk resolutions induced by a map of sheaves. -/
def fibreExtendedMap {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H) :
    fibreExtendedResolution X x F ⟶ fibreExtendedResolution X x H :=
  extendMap (((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℕ)).map
    ((Normalized.complexFunctor X).map f)) ComplexShape.embeddingUpNat

theorem fibreExtendedHomotopy_naturality {F H : SmallEtaleAbelianSheaf X} (f : F ⟶ H)
    (i j : ℤ) :
    (fibreExtendedMap X x f).f i ≫ (fibreExtendedHomotopy X x H).hom i j =
      (fibreExtendedHomotopy X x F).hom i j ≫ (fibreExtendedMap X x f).f j := by
  cases i with
  | negSucc i =>
      exact ((fibreNatResolution X x F).isZero_extend_X ComplexShape.embeddingUpNat
        (Int.negSucc i) (by intro q; simp)).eq_of_src _ _
  | ofNat i =>
      cases j with
      | negSucc j =>
          exact ((fibreNatResolution X x H).isZero_extend_X ComplexShape.embeddingUpNat
            (Int.negSucc j) (by intro q; simp)).eq_of_tgt _ _
      | ofNat j =>
          let a : fibreNatResolution X x F ⟶ fibreNatResolution X x H :=
            ((sf (point X x)).mapHomologicalComplex (ComplexShape.up ℕ)).map
              ((Normalized.complexFunctor X).map f)
          change (extendMap a ComplexShape.embeddingUpNat).f (i : ℤ) ≫
              ((fibreNatHomotopy X x H).extend ComplexShape.embeddingUpNat).hom (i : ℤ) (j : ℤ) =
            ((fibreNatHomotopy X x F).extend ComplexShape.embeddingUpNat).hom (i : ℤ) (j : ℤ) ≫
              (extendMap a ComplexShape.embeddingUpNat).f (j : ℤ)
          rw [Homotopy.extend_hom_eq (fibreNatHomotopy X x H) ComplexShape.embeddingUpNat (i := i) (j := j) (i' := (i : ℤ)) (j' := (j : ℤ)) rfl rfl,
            Homotopy.extend_hom_eq (fibreNatHomotopy X x F) ComplexShape.embeddingUpNat (i := i) (j := j) (i' := (i : ℤ)) (j' := (j : ℤ)) rfl rfl,
            extendMap_f _ ComplexShape.embeddingUpNat (i := i) (i' := (i : ℤ)) rfl,
            extendMap_f _ ComplexShape.embeddingUpNat (i := j) (i' := (j : ℤ)) rfl]
          simp only [Category.assoc, Iso.inv_hom_id_assoc]
          simpa only [Category.assoc] using congrArg
            (fun k => ((fibreNatResolution X x F).extendXIso ComplexShape.embeddingUpNat
                (i := i) rfl).hom ≫ k ≫
              ((fibreNatResolution X x H).extendXIso ComplexShape.embeddingUpNat (i := j) rfl).inv)
            (fibreNatHomotopy_naturality X x F f i j)

end WeilConjectures.CurveTrace.CoefficientComplex


