-- Prove2me | Definitions.hex_8d.hex_d6.Def_WeilConjectures_CurveTrace_TraceCurveNativeGodementFunctor
-- name    : WeilConjectures_CurveTrace_TraceCurveNativeGodementFunctor
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:44:35.686878+00:00
-- url     : https://prove2.me/theorems/8dd6f3b9-ca44-5582-b9a0-be90a387f600
-- title:
--   The Godement resolution of $\mathbb Z/n$-module sheaves as a functor
-- statement:
--   `godementForget`: forgetting the module structure on complexes; `nativeGodementMap`, `nativeGodementFunctor`: the Godement resolution of a sheaf of $\mathbb Z/n$-modules, functorial and additive (instance); `nativeGodementPlusMap`, `nativeSingleMap`: the induced maps of bounded-below complexes; the augmentation is natural.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_76.hex_8a.Def_WeilConjectures_CurveTrace_TraceGodement

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement resolution of $\mathbb Z/n$-module sheaves as a functor -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.CoefficientComplex
open WeilConjectures.CurveTrace.CoefficientComplex.Coefficients

namespace WeilConjectures.CurveTrace.Trace.Curve
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Y : Scheme.{0}) (n : ℕ)

/-- Forgetting the `ZMod n`-module structure on complexes. -/
abbrev godementForget := (forgetFunctor Y n).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The map of Godement resolutions induced by a map of sheaves. -/
def nativeGodementMap {F H : Sheaves Y n} (a : F ⟶ H) :
    godementNative n F ⟶ godementNative n H :=
  (godementForget Y n).preimage
    ((liftComplexForgetIso Y n (godementCat n F)).hom ≫
      (normalizedSheafFunctor Y).map ((forgetFunctor Y n).map a) ≫
        (liftComplexForgetIso Y n (godementCat n H)).inv)

theorem nativeGodementMap_forget {F H : Sheaves Y n} (a : F ⟶ H) :
    (godementForget Y n).map (nativeGodementMap Y n a) =
      (liftComplexForgetIso Y n (godementCat n F)).hom ≫
        (normalizedSheafFunctor Y).map ((forgetFunctor Y n).map a) ≫
          (liftComplexForgetIso Y n (godementCat n H)).inv :=
  (godementForget Y n).map_preimage _

/-- The Godement resolution of `ZMod n`-module sheaves as a functor. -/
def nativeGodementFunctor : Sheaves Y n ⥤ CochainComplex (Sheaves Y n) ℤ where
  obj F := godementNative n F
  map a := nativeGodementMap Y n a
  map_id F := by
    apply (godementForget Y n).map_injective
    simp only [nativeGodementMap_forget, CategoryTheory.Functor.map_id]
    erw [Category.id_comp, Iso.hom_inv_id]
    rfl
  map_comp a b := by
    apply (godementForget Y n).map_injective
    simp only [CategoryTheory.Functor.map_comp, nativeGodementMap_forget,
      Category.assoc, Iso.inv_hom_id_assoc]

/-- The Godement resolution functor is additive. Registered as an instance. -/
instance nativeGodementFunctor_additive : (nativeGodementFunctor Y n).Additive where
  map_add {F H} a b := by
    apply (godementForget Y n).map_injective
    change (godementForget Y n).map (nativeGodementMap Y n (a + b)) =
      (godementForget Y n).map (nativeGodementMap Y n a + nativeGodementMap Y n b)
    simp only [nativeGodementMap_forget, CategoryTheory.Functor.map_add,
      Preadditive.comp_add, Preadditive.add_comp]

/-- The map of bounded-below Godement resolutions. -/
def nativeGodementPlusMap {F H : Sheaves Y n} (a : F ⟶ H) :
    godementPlus n F ⟶ godementPlus n H :=
  ObjectProperty.homMk (nativeGodementMap Y n a)

/-- The map of single complexes induced by a map of sheaves. -/
def nativeSingleMap {F H : Sheaves Y n} (a : F ⟶ H) :
    DerivedResolution.singlePlus F ⟶ DerivedResolution.singlePlus H :=
  ObjectProperty.homMk ((CochainComplex.singleFunctor (Sheaves Y n) 0).map a)

theorem nativeGodementUnit_naturality {F H : Sheaves Y n} (a : F ⟶ H) :
    godementUnit n F ≫ nativeGodementPlusMap Y n a =
      nativeSingleMap Y n a ≫ godementUnit n H := by
  apply ObjectProperty.hom_ext
  apply (godementForget Y n).map_injective
  change (godementForget Y n).map ((godementUnit n F).hom ≫ nativeGodementMap Y n a) =
    (godementForget Y n).map ((CochainComplex.singleFunctor (Sheaves Y n) 0).map a ≫
      (godementUnit n H).hom)
  simp only [CategoryTheory.Functor.map_comp, godementUnit_forget,
    nativeGodementMap_forget, godementUnitAb, Category.assoc, Iso.inv_hom_id_assoc]
  have ha := (normalizedSheafAugmentation Y).naturality ((forgetFunctor Y n).map a)
  have hs := (HomologicalComplex.singleMapHomologicalComplex
    (forgetFunctor Y n) (ComplexShape.up ℤ) 0).hom.naturality a
  erw [← reassoc_of% ha, ← reassoc_of% hs]
  rfl

end WeilConjectures.CurveTrace.Trace.Curve


