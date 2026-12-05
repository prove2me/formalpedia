-- Prove2me | Definitions.hex_9a.hex_55.Def_WeilConjectures_CurveTrace_TraceCurveNativeDerivedComponents
-- name    : WeilConjectures_CurveTrace_TraceCurveNativeDerivedComponents
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:46:19.72631+00:00
-- url     : https://prove2.me/theorems/9a551cea-c58a-5b99-86b8-70b84b00fdf5
-- title:
--   Derived global sections of $\mathbb Z/n$-module sheaves through the Godement resolution
-- statement:
--   `nativeSingleFunctor`: a sheaf as a bounded-below complex in degree $0$; `nativeSheafRGamma`: its derived global sections; `nativeGodementSectionsFunctor`: global sections of its Godement resolution, additive (instance); `nativeSheafRGammaIso`, `nativeSheafRGammaNatIso`: they agree naturally, so $R\Gamma$ is additive (instance).
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_ce.hex_22.Def_WeilConjectures_CurveTrace_TraceCurveComponentSplit
import Definitions.hex_8d.hex_d6.Def_WeilConjectures_CurveTrace_TraceCurveNativeGodementFunctor

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived global sections of $\mathbb Z/n$-module sheaves through the Godement resolution -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale HomologicalComplex
open WeilConjectures.Etale
open WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.CoefficientComplex
open WeilConjectures.CurveTrace.CoefficientComplex.Coefficients
open WeilConjectures.CurveTrace.ParallelComponents.Coproduct
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal
namespace WeilConjectures.CurveTrace.Trace.Curve
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (Y : Scheme.{0}) (n : ℕ)
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat
local instance derivedComponentsBiproducts : HasFiniteBiproducts (Sheaves Y n) := Abelian.hasFiniteBiproducts

/-- A sheaf placed in degree zero as a bounded-below complex. -/
def nativeSingleFunctor : Sheaves Y n ⥤ CochainComplex.Plus (Sheaves Y n) where
  obj F := DerivedResolution.singlePlus F
  map a := nativeSingleMap Y n a
  map_id F := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor (Sheaves Y n) 0).map_id F
  map_comp a b := by
    apply ObjectProperty.hom_ext
    exact (CochainComplex.singleFunctor (Sheaves Y n) 0).map_comp a b

/-- Derived global sections of a sheaf of `ZMod n`-modules. -/
def nativeSheafRGamma : Sheaves Y n ⥤ DerivedCategory (ModuleCat.{1} (ZMod n)) :=
  nativeSingleFunctor Y n ⋙ DerivedCategory.Plus.Q ⋙
    nativeDerivedGlobalSections Y n ⋙ DerivedCategory.Plus.ι

/-- Global sections of the Godement resolution in the derived category. -/
def nativeGodementSectionsFunctor : Sheaves Y n ⥤ DerivedCategory (ModuleCat.{1} (ZMod n)) :=
  nativeGodementFunctor Y n ⋙ (nativeSections Y n).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    DerivedCategory.Q

/-- That functor is additive. Registered as an instance. -/
instance nativeGodementSectionsFunctor_additive : (nativeGodementSectionsFunctor Y n).Additive := by
  dsimp only [nativeGodementSectionsFunctor]
  infer_instance

/-- Derived global sections computed by the Godement resolution. -/
def nativeSheafRGammaIso (F : Sheaves Y n) :
    (nativeSheafRGamma Y n).obj F ≅ (nativeGodementSectionsFunctor Y n).obj F :=
  DerivedCategory.Plus.ι.mapIso (godementViaIso n F) ≪≫
    (DerivedCategory.quotientCompQhIso (ModuleCat.{1} (ZMod n))).app
      (((nativeSections Y n).mapHomologicalComplex (ComplexShape.up ℤ)).obj (godementNative n F))

theorem nativeSheafRGammaIso_naturality {F H : Sheaves Y n} (a : F ⟶ H) :
    (nativeSheafRGamma Y n).map a ≫ (nativeSheafRGammaIso Y n H).hom =
      (nativeSheafRGammaIso Y n F).hom ≫ (nativeGodementSectionsFunctor Y n).map a := by
  exact DerivedResolution.viaResolutionPlusIso_coefficient_strict
    (godementPlus n F) (godementPlus n H) (godementUnit n F) (godementUnit n H)
    (nativeSingleMap Y n a) (nativeGodementPlusMap Y n a)
    (nativeGodementUnit_naturality Y n a) (nativeSections Y n)

/-- The same identification as a natural isomorphism. -/
def nativeSheafRGammaNatIso : nativeSheafRGamma Y n ≅ nativeGodementSectionsFunctor Y n :=
  NatIso.ofComponents (nativeSheafRGammaIso Y n) (fun a => nativeSheafRGammaIso_naturality Y n a)

/-- Derived global sections are additive. Registered as an instance. -/
instance nativeSheafRGamma_additive : (nativeSheafRGamma Y n).Additive :=
  Functor.additive_of_iso (nativeSheafRGammaNatIso Y n).symm

variable [IsNoetherian Y]

end WeilConjectures.CurveTrace.Trace.Curve


