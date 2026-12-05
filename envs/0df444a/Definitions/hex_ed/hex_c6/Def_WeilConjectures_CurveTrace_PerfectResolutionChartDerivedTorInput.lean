-- Prove2me | Definitions.hex_ed.hex_c6.Def_WeilConjectures_CurveTrace_PerfectResolutionChartDerivedTorInput
-- name    : WeilConjectures_CurveTrace_PerfectResolutionChartDerivedTorInput
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:19:08.82015+00:00
-- url     : https://prove2.me/theorems/edc69c85-b3b6-5408-ad93-a6488b042dac
-- title:
--   Stalkwise Tor-amplitude in the derived category
-- statement:
--   `DerivedStalkHasTorAmplitude K bound a b`: at every geometric point, the derived stalk of $K$ has Tor-amplitude in $[a,b]$; equivalently its representative has stalks of Tor-amplitude in $[a,b]$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.1.9: complexes of finite Tor-dimension, characterized by vanishing of $\mathcal Tor_k(K,L)$ or by flat representatives, p. 211 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_bf.hex_d2.Def_WeilConjectures_CurveTrace_PerfectResolutionChartDerivedBounds

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalkwise Tor-amplitude in the derived category -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.ResolutionChart
open CoefficientComplex.Coefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} {n : ℕ}
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat
local instance derivedTorInputStalkAdditive
    (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology X)) :
    (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Every derived stalk has Tor-amplitude in `[a, b]`. -/
def DerivedStalkHasTorAmplitude (K : DerivedCategory (Sheaves X n))
    (bound : ℤ) [K.IsLE bound] (a b : ℤ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
    ProjectiveCoeff.Tor.ModuleHasTorAmplitude
      ((derivedPointFunctor n (Scheme.pointSmallEtale s)).obj K) bound a b

theorem derivedTor_representative_iff (K : DerivedCategory (Sheaves X n))
    (bound a b : ℤ) [K.IsLE bound] :
    DerivedStalkHasTorAmplitude K bound a b ↔
      ProjectiveCoeff.Tor.StalkHasTorAmplitude n (derivedRepresentative K) bound a b := by
  constructor
  · intro h Ω _ _ s
    exact (ProjectiveCoeff.Tor.moduleHasTorAmplitude_iso
      (derivedPointRepresentativeIso n (Scheme.pointSmallEtale s) K) bound bound a b).1 (h Ω s)
  · intro h Ω _ _ s
    exact (ProjectiveCoeff.Tor.moduleHasTorAmplitude_iso
      (derivedPointRepresentativeIso n (Scheme.pointSmallEtale s) K) bound bound a b).2 (h Ω s)

end WeilConjectures.CurveTrace.ResolutionChart


