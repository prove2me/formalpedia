-- Prove2me | Definitions.hex_8e.hex_eb.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorIntrinsic
-- name    : WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorIntrinsic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:57:20.578916+00:00
-- url     : https://prove2.me/theorems/8eeb86ea-d8bb-5e1b-81b5-e514e0db5949
-- title:
--   Tor-amplitude of a complex of $\mathbb Z/n$-module sheaves at its stalks
-- statement:
--   For a complex $K$ of sheaves of $\mathbb Z/n$-modules bounded above by `bound`: its stalks are bounded above too (instance); `StalkHasTorAmplitude n K bound a b`: at every geometric point the stalk complex has Tor-amplitude in $[a,b]$.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.1.9: complexes of finite Tor-dimension, characterized by vanishing of $\mathcal Tor_k(K,L)$ or by flat representatives, p. 211 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_60.hex_72.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorLocalized
import Definitions.hex_4e.hex_b9.Def_WeilConjectures_CurveTrace_PerfectProjectiveCoeffTorStalks

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Tor-amplitude of a complex of $\mathbb Z/n$-module sheaves at its stalks -/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits HomologicalComplex AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.ProjectiveCoeff.Tor
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {X : Scheme.{0}} (n : ℕ)
  (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology X))

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat
local instance perfectParallelProjectiveCoeffTorIntrinsicAdditive : (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Stalks of a bounded-above complex are bounded above. Registered as an instance. -/
instance stalk_complex_isLE
    (K : CochainComplex (CoefficientComplex.Coefficients.Sheaves X n) ℤ)
    (bound : ℤ) [K.IsLE bound] :
    CochainComplex.IsLE
      (((Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).obj K) bound := by
  rw [CochainComplex.isLE_iff]
  intro q hq
  rw [exactAt_iff_isZero_homology]
  exact (Φ.sheafFiber.map_isZero
    ((exactAt_iff_isZero_homology K q).1 (K.exactAt_of_isLE bound q hq))).of_iso
      (stalkHomologyIso n Φ K q)

/-- At every geometric point the stalk complex has Tor-amplitude in `[a, b]`. -/
def StalkHasTorAmplitude
    (K : CochainComplex (CoefficientComplex.Coefficients.Sheaves X n) ℤ)
    (bound : ℤ) [K.IsLE bound] (a b : ℤ) : Prop :=
  ∀ (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ X),
    ModuleHasTorAmplitude
      (DerivedCategory.Q.obj
        ((((Scheme.pointSmallEtale s).sheafFiber
          (A := ModuleCat.{1} (ZMod n))).mapHomologicalComplex (.up ℤ)).obj K))
      bound a b

end WeilConjectures.CurveTrace.ProjectiveCoeff.Tor


