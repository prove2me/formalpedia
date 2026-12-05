-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.TraceFK.chartFiniteExtensionOrder_localization
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:35.708415+00:00
-- url     : https://prove2.me/submissions/e4e6be05-8560-4afe-8c5f-22a7851f8927

import Mathlib.Data.ENat.BigOperators
import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Definitions.hex_b1.hex_85.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalHeightOne

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.TraceFK.chartFiniteExtensionOrder_localization`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Ideal IsDedekindDomain
open scoped nonZeroDivisors

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A T : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing T] [IsDedekindDomain T] [Algebra A T]
  (M : Submonoid A) [IsLocalization M T]

/-- Orders are unchanged by localization -/
theorem _root_.solution (hM : M ≤ A⁰) {K : Type*} [Field K]
    [Algebra A K] [IsFractionRing A K] [Algebra T K] [IsScalarTower A T K] [IsFractionRing T K]
    (p : HeightOneSpectrum A) (hp : Disjoint (M : Set A) ↑p.asIdeal) (x : Kˣ) :
    finiteExtensionOrder (chartHeightOneMap M hM p hp : HeightOneSpectrum T) x =
      finiteExtensionOrder p x := by
  let q : HeightOneSpectrum T := chartHeightOneMap M hM p hp
  have : Module.IsTorsionFree A T :=
    Module.isTorsionFree_iff_algebraMap_injective.mpr (IsLocalization.injective T hM)
  have : q.asIdeal.LiesOver p.asIdeal :=
    (Ideal.liesOver_iff _ _).mpr
      (IsLocalization.under_map_of_isPrime_disjoint M T p.isPrime hp).symm
  have hidx : p.asIdeal.ramificationIdx' q.asIdeal = 1 :=
    Ideal.ramificationIdx'_map_self_eq_one q.isPrime.ne_top q.ne_bot
  have h := p.valuation_liesOver K q (x : K)
  change -WithZero.log (q.valuation K (x : K)) = -WithZero.log (p.valuation K (x : K))
  rw [hidx, pow_one, Algebra.algebraMap_self, RingHom.id_apply] at h
  rw [h]

end WeilConjectures.PoincareDuality.TraceFK
end

end
