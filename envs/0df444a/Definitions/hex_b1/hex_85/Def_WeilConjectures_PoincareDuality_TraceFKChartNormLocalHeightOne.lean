-- Prove2me | Definitions.hex_b1.hex_85.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalHeightOne
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormLocalHeightOne
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:49.631739+00:00
-- url     : https://prove2.me/theorems/b185ce2d-326b-598a-9346-6f9d10b01a38
-- title:
--   Height-one primes of a localization
-- statement:
--   Height-one primes of a localization $T=M^{-1}A$ are the height-one primes of $A$ disjoint from $M$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Data.ENat.BigOperators
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Height-one primes of a localization -/

noncomputable section

open Ideal IsDedekindDomain
open scoped nonZeroDivisors

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A T : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing T] [IsDedekindDomain T] [Algebra A T]
  (M : Submonoid A) [IsLocalization M T]

/-- The height-one prime of the localization induced by a prime disjoint from `M`. -/
def chartHeightOneMap (hM : M ≤ A⁰) (p : HeightOneSpectrum A) (hp : Disjoint (M : Set A) ↑p.asIdeal) :
    HeightOneSpectrum T where
  asIdeal := p.asIdeal.map (algebraMap A T)
  isPrime := IsLocalization.isPrime_of_isPrime_disjoint M T _ p.isPrime hp
  ne_bot := fun h ↦ p.ne_bot
    ((Ideal.map_eq_bot_iff_of_injective (I := p.asIdeal) (f := algebraMap A T)
      (IsLocalization.injective T hM)).mp h)

/-- Height-one primes of the localization are those of `A` disjoint from `M`. -/
def chartHeightOneLocalizationEquiv (hM : M ≤ A⁰) :
    HeightOneSpectrum T ≃ {p : HeightOneSpectrum A // Disjoint (M : Set A) ↑p.asIdeal} where
  toFun q :=
    ⟨⟨q.asIdeal.under A, Ideal.IsPrime.under A q.asIdeal, fun h ↦ q.ne_bot (by
        rw [← IsLocalization.map_under M T q.asIdeal, h, Ideal.map_bot])⟩,
      (IsLocalization.disjoint_under_iff M T q.asIdeal).2 q.isPrime.ne_top⟩
  invFun p := chartHeightOneMap M hM p.1 p.2
  left_inv q := HeightOneSpectrum.ext (IsLocalization.map_under M T q.asIdeal)
  right_inv p := Subtype.ext (HeightOneSpectrum.ext
    (IsLocalization.under_map_of_isPrime_disjoint M T p.1.isPrime p.2))

end WeilConjectures.PoincareDuality.TraceFK


