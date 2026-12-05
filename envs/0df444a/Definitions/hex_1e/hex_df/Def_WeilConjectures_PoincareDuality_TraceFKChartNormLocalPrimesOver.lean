-- Prove2me | Definitions.hex_1e.hex_df.Def_WeilConjectures_PoincareDuality_TraceFKChartNormLocalPrimesOver
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormLocalPrimesOver
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:47.83861+00:00
-- url     : https://prove2.me/theorems/1edf9986-0bad-5694-818c-b0feb6c32c06
-- title:
--   Primes above p after localizing at p
-- statement:
--   Height-one primes of $B_p$ are the height-one primes of $B$ above $p$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Data.ENat.BigOperators
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.AtPrime.Extension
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

/-! # Primes above p after localizing at p -/

noncomputable section

open Ideal IsDedekindDomain IsLocalRing
open scoped nonZeroDivisors

namespace WeilConjectures.PoincareDuality.TraceFK

variable {A B T : Type*} [CommRing A] [IsDedekindDomain A]
  [CommRing B] [IsDedekindDomain B] [Algebra A B] [Module.Finite A B]
  (p : HeightOneSpectrum A)

omit [IsDedekindDomain A] in

theorem chartPrimeCompl_disjoint_iff (q : HeightOneSpectrum B) :
    Disjoint (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl : Set B) ↑q.asIdeal ↔
      q.asIdeal.LiesOver p.asIdeal := by
  change Disjoint ((algebraMap A B) '' (p.asIdeal.primeCompl : Set A)) (q.asIdeal : Set B) ↔ _
  rw [Set.disjoint_image_left, Ideal.liesOver_iff]
  change Disjoint (p.asIdeal.primeCompl : Set A) ((q.asIdeal.under A : Ideal A) : Set A) ↔ _
  constructor
  · intro hd
    have hle : q.asIdeal.under A ≤ p.asIdeal := by
      intro a ha
      by_contra hn
      exact (Set.disjoint_left.mp hd) hn ha
    exact ((q.isMaximal.under A).eq_of_le p.isPrime.ne_top hle).symm
  · intro h
    rw [← h]
    exact disjoint_compl_left

variable [CommRing T] [IsDedekindDomain T] [Algebra B T]
  [IsLocalization (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl) T]

/-- Height-one primes of `B_p` are the primes of `B` above `p`. -/
def chartHeightOnePrimesOverEquiv
    (hM : Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl ≤ B⁰) :
    HeightOneSpectrum T ≃ {q : HeightOneSpectrum B // q.asIdeal.LiesOver p.asIdeal} :=
  (chartHeightOneLocalizationEquiv (Algebra.algebraMapSubmonoid B p.asIdeal.primeCompl) hM).trans
    (Equiv.subtypeEquivRight (chartPrimeCompl_disjoint_iff p))

variable {Aₚ : Type*} [CommRing Aₚ] [Algebra A Aₚ]
  [IsLocalization.AtPrime Aₚ p.asIdeal] [IsLocalRing Aₚ]
  [Algebra Aₚ T] [Algebra A T] [IsScalarTower A B T] [IsScalarTower A Aₚ T]

end WeilConjectures.PoincareDuality.TraceFK


