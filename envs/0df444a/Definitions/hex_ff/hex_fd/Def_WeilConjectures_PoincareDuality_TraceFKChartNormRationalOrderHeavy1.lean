-- Prove2me | Definitions.hex_ff.hex_fd.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrderHeavy1
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrderHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:25.458158+00:00
-- url     : https://prove2.me/theorems/fffd0561-f4d6-5fb8-8d88-6b6fb5d837bf
-- title:
--   Lengths and orders over a discrete valuation ring
-- statement:
--   For a DVR $A$ and $a\neq0$, the length of $A/(a)$ is the multiplicity of the maximal ideal in $(a)$ (`length_quotient_span_eq_multiplicity_maximalIdeal`), and the order of $a$ in the fraction field is its valuation (`finiteExtensionOrder_dvr_algebraMap_eq_ord`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Stacks Project, Tag 02RT; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.LinearAlgebra.FreeModule.Norm
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Data.ENat.BigOperators
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.LocalRing.Length
import Mathlib.RingTheory.Localization.NormTrace
import Mathlib.RingTheory.OrderOfVanishing.Basic
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Theorems.hex_5b.hex_cc.Thm_WeilConjectures_PoincareDuality_TraceFK_length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lengths and orders over a discrete valuation ring -/

noncomputable section

open scoped WithZero

namespace WeilConjectures.PoincareDuality.TraceFK

open Ideal IsDedekindDomain IsLocalRing Module

theorem length_quotient_span_eq_multiplicity_maximalIdeal
    {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    (a : A) (ha : a ≠ 0) :
    Module.length A (A ⧸ Ideal.span {a}) =
      (multiplicity (maximalIdeal A) (Ideal.span {a}) : ℕ∞) := by
  let p : HeightOneSpectrum A :=
    ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
      IsDiscreteValuationRing.not_a_field A⟩
  let : Unique (HeightOneSpectrum A) :=
    { default := p
      uniq := fun q ↦ HeightOneSpectrum.ext
        ((IsLocalRing.eq_maximalIdeal q.isMaximal).trans rfl.symm) }
  have h := length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg
    (A := A) (B := A) a ha
  rw [finsum_eq_sum_of_fintype, Fintype.sum_unique] at h
  have hinertia : p.asIdeal.inertiaDeg A = 1 := by
    let : p.asIdeal.LiesOver p.asIdeal := by
      rw [Ideal.liesOver_iff]
      rfl
    rw [← Ideal.inertiaDeg'_eq_inertiaDeg p.asIdeal p.asIdeal,
      Ideal.inertiaDeg'_algebraMap]
    exact Module.finrank_self _
  change Module.length A (A ⧸ Ideal.span {a}) =
    (multiplicity p.asIdeal (Ideal.span {a}) : ℕ∞) *
      p.asIdeal.inertiaDeg A at h
  rw [hinertia, ENat.natCast_one, mul_one] at h
  simpa [p] using h

theorem finiteExtensionOrder_dvr_algebraMap_eq_ord
    {A K : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Field K] [Algebra A K] [IsFractionRing A K]
    (a : A) (ha : a ≠ 0) :
    let p : HeightOneSpectrum A :=
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
        IsDiscreteValuationRing.not_a_field A⟩
    finiteExtensionOrder p
        (Units.mk0 (algebraMap A K a)
          (by simpa using (FaithfulSMul.algebraMap_injective A K).ne ha)) =
      ((Ring.ord A a).toNat : ℤ) := by
  let p : HeightOneSpectrum A :=
    ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
      IsDiscreteValuationRing.not_a_field A⟩
  dsimp only
  rw [finiteExtensionOrder_algebraMap_eq_multiplicity p a ha]
  have hlen := length_quotient_span_eq_multiplicity_maximalIdeal a ha
  change (multiplicity (maximalIdeal A) (Ideal.span {a}) : ℤ) =
    ((Module.length A (A ⧸ Ideal.span {a})).toNat : ℤ)
  rw [hlen, ENat.toNat_natCast]

end WeilConjectures.PoincareDuality.TraceFK


