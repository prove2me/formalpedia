-- Prove2me | Definitions.hex_da.hex_c9.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrderHeavy2
-- name    : WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrderHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:25:08.238209+00:00
-- url     : https://prove2.me/theorems/dac9a028-2480-57c8-a0d4-76dddb5c42b6
-- title:
--   Order of the norm of a rational function
-- statement:
--   Let $A$ be a DVR with fraction field $K$, $B$ the integral closure of $A$ in a finite extension $L/K$. For $f\in L^\times$, $\operatorname{ord}_A(N_{L/K}f)=\sum_{\mathfrak P}f(\mathfrak P/\mathfrak m)\operatorname{ord}_{\mathfrak P}(f)$, summing over the maximal ideals of $B$ with residue degrees $f(\mathfrak P/\mathfrak m)$ (`finiteExtension_integralFieldNorm_order_eq_sum_residueFinrank_mul_order`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Stacks Project, Tag 02RT; Serre, Local Fields, I, §4; not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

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
import Theorems.hex_2b.hex_81.Thm_WeilConjectures_PoincareDuality_TraceFK_chartNorm_length_quotient
import Theorems.hex_5b.hex_cc.Thm_WeilConjectures_PoincareDuality_TraceFK_length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg
import Definitions.hex_ff.hex_fd.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrderHeavy1
import Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Order of the norm of a rational function -/

open private WeilConjectures.PoincareDuality.TraceFK.heightOneEquivPrimesOverDVR from Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

noncomputable section

open scoped WithZero

namespace WeilConjectures.PoincareDuality.TraceFK
open private heightOneEquivPrimesOverDVR from Definitions.hex_7c.hex_5d.Def_WeilConjectures_PoincareDuality_TraceFKChartNormRationalOrder

open Ideal IsDedekindDomain IsLocalRing Module

theorem order_integralNorm_eq_sum_multiplicity_mul_inertiaDeg
    {A B : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Free A B] [Module.Finite A B]
    (x : B) (hx : x ≠ 0) :
    Ring.ord A (Algebra.norm A x) =
      ∑ᶠ q : HeightOneSpectrum B,
        (multiplicity q.asIdeal (Ideal.span {x}) : ℕ∞) * q.asIdeal.inertiaDeg A := by
  exact (chartNorm_length_quotient (Module.Free.chooseBasis A B) hx).symm.trans
    (length_quotient_span_eq_sum_multiplicity_mul_inertiaDeg x hx)

theorem finiteExtension_integralNorm_order_eq_sum_residueFinrank_mul_order
    {A B K L : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Free A B] [Module.Finite A B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra B L] [IsFractionRing B L]
    (x : B) (hx : x ≠ 0) :
    let p : HeightOneSpectrum A :=
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
        IsDiscreteValuationRing.not_a_field A⟩
    finiteExtensionOrder p
        (Units.mk0 (algebraMap A K (Algebra.norm A x)) (by
          simpa using (FaithfulSMul.algebraMap_injective A K).ne
            (Algebra.norm_ne_zero_iff.mpr hx))) =
      ∑ᶠ q : HeightOneSpectrum B, (q.asIdeal.inertiaDeg A : ℤ) *
        finiteExtensionOrder q
          (Units.mk0 (algebraMap B L x)
            (by simpa using (FaithfulSMul.algebraMap_injective B L).ne hx)) := by
  let p : HeightOneSpectrum A :=
    ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
      IsDiscreteValuationRing.not_a_field A⟩
  let : Fintype (HeightOneSpectrum B) :=
    Fintype.ofEquiv ((maximalIdeal A).primesOver B)
      (heightOneEquivPrimesOverDVR A B).symm
  dsimp only
  rw [finsum_eq_sum_of_fintype]
  rw [finiteExtensionOrder_dvr_algebraMap_eq_ord
    (Algebra.norm A x) (Algebra.norm_ne_zero_iff.mpr hx)]
  have h := order_integralNorm_eq_sum_multiplicity_mul_inertiaDeg
    (A := A) (B := B) x hx
  rw [finsum_eq_sum_of_fintype] at h
  have hnat := congrArg ENat.toNat h
  rw [ENat.toNat_sum (by
    intro q _
    rw [← ENat.natCast_mul]
    exact ENat.natCast_ne_top _)] at hnat
  simp only [ENat.toNat_mul, ENat.toNat_natCast] at hnat
  rw [hnat]
  rw [Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [finiteExtensionOrder_algebraMap_eq_multiplicity q x hx]
  push_cast
  ring

theorem finiteExtension_integralFieldNorm_order_eq_sum_residueFinrank_mul_order
    {A B K L : Type*}
    [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.IsTorsionFree A B] [Module.Free A B] [Module.Finite A B]
    [Field K] [Algebra A K] [IsFractionRing A K]
    [Field L] [Algebra B L] [IsFractionRing B L]
    [Algebra K L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]
    [IsLocalization (Algebra.algebraMapSubmonoid B (nonZeroDivisors A)) L]
    (x : B) (hx : x ≠ 0) :
    let p : HeightOneSpectrum A :=
      ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
        IsDiscreteValuationRing.not_a_field A⟩
    finiteExtensionOrder p
        (Units.map (Algebra.norm K (S := L))
          (Units.mk0 (algebraMap B L x)
            (by simpa using (FaithfulSMul.algebraMap_injective B L).ne hx))) =
      ∑ᶠ q : HeightOneSpectrum B, (q.asIdeal.inertiaDeg A : ℤ) *
        finiteExtensionOrder q
          (Units.mk0 (algebraMap B L x)
            (by simpa using (FaithfulSMul.algebraMap_injective B L).ne hx)) := by
  let p : HeightOneSpectrum A :=
    ⟨maximalIdeal A, (IsLocalRing.maximalIdeal.isMaximal A).isPrime,
      IsDiscreteValuationRing.not_a_field A⟩
  dsimp only
  have hnorm := Algebra.norm_localization (R := A) (S := B) (Rₘ := K) (Sₘ := L)
    (nonZeroDivisors A) x
  have hu :
      Units.map (Algebra.norm K (S := L))
          (Units.mk0 (algebraMap B L x)
            (by simpa using (FaithfulSMul.algebraMap_injective B L).ne hx)) =
        Units.mk0 (algebraMap A K (Algebra.norm A x)) (by
          simpa using (FaithfulSMul.algebraMap_injective A K).ne
            (Algebra.norm_ne_zero_iff.mpr hx)) := by
    apply Units.ext
    exact hnorm
  rw [hu]
  exact finiteExtension_integralNorm_order_eq_sum_residueFinrank_mul_order x hx

end WeilConjectures.PoincareDuality.TraceFK


