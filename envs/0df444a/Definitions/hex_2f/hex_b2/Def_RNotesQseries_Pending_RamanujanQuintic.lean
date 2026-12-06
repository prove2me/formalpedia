-- Prove2me | Definitions.hex_2f.hex_b2.Def_RNotesQseries_Pending_RamanujanQuintic
-- name    : RNotesQseries_Pending_RamanujanQuintic
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:32:15.207859+00:00
-- url     : https://prove2.me/theorems/2fb254ad-cd29-5e37-8486-beda8e569518
-- title:
--   q-series library module Pending.RamanujanQuintic (rnote support copy)
-- statement:
--   Support module `Pending.RamanujanQuintic` of the Lean formalization of Chan, *An Invitation to $q$-Series*, copied verbatim except that the namespace `QseriesFormalization` is renamed to `RNotesQseries`. It supplies lemmas used by the formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I. It declares 8 names.
-- source:
--   H.-C. Chan, An Invitation to q-Series, World Scientific 2011; Lean module QseriesFormalization.Pending.RamanujanQuintic of the qseries formalization, branch upgrade/lean-4.33 at 25b7e545d93bae73a6567e8998b231f301f0546a.

import Definitions.hex_75.hex_b5.Def_RNotesQseries_Chapter19
import Definitions.hex_e9.hex_69.Def_RNotesQseries_Pending_Chapter16_MBI_Proof
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Ramanujan quintic cyclotomic infrastructure

This file builds a small, reusable formal-power-series layer for the
root-of-unity product route toward Hirschhorn's quintic product identity.

The results below are deliberately finite/product-local: they prove the
`X ↦ cX` power-series homomorphism API and the fifth-root finite factor
collapse.  They do not assert the infinite-product quotient or the final
`core * P5 = E^11` identity.
-/

namespace RNotesQseries
namespace Pending
namespace RamanujanQuintic

open Finset
open PowerSeries
open scoped PowerSeries
open RNotesQseries.PartIV.Ch19

/-! ## Scaling the variable -/















/-! ## Fifth-root finite factor collapse -/

/-- If `μ` is a primitive fifth root, then the five linear factors
`∏_{j=0}^4 (1 - μ^j y)` collapse to `1 - y^5`.

This is the local algebraic factor used by the finite q-Pochhammer collapse
below. -/
theorem prod_one_sub_primitive_fifth {A : Type*} [CommRing A] [IsDomain A]
    {μ y : A} (hμ : IsPrimitiveRoot μ 5) :
    ∏ j : Fin 5, (1 - μ ^ (j : ℕ) * y) = 1 - y ^ 5 := by
  have hsum : ∑ i ∈ Finset.range 5, μ ^ i = 0 :=
    hμ.geom_sum_eq_zero (by norm_num)
  have hpow : μ ^ 5 = 1 := hμ.pow_eq_one
  norm_num [Fin.prod_univ_five] at hsum ⊢
  have hsum' : 1 + μ + μ ^ 2 + μ ^ 3 + μ ^ 4 = 0 := by
    norm_num [Finset.sum_range_succ] at hsum ⊢
    simpa [add_assoc] using hsum
  have hμ4 : μ ^ 4 = -(1 + μ + μ ^ 2 + μ ^ 3) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_assoc, add_comm, add_left_comm] using hsum'
  have hμ6 : μ ^ 6 = μ := by
    calc
      μ ^ 6 = μ ^ 5 * μ := by ring
      _ = μ := by rw [hpow, one_mul]
  have hμ7 : μ ^ 7 = μ ^ 2 := by
    calc
      μ ^ 7 = μ ^ 5 * μ ^ 2 := by ring
      _ = μ ^ 2 := by rw [hpow, one_mul]
  have hμ8 : μ ^ 8 = μ ^ 3 := by
    calc
      μ ^ 8 = μ ^ 5 * μ ^ 3 := by ring
      _ = μ ^ 3 := by rw [hpow, one_mul]
  have hμ9 : μ ^ 9 = μ ^ 4 := by
    calc
      μ ^ 9 = μ ^ 5 * μ ^ 4 := by ring
      _ = μ ^ 4 := by rw [hpow, one_mul]
  rw [hμ4]
  ring_nf
  rw [hpow, hμ6, hμ7, hμ8, hμ9]
  rw [hμ4]
  ring_nf

/-- Power-series version of `prod_one_sub_primitive_fifth`, with the root of
unity embedded as a constant power series. -/
theorem prod_one_sub_primitive_fifth_powerSeries {R : Type*}
    [CommRing R] [IsDomain R] {μ : R} (Y : R⟦X⟧)
    (hμ : IsPrimitiveRoot μ 5) :
    ∏ j : Fin 5, (1 - PowerSeries.C (μ ^ (j : ℕ)) * Y) = 1 - Y ^ 5 := by
  have hCμ : IsPrimitiveRoot (PowerSeries.C μ : R⟦X⟧) 5 :=
    hμ.map_of_injective (PowerSeries.C_injective (R := R))
  simpa only [map_pow] using
    (prod_one_sub_primitive_fifth (A := R⟦X⟧) (μ := PowerSeries.C μ)
      (y := Y) hCμ)











/-! ## The concrete fifth cyclotomic field over `ℚ` -/

instance quinticNeZero : NeZero ((5 : ℕ) : ℚ) := ⟨by norm_num⟩

instance quinticIsCyclotomic : IsCyclotomicExtension {5} ℚ (CyclotomicField 5 ℚ) :=
  CyclotomicField.isCyclotomicExtension 5 ℚ









/-! ## Gaussian periods for primitive fifth roots -/

/-- The Gaussian period `ζ + ζ^4`. -/
noncomputable def quinticPeriodAlpha {R : Type*} [CommRing R] (ζ : R) : R :=
  ζ + ζ ^ 4

/-- The Gaussian period `ζ^2 + ζ^3`. -/
noncomputable def quinticPeriodBeta {R : Type*} [CommRing R] (ζ : R) : R :=
  ζ ^ 2 + ζ ^ 3

theorem quinticPeriod_sum {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 5) :
    quinticPeriodAlpha ζ + quinticPeriodBeta ζ = -1 := by
  have hsum : ∑ i ∈ Finset.range 5, ζ ^ i = 0 :=
    hζ.geom_sum_eq_zero (by norm_num)
  norm_num [Finset.sum_range_succ] at hsum
  have hsum' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    simpa [add_assoc] using hsum
  have hζ4 : ζ ^ 4 = -(1 + ζ + ζ ^ 2 + ζ ^ 3) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_assoc, add_comm, add_left_comm] using hsum'
  unfold quinticPeriodAlpha quinticPeriodBeta
  rw [hζ4]
  ring

theorem quinticPeriod_mul {R : Type*} [CommRing R] [IsDomain R]
    {ζ : R} (hζ : IsPrimitiveRoot ζ 5) :
    quinticPeriodAlpha ζ * quinticPeriodBeta ζ = -1 := by
  have hsum : ∑ i ∈ Finset.range 5, ζ ^ i = 0 :=
    hζ.geom_sum_eq_zero (by norm_num)
  have hpow : ζ ^ 5 = 1 := hζ.pow_eq_one
  norm_num [Finset.sum_range_succ] at hsum
  have hsum' : 1 + ζ + ζ ^ 2 + ζ ^ 3 + ζ ^ 4 = 0 := by
    simpa [add_assoc] using hsum
  have hζ4 : ζ ^ 4 = -(1 + ζ + ζ ^ 2 + ζ ^ 3) := by
    rw [eq_neg_iff_add_eq_zero]
    simpa [add_assoc, add_comm, add_left_comm] using hsum'
  have hζ6 : ζ ^ 6 = ζ := by
    calc
      ζ ^ 6 = ζ ^ 5 * ζ := by ring
      _ = ζ := by rw [hpow, one_mul]
  have hζ7 : ζ ^ 7 = ζ ^ 2 := by
    calc
      ζ ^ 7 = ζ ^ 5 * ζ ^ 2 := by ring
      _ = ζ ^ 2 := by rw [hpow, one_mul]
  unfold quinticPeriodAlpha quinticPeriodBeta
  calc
    (ζ + ζ ^ 4) * (ζ ^ 2 + ζ ^ 3)
        = ζ ^ 3 + ζ ^ 4 + ζ ^ 6 + ζ ^ 7 := by ring
    _ = ζ ^ 3 + ζ ^ 4 + ζ + ζ ^ 2 := by rw [hζ6, hζ7]
    _ = -1 := by
      rw [hζ4]
      ring





















/-! ## Local quadratic factors behind the §8.6 product route -/





























/-! ## Algebraic §8.5 factor-pair reduction -/













end RamanujanQuintic
end Pending
end RNotesQseries


