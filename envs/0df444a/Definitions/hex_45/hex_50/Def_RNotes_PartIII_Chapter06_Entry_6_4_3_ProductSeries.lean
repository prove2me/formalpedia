-- Prove2me | Definitions.hex_45.hex_50.Def_RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
-- name    : RNotes_PartIII_Chapter06_Entry_6_4_3_ProductSeries
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:42:44.498283+00:00
-- url     : https://prove2.me/theorems/45502c22-14a1-5186-aaa8-e1f929b43aab
-- title:
--   Lost Notebook formalization support module PartIII.Chapter06.Entry_6_4_3_ProductSeries
-- statement:
--   Support module `RNotes.PartIII.Chapter06.Entry_6_4_3_ProductSeries` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 2 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter06.Entry_6_4_3_ProductSeries of the rnote repository at 10f18208.

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
UNCOMPILED SOURCE CANDIDATE, NOT RUN.
Pinned API: Mathlib 8f9d9cff6bd728b17a24e163c9402775d9e6a365,
Analysis/Normed/Ring/InfiniteSum.lean:150.
This is an explicit Cauchy-product HasSum lemma, not a topological evaluation
homomorphism for arbitrary formal series. Its actual convergence hypotheses must
be supplied (C2 supplies the inverse Euler factor; C3 supplies the numerator).
-/

namespace RNotes.PartIII.Chapter06.Entry_6_4_3_Period

open scoped BigOperators

set_option maxHeartbeats 0

/-- Explicitly convergent complex formal series multiply by their Cauchy product. -/
theorem hasSum_coeff_mul643 (p r : PowerSeries ℂ) (q A B : ℂ)
    (hp : HasSum (fun n : ℕ => PowerSeries.coeff n p * q ^ n) A)
    (hr : HasSum (fun n : ℕ => PowerSeries.coeff n r * q ^ n) B) :
    HasSum (fun n : ℕ => PowerSeries.coeff n (p * r) * q ^ n) (A * B) := by
  have hsum := hasSum_sum_range_mul_of_summable_norm
    (summable_norm_iff.mpr hp.summable) (summable_norm_iff.mpr hr.summable)
  rw [hp.tsum_eq, hr.tsum_eq] at hsum
  convert hsum using 1 <;> (try rfl)
  funext n
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hin : i ≤ n := by have := Finset.mem_range.mp hi; omega
  have hpow : q ^ i * q ^ (n - i) = q ^ n := by
    rw [← pow_add, Nat.add_sub_of_le hin]
  calc
    (PowerSeries.coeff i p * PowerSeries.coeff (n - i) r) * q ^ n =
        (PowerSeries.coeff i p * PowerSeries.coeff (n - i) r) *
          (q ^ i * q ^ (n - i)) := by rw [hpow]
    _ = (PowerSeries.coeff i p * q ^ i) *
          (PowerSeries.coeff (n - i) r * q ^ (n - i)) := by ring

/-- Rational coefficient version, transported by the ordinary coefficient map. -/
theorem hasSum_rat_coeff_mul643 (p r : PowerSeries ℚ) (q A B : ℂ)
    (hp : HasSum (fun n : ℕ => ↑(PowerSeries.coeff n p) * q ^ n) A)
    (hr : HasSum (fun n : ℕ => ↑(PowerSeries.coeff n r) * q ^ n) B) :
    HasSum (fun n : ℕ => ↑(PowerSeries.coeff n (p * r)) * q ^ n) (A * B) := by
  have hp' : HasSum (fun n : ℕ => PowerSeries.coeff n
      (PowerSeries.map (algebraMap ℚ ℂ) p) * q ^ n) A := by
    first | exact hp | (have hsimpa_aux := hp; simp only [PowerSeries.coeff_map] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hp; simp only [PowerSeries.coeff_map] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [PowerSeries.coeff_map] using hp
  have hr' : HasSum (fun n : ℕ => PowerSeries.coeff n
      (PowerSeries.map (algebraMap ℚ ℂ) r) * q ^ n) B := by
    first | exact hr | (have hsimpa_aux := hr; simp only [PowerSeries.coeff_map] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hr; simp only [PowerSeries.coeff_map] at hsimpa_aux ⊢; exact hsimpa_aux) | simpa only [PowerSeries.coeff_map] using hr
  have h := hasSum_coeff_mul643 (PowerSeries.map (algebraMap ℚ ℂ) p)
      (PowerSeries.map (algebraMap ℚ ℂ) r) q A B hp' hr'
  convert h using 1 <;> (try rfl)
  funext n
  simp only [PowerSeries.coeff_mul, PowerSeries.coeff_map]
  <;>
  (try rw [Finset.sum_congr rfl fun x _ => mul_smul]) <;>
  (try simp [smul_eq_mul, mul_assoc]) <;>
  (try ring_nf)

end RNotes.PartIII.Chapter06.Entry_6_4_3_Period


