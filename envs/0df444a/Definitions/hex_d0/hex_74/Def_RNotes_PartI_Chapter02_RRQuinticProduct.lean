-- Prove2me | Definitions.hex_d0.hex_74.Def_RNotes_PartI_Chapter02_RRQuinticProduct
-- name    : RNotes_PartI_Chapter02_RRQuinticProduct
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T02:57:29.594965+00:00
-- url     : https://prove2.me/theorems/d074bc14-d59a-57eb-ad55-efea959c5271
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.RRQuinticProduct
-- statement:
--   Support module `RNotes.PartI.Chapter02.RRQuinticProduct` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.RRQuinticProduct of the rnote repository at 10f18208.

import Definitions.hex_cf.hex_03.Def_RNotes_PartI_Chapter01_Entry_1_2_2
import Definitions.hex_ce.hex_02.Def_RNotes_PartI_Chapter01_Entry_1_3_1_Products
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The product-only fifth-power Rogers--Ramanujan identity (Q16916)

Andrews--Berndt, Part I, Chapter 2, equations (2.2.14)--(2.2.15).

Specialize Entry 1.2.2, identity_123, to lambda=1 and the explicit
fifth-root parameter r. The Chapter 1 product normalizations identify
P and Q with reciprocal nonzero quantities. No continued-fraction
convergence or modular equation is used in this module.

Key results:
1. A_one_ne_zero: common denominator at lambda=1 is nonzero
2. C_one_eq: theta numerator specializes to eulerFunction^6
3. P_one_eq, Q_one_eq: specialized P and Q have reciprocal normalizations
4. rr_quintic_product: the fifth-power RR product identity
5. rr_quintic_product_mul_pow: equivalent form with (r*U(r^5))^5
-/

namespace RNotes.PartI.Chapter02.RRQuinticProduct

open RNotes
open RNotes.PartI.Chapter01.Entry_1_2_2
open RNotes.PartI.Chapter01.Entry_1_3_1_Products

/-- The literal Euler product does not vanish on the open unit disk. -/
private theorem euler_ne_zero (z : ℂ) (hz : ‖z‖ < 1) :
    eulerFunction z ≠ 0 := by
  unfold eulerFunction
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one z z hz hz

/-- The common Entry 1.2.2 denominator at lambda=1 is nonzero. -/
theorem A_one_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    A 1 q ≠ 0 := by
  rw [A_eq q hq]
  exact euler_ne_zero (q^5)
    (norm_power_lt_one q hq 5 (by decide))

/-- Both factors of the theta numerator C specialize to the Euler
product, so its value is the sixth power, not the fifth power. -/
theorem C_one_eq (q : ℂ) (hq : ‖q‖ < 1) :
    C 1 q = eulerFunction q ^ 6 := by
  simp only [C, one_pow, one_mul, theta_euler q hq]
  ring

/-- The specialized P has the reciprocal product normalization. -/
theorem P_one_eq (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
    P 1 r = 1 / (r * U (r^5)) := by
  have hq := norm_power_lt_one r hr 5 (by decide)
  have hU : U (r^5) ≠ 0 := U_ne_zero (r^5) hq
  have hE : eulerFunction (r^25) ≠ 0 :=
    euler_ne_zero (r^25)
      (norm_power_lt_one r hr 25 (by decide))
  unfold P
  rw [NP_eq (r^5) hq, A_eq (r^5) hq]
  field_simp [hr0, hU, hE] <;> ring

/-- The specialized Q has the direct product normalization. -/
theorem Q_one_eq (r : ℂ) (hr : ‖r‖ < 1) (hr0 : r ≠ 0) :
    Q 1 r = r * U (r^5) := by
  have hq := norm_power_lt_one r hr 5 (by decide)
  have hE : eulerFunction (r^25) ≠ 0 :=
    euler_ne_zero (r^25)
      (norm_power_lt_one r hr 25 (by decide))
  unfold Q
  rw [NQ_eq (r^5) hq, A_eq (r^5) hq]
  field_simp [hE] <;> ring

/-- Exact source domain at lambda=1. -/
private theorem sourceDomain_one (r : ℂ) (hr : ‖r‖ < 1) :
    sourceDomain 1 r := by
  simpa only [sourceDomain, one_mul] using
    norm_power_lt_one r hr 3 (by decide)

/-- Exact source regular locus at lambda=1. -/
private theorem regularLocus_one (r : ℂ) (hr : ‖r‖ < 1)
    (hr0 : r ≠ 0) : regularLocus 1 r := by
  exact ⟨hr0, A_one_ne_zero (r^5)
    (norm_power_lt_one r hr 5 (by decide))⟩

/-- Fifth-power RR product identity, with the literal expression
r^5 * U(r^5)^5 and exact source normalizations. -/
theorem rr_quintic_product (r : ℂ) (hr : ‖r‖ < 1)
    (hr0 : r ≠ 0) :
    1 / (r^5 * U (r^5)^5) - r^5 * U (r^5)^5 =
      11 + eulerFunction (r^5)^6 /
        (r^5 * eulerFunction (r^25)^6) := by
  have hq := norm_power_lt_one r hr 5 (by decide)
  have hU : U (r^5) ≠ 0 := U_ne_zero (r^5) hq
  have hw : r * U (r^5) ≠ 0 :=
    mul_ne_zero hr0 hU
  have h :=
    identity_123 1 r (sourceDomain_one r hr)
      (regularLocus_one r hr hr0)
  rw [P_one_eq r hr hr0, Q_one_eq r hr hr0,
    C_one_eq (r^5) hq, A_eq (r^5) hq] at h
  have hPQ : (1 / (r * U (r^5))) * (r * U (r^5)) = 1 := by
    exact div_mul_cancel₀ 1 hw
  have hPQ2 :
      (1 / (r * U (r^5)))^2 * (r * U (r^5))^2 = 1 := by
    rw [← mul_pow, hPQ, one_pow]
  rw [hPQ, hPQ2] at h
  have h11 : (1 : ℂ) + 5 * 1 + 5 * 1 = 11 := by norm_num
  rw [h11] at h
  have h25 : (r^5)^5 = r^25 := by
    rw [← pow_mul]
  -- Expand only the two powers of w and the base r^(5*5).
  simpa only [div_pow, one_pow, mul_pow, h25] using h

/-- Equivalent form, convenient when a caller has already introduced
w = r * U(r^5). -/
theorem rr_quintic_product_mul_pow (r : ℂ) (hr : ‖r‖ < 1)
    (hr0 : r ≠ 0) :
    1 / (r * U (r^5))^5 - (r * U (r^5))^5 =
      11 + eulerFunction (r^5)^6 /
        (r^5 * eulerFunction (r^25)^6) := by
  simpa only [mul_pow] using rr_quintic_product r hr hr0

end RNotes.PartI.Chapter02.RRQuinticProduct


