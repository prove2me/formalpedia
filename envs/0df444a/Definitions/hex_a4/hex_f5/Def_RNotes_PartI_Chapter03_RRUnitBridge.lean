-- Prove2me | Definitions.hex_a4.hex_f5.Def_RNotes_PartI_Chapter03_RRUnitBridge
-- name    : RNotes_PartI_Chapter03_RRUnitBridge
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:17:18.763293+00:00
-- url     : https://prove2.me/theorems/a4f58369-2b09-57cc-91eb-2b2568b31144
-- title:
--   Lost Notebook formalization support module PartI.Chapter03.RRUnitBridge
-- statement:
--   Support module `RNotes.PartI.Chapter03.RRUnitBridge` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 13 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter03.RRUnitBridge of the rnote repository at 70aab5fc.

import Definitions.hex_cb.hex_ff.Def_RNotes_PartI_Chapter02_QPochRLemmas
import Definitions.hex_1b.hex_98.Def_RNotes_PartI_Chapter03_Entry_3_2_2
import Definitions.hex_bd.hex_f6.Def_RNotes_Upstream_RRThetaForms
import Definitions.hex_8f.hex_1a.Def_RNotes_PartI_Chapter03_RRThetaBridge
import Definitions.hex_22.hex_82.Def_RNotes_PartI_Chapter03_RRConvergentBridge

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# RRUnit bridge: CF to product for R(q) and S(q)

This file provides the bridge between the Rogers--Ramanujan continued fraction
and the product expression, used in Entries 3.2.11--3.2.13 (Q16950).

The key definition is `rrUnit(x) = (x;x^5)_∞ (x^4;x^5)_∞ / ((x^2;x^5)_∞ (x^3;x^5)_∞)`.
The bridge `RRUnitBridge` states that 1/cfTail(x,n,0) → rrUnit(x) as n → ∞.

From this:
- R(q) = q^(1/5) * rrUnit(q)
- S(q) = q^(1/5) * rrUnit(-q)

Proof: Via Fapprox_tendsto_H_div_G and H_div_G_ofReal_eq_rrUnit (Q17630).
-/

namespace RNotes.PartI.Chapter03.RRUnitBridge

open RNotes.PartI.Chapter02
open Filter
open scoped Topology

/-- The RR unit product: (x;x^5)_∞ (x^4;x^5)_∞ / ((x^2;x^5)_∞ (x^3;x^5)_∞). -/
noncomputable def rrUnit (x : ℝ) : ℝ :=
  (qPochR x (x ^ 5) * qPochR (x ^ 4) (x ^ 5)) /
    (qPochR (x ^ 2) (x ^ 5) * qPochR (x ^ 3) (x ^ 5))

/-- The CF-to-product bridge: 1/cfTail(x,n,0) → rrUnit(x). -/
def RRUnitBridge : Prop :=
  ∀ x : ℝ, |x| < 1 →
    Tendsto (fun n : ℕ => (1 : ℝ) / cfTail x n 0)
      atTop (nhds (rrUnit x))

/-- Proof of RRUnitBridge via Fapprox_tendsto_H_div_G and H_div_G_ofReal_eq_rrUnit. -/
theorem RRUnitBridge_proved : RRUnitBridge := by
  intro x hx
  have hxc : ‖(x : ℂ)‖ < 1 := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hx
  have h := RNotes.PartI.Chapter03.RRConvergentBridge.Fapprox_tendsto_H_div_G
    (x : ℂ) hxc
  have he := RNotes.PartI.Chapter03.RRThetaBridge.H_div_G_ofReal_eq_rrUnit x hx
  rw [he] at h
  first | exact h
        | (have hsimpa_aux := h; simp only [RNotes.PartI.Chapter03.Fapprox, Complex.ofReal_one, RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR, rrUnit] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := h; simp only [RNotes.PartI.Chapter03.Fapprox, Complex.ofReal_one, RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR, rrUnit] at hsimpa_aux ⊢; exact hsimpa_aux)
        | simpa only [RNotes.PartI.Chapter03.Fapprox, Complex.ofReal_one, RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR, rrUnit] using h

/-- Positivity of rrUnit for |x| < 1. -/
theorem rrUnit_pos (x : ℝ) (hx : |x| < 1) : 0 < rrUnit x := by
  have hp (n : ℕ) (hn : 0 < n) : |x ^ n| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx (by omega)
  have h5 := hp 5 (by norm_num)
  exact div_pos
    (mul_pos (qPochR_pos x (x ^ 5) hx h5)
      (qPochR_pos (x ^ 4) (x ^ 5) (hp 4 (by norm_num)) h5))
    (mul_pos (qPochR_pos (x ^ 2) (x ^ 5) (hp 2 (by norm_num)) h5)
      (qPochR_pos (x ^ 3) (x ^ 5) (hp 3 (by norm_num)) h5))

/-- R(q) = q^(1/5) * rrUnit(q), conditional on RRUnitBridge. -/
theorem R_of_unitBridge (hb : RRUnitBridge) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    R q = q ^ ((1 : ℝ) / 5) * rrUnit q := by
  simpa only [RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR, rrUnit] using
    RNotes.PartI.Chapter03.RRThetaBridge.R_eq_rrUnit q hq0 hq1

/-- S(q) = q^(1/5) * rrUnit(-q), conditional on RRUnitBridge. -/
theorem S_of_unitBridge (hb : RRUnitBridge) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) :
    S q = q ^ ((1 : ℝ) / 5) * rrUnit (-q) := by
  simpa only [RNotes.PartI.Chapter03.RRThetaBridge.rrUnitR, rrUnit] using
    RNotes.PartI.Chapter03.RRThetaBridge.S_eq_rrUnit q hq0 hq1

/-- Positivity of R(q), conditional on RRUnitBridge. -/
theorem R_pos_of_unitBridge (hb : RRUnitBridge) (q : ℝ)
    (hq0 : 0 < q) (hq1 : q < 1) : 0 < R q := by
  rw [R_of_unitBridge hb q hq0 hq1]
  exact mul_pos (Real.rpow_pos_of_pos hq0 _)
    (rrUnit_pos q (by simpa [abs_of_pos hq0] using hq1))

/-- The fifth power of q^(1/5) is q. -/
theorem fifth_root_pow (q : ℝ) (hq0 : 0 < q) :
    (q ^ ((1 : ℝ) / 5)) ^ (5 : ℕ) = q := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
  norm_num

/-- Commutation of cube and fifth root. -/
theorem fifth_root_cube (q : ℝ) (hq0 : 0 < q) :
    (q ^ (3 : ℕ)) ^ ((1 : ℝ) / 5) =
      (q ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) := by
  calc
    (q ^ (3 : ℕ)) ^ ((1 : ℝ) / 5) =
        (q ^ ((3 : ℕ) : ℝ)) ^ ((1 : ℝ) / 5) := by
          rw [Real.rpow_natCast]
    _ = q ^ (((3 : ℕ) : ℝ) * ((1 : ℝ) / 5)) := by
          rw [Real.rpow_mul hq0.le]
    _ = q ^ (((1 : ℝ) / 5) * ((3 : ℕ) : ℝ)) := by
          rw [mul_comm (((3 : ℕ) : ℝ)) ((1 : ℝ) / 5)]
    _ = (q ^ ((1 : ℝ) / 5)) ^ (3 : ℕ) := by
          rw [Real.rpow_mul hq0.le, Real.rpow_natCast]

/-- Algebra for Entry 3.2.11: degree-three equation. -/
private theorem degree_three_algebra (t q a b : ℝ) (ht : t ^ 5 = q)
    (h : (b - a ^ 3) * (1 + q ^ 2 * a * b ^ 3) =
      3 * q * a ^ 2 * b ^ 2) :
    (t ^ 3 * b - (t * a) ^ 3) * (1 + (t * a) * (t ^ 3 * b) ^ 3) =
      3 * (t * a) ^ 2 * (t ^ 3 * b) ^ 2 := by
  rw [← ht] at h
  linear_combination t ^ 3 * h

/-- Entry 3.2.11 conditional on RRUnitBridge and the product identity. -/
theorem entry_3_2_11_from_unit (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hb : RRUnitBridge)
    (hP : (rrUnit (q ^ 3) - rrUnit q ^ 3) *
      (1 + q ^ 2 * rrUnit q * rrUnit (q ^ 3) ^ 3) =
      3 * q * rrUnit q ^ 2 * rrUnit (q ^ 3) ^ 2) :
    (R (q ^ 3) - R q ^ 3) * (1 + R q * R (q ^ 3) ^ 3) =
      3 * R q ^ 2 * R (q ^ 3) ^ 2 := by
  have h3p : 0 < q ^ 3 := pow_pos hq0 _
  have h3l : q ^ 3 < 1 := pow_lt_one₀ hq0.le hq1 (by norm_num)
  rw [R_of_unitBridge hb q hq0 hq1,
      R_of_unitBridge hb (q ^ 3) h3p h3l, fifth_root_cube q hq0]
  exact degree_three_algebra (q ^ ((1 : ℝ) / 5)) q
    (rrUnit q) (rrUnit (q ^ 3)) (fifth_root_pow q hq0) hP

/-- Algebra for Entry 3.2.12: signed pair equation. -/
private theorem signed_algebra (t q a b : ℝ) (ht : t ^ 5 = q)
    (h : q * (a*b*(a-b)^4 - a^2*b^2*(a-b)^2 + 2*a^3*b^3) +
        (a-b)*(1+q^2*a^5*b^5) = 0) :
    (t*a)*(t*b)*(t*a-t*b)^4 -
      (t*a)^2*(t*b)^2*(t*a-t*b)^2 +
      2*(t*a)^3*(t*b)^3 +
      (t*a-t*b)*(1+(t*a)^5*(t*b)^5) = 0 := by
  rw [← ht] at h
  linear_combination t * h

/-- Entry 3.2.12 conditional on RRUnitBridge and the product identity. -/
theorem entry_3_2_12_from_unit (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (hb : RRUnitBridge)
    (hP : let a := rrUnit q
          let b := rrUnit (-q)
          q * (a*b*(a-b)^4 - a^2*b^2*(a-b)^2 + 2*a^3*b^3) +
            (a-b)*(1+q^2*a^5*b^5) = 0) :
    let u := R q
    let v := S q
    u * v * (u - v) ^ 4 - u ^ 2 * v ^ 2 * (u - v) ^ 2 +
      2 * u ^ 3 * v ^ 3 + (u - v) * (1 + u ^ 5 * v ^ 5) = 0 := by
  dsimp only at hP ⊢
  rw [R_of_unitBridge hb q hq0 hq1, S_of_unitBridge hb q hq0 hq1]
  exact signed_algebra (q ^ ((1 : ℝ) / 5)) q
    (rrUnit q) (rrUnit (-q)) (fifth_root_pow q hq0) hP

end RNotes.PartI.Chapter03.RRUnitBridge


