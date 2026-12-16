-- Prove2me | Definitions.hex_00.hex_92.Def_RNotes_PartII_Chapter04_Entry_4_3_4_Telescope
-- name    : RNotes_PartII_Chapter04_Entry_4_3_4_Telescope
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T02:16:48.109302+00:00
-- url     : https://prove2.me/theorems/0092e227-1662-5654-93a7-ec2757de584f
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_3_4_Telescope
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_3_4_Telescope` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 54 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_3_4_Telescope of the rnote repository at ff7e780a.

import Definitions.hex_b3.hex_13.Def_RNotes_PartII_Chapter04_Entry_4_3_4_Analytic
import Definitions.hex_13.hex_dc.Def_RNotes_PartII_Chapter01_Entry_1_6_2
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RNotes.PartII.Chapter04.Entry_4_3_4

open RNotes
open Filter
open scoped Topology BigOperators

noncomputable section

/-- The normalized intermediate summand, with `y = a*q`. -/
noncomputable def telescopeTerm (y q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n *
      Upstream.finiteQPoch y (q ^ 2) n * y ^ n /
    Upstream.finiteQPoch (-y * q) q (2 * n)

/-- The normalized intermediate series. -/
noncomputable def telescopeSeries (y q : ℂ) : ℂ :=
  ∑' n : ℕ, telescopeTerm y q n

/-- The false-theta series on the target side. -/
noncomputable def falseThetaSeries (y q : ℂ) : ℂ :=
  RNotes.PartII.Chapter01.Entry_1_6_2.squareSeries (-y) q

private theorem norm_sq_lt_one434 (q : ℂ) (hq : ‖q‖ < 1) :
    ‖q ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

private theorem norm_mul_lt_one434
    (x z : ℂ) (hx : ‖x‖ < 1) (hz : ‖z‖ < 1) :
    ‖x * z‖ < 1 := by
  rw [norm_mul]
  calc
    ‖x‖ * ‖z‖ ≤ ‖x‖ * 1 :=
      mul_le_mul_of_nonneg_left hz.le (norm_nonneg x)
    _ = ‖x‖ := by ring
    _ < 1 := hx

private theorem one_sub_ne_zero_of_norm_lt_one434
    (z : ℂ) (hz : ‖z‖ < 1) : 1 - z ≠ 0 := by
  intro h
  have hz1 : z = 1 := by
    calc
      z = 1 - (1 - z) := by ring
      _ = 1 := by rw [h]; ring
  have hn := congrArg norm hz1
  simp at hn
  exact (ne_of_lt hz) hn

private theorem one_add_ne_zero_of_norm_lt_one434
    (z : ℂ) (hz : ‖z‖ < 1) : 1 + z ≠ 0 := by
  intro h
  have hz1 : z = -1 := by
    calc
      z = (1 + z) - 1 := by ring
      _ = -1 := by rw [h]; ring
  have hn := congrArg norm hz1
  simp at hn
  exact (ne_of_lt hz) hn

private theorem norm_y_qpow_lt_one434
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (k : ℕ) :
    ‖y * q ^ k‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hk : ‖q‖ ^ k ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  calc
    ‖y‖ * ‖q‖ ^ k ≤ ‖y‖ * 1 :=
      mul_le_mul_of_nonneg_left hk (norm_nonneg y)
    _ = ‖y‖ := by ring
    _ < 1 := hy

private theorem one_add_yqQ_ne_zero434
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    1 + y * q * (q ^ 2) ^ n ≠ 0 := by
  apply one_add_ne_zero_of_norm_lt_one434
  have hpow : y * q * (q ^ 2) ^ n = y * q ^ (2 * n + 1) := by
    rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul], pow_add, pow_one]
    ring
  rw [hpow]
  exact norm_y_qpow_lt_one434 y q hy hq (2 * n + 1)

private theorem one_add_yq2Q_ne_zero434
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    1 + y * q ^ 2 * (q ^ 2) ^ n ≠ 0 := by
  apply one_add_ne_zero_of_norm_lt_one434
  have hpow : y * q ^ 2 * (q ^ 2) ^ n = y * q ^ (2 * n + 2) := by
    rw [show (q ^ 2) ^ n = q ^ (2 * n) by rw [← pow_mul], pow_add]
    ring
  rw [hpow]
  exact norm_y_qpow_lt_one434 y q hy hq (2 * n + 2)

private theorem telescope_denominator_ne_zero
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch (-y * q) q (2 * n) ≠ 0 := by
  have hyq : ‖-y * q‖ < 1 := by
    simpa [norm_neg] using norm_mul_lt_one434 y q hy hq
  exact finiteQPoch_ne_zero_of_norm_lt_one (-y * q) q hyq hq (2 * n)

/-! ## Absolute summability of the normalized series -/

noncomputable def telescopeCoefficient (y q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n *
    Upstream.finiteQPoch y (q ^ 2) n *
      (Upstream.finiteQPoch (-y * q) q (2 * n))⁻¹

private theorem telescopeTerm_eq_coefficient_mul
    (y q : ℂ) (n : ℕ) :
    telescopeTerm y q n = telescopeCoefficient y q n * y ^ n := by
  unfold telescopeTerm telescopeCoefficient
  rw [div_eq_mul_inv]
  ring

private theorem exists_telescopeCoefficient_norm_bound
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖telescopeCoefficient y q n‖ ≤ C := by
  have hQ := norm_sq_lt_one434 q hq
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      q (q ^ 2) hQ
  obtain ⟨Cy, hCy⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      y (q ^ 2) hQ
  have hyq : ‖-y * q‖ < 1 := by
    simpa [norm_neg] using norm_mul_lt_one434 y q hy hq
  have hinf : qPochhammerInfinity (-y * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-y * q) q hyq hq
  obtain ⟨Cd, hCd⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-y * q) q hq hinf
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans (hCq 0)
  have hCy0 : 0 ≤ Cy :=
    (norm_nonneg (Upstream.finiteQPoch y (q ^ 2) 0)).trans (hCy 0)
  have hCd0 : 0 ≤ Cd :=
    (norm_nonneg ((Upstream.finiteQPoch (-y * q) q 0)⁻¹)).trans (hCd 0)
  refine ⟨Cq * Cy * Cd, mul_nonneg (mul_nonneg hCq0 hCy0) hCd0, ?_⟩
  intro n
  unfold telescopeCoefficient
  simp only [norm_mul]
  calc
    ‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch y (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-y * q) q (2 * n))⁻¹‖ ≤
        Cq * Cy * Cd := by
      gcongr
      · exact hCq n
      · exact hCy n
      · exact hCd (2 * n)
    _ = Cq * Cy * Cd := rfl

private theorem telescopeTerm_summable
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    Summable (telescopeTerm y q) := by
  obtain ⟨C, _hC0, hC⟩ :=
    exists_telescopeCoefficient_norm_bound y q hy hq
  have hmajor : Summable (fun n : ℕ => C * ‖y‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg y) hy).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [telescopeTerm_eq_coefficient_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right (hC n)
    (pow_nonneg (norm_nonneg y) n)

/-! ## The exact finite-product telescope -/

/-- The polynomial certificate from the elementary q-difference proof. -/
theorem entry434_polynomial_certificate (y q X : ℂ) :
    (1 - y) * (1 + y * q * X) * (1 + y * q ^ 2 * X) +
        y * q * (1 + y) * (1 + y * q) * X * (1 - y * X) =
      (1 - y ^ 2 * X) * (1 + y * q * X) * (1 + y * q ^ 2 * X) -
        y * (1 - y * X) * (1 - q * X) * (1 - y ^ 2 * q ^ 2 * X) := by
  ring

private theorem finite_parameter_shift_div434
    (y q : ℂ) (hy : ‖y‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch (y * q ^ 2) (q ^ 2) n =
      ((1 - y * (q ^ 2) ^ n) / (1 - y)) *
        Upstream.finiteQPoch y (q ^ 2) n := by
  have h0 := one_sub_ne_zero_of_norm_lt_one434 y hy
  have h := finiteQPoch_parameter_shift y (q ^ 2) n
  apply mul_left_cancel₀ h0
  calc
    (1 - y) * Upstream.finiteQPoch (y * q ^ 2) (q ^ 2) n =
        (1 - y * (q ^ 2) ^ n) *
          Upstream.finiteQPoch y (q ^ 2) n := by
      simpa using h
    _ = (1 - y) *
        (((1 - y * (q ^ 2) ^ n) / (1 - y)) *
          Upstream.finiteQPoch y (q ^ 2) n) := by
      field_simp [h0]

private theorem denominator_parameter_shift_div434
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    Upstream.finiteQPoch (-(y * q ^ 2) * q) q (2 * n) =
      (((1 + y * q * (q ^ 2) ^ n) *
          (1 + y * q ^ 2 * (q ^ 2) ^ n)) /
        ((1 + y * q) * (1 + y * q ^ 2))) *
          Upstream.finiteQPoch (-y * q) q (2 * n) := by
  have hpow : q ^ (2 * n) = (q ^ 2) ^ n := by
    rw [← pow_mul]
  have h1raw := finiteQPoch_parameter_shift (-y * q) q (2 * n)
  rw [hpow] at h1raw
  have h1 :
      (1 + y * q) * Upstream.finiteQPoch (-y * q ^ 2) q (2 * n) =
        (1 + y * q * (q ^ 2) ^ n) *
          Upstream.finiteQPoch (-y * q) q (2 * n) := by
    convert h1raw using 1 <;> (try rfl) <;> ring
  have h2raw := finiteQPoch_parameter_shift (-y * q ^ 2) q (2 * n)
  rw [hpow] at h2raw
  have h2 :
      (1 + y * q ^ 2) *
          Upstream.finiteQPoch (-(y * q ^ 2) * q) q (2 * n) =
        (1 + y * q ^ 2 * (q ^ 2) ^ n) *
          Upstream.finiteQPoch (-y * q ^ 2) q (2 * n) := by
    convert h2raw using 1 <;> (try rfl) <;> ring
  have hprod :
      ((1 + y * q) * (1 + y * q ^ 2)) *
          Upstream.finiteQPoch (-(y * q ^ 2) * q) q (2 * n) =
        ((1 + y * q * (q ^ 2) ^ n) *
          (1 + y * q ^ 2 * (q ^ 2) ^ n)) *
          Upstream.finiteQPoch (-y * q) q (2 * n) := by
    calc
      ((1 + y * q) * (1 + y * q ^ 2)) *
          Upstream.finiteQPoch (-(y * q ^ 2) * q) q (2 * n) =
        (1 + y * q) *
          ((1 + y * q ^ 2) *
            Upstream.finiteQPoch (-(y * q ^ 2) * q) q (2 * n)) := by ring
      _ = (1 + y * q) *
          ((1 + y * q ^ 2 * (q ^ 2) ^ n) *
            Upstream.finiteQPoch (-y * q ^ 2) q (2 * n)) := by rw [h2]
      _ = (1 + y * q ^ 2 * (q ^ 2) ^ n) *
          ((1 + y * q) *
            Upstream.finiteQPoch (-y * q ^ 2) q (2 * n)) := by ring
      _ = ((1 + y * q * (q ^ 2) ^ n) *
          (1 + y * q ^ 2 * (q ^ 2) ^ n)) *
          Upstream.finiteQPoch (-y * q) q (2 * n) := by rw [h1]; ring
  have hA1 : 1 + y * q ≠ 0 := by
    simpa using one_add_yqQ_ne_zero434 y q hy hq 0
  have hA2 : 1 + y * q ^ 2 ≠ 0 := by
    simpa using one_add_yq2Q_ne_zero434 y q hy hq 0
  have hA : (1 + y * q) * (1 + y * q ^ 2) ≠ 0 :=
    mul_ne_zero hA1 hA2
  apply mul_left_cancel₀ hA
  calc
    ((1 + y * q) * (1 + y * q ^ 2)) *
        Upstream.finiteQPoch (-(y * q ^ 2) * q) q (2 * n) =
      ((1 + y * q * (q ^ 2) ^ n) *
        (1 + y * q ^ 2 * (q ^ 2) ^ n)) *
        Upstream.finiteQPoch (-y * q) q (2 * n) := hprod
    _ = ((1 + y * q) * (1 + y * q ^ 2)) *
        ((((1 + y * q * (q ^ 2) ^ n) *
            (1 + y * q ^ 2 * (q ^ 2) ^ n)) /
          ((1 + y * q) * (1 + y * q ^ 2))) *
            Upstream.finiteQPoch (-y * q) q (2 * n)) := by
      field_simp [hA]

private theorem denominator_succ434 (y q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (-y * q) q (2 * (n + 1)) =
      Upstream.finiteQPoch (-y * q) q (2 * n) *
        (1 + y * q * (q ^ 2) ^ n) *
        (1 + y * q ^ 2 * (q ^ 2) ^ n) := by
  rw [show 2 * (n + 1) = 2 * n + 2 by omega, finiteQPoch_add_two]
  have h0 : q ^ (2 * n) = (q ^ 2) ^ n := by rw [← pow_mul]
  have h1 : q ^ (2 * n + 1) = q * (q ^ 2) ^ n := by
    rw [pow_add, pow_one, h0]
    ring
  rw [h0, h1]
  ring

set_option maxHeartbeats 1000000 in
private theorem telescopeTerm_parameter_shift434
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    telescopeTerm (y * q ^ 2) q n =
      telescopeTerm y q n *
        (((q ^ 2) ^ n * (1 - y * (q ^ 2) ^ n) *
            (1 + y * q) * (1 + y * q ^ 2)) /
          ((1 - y) * (1 + y * q * (q ^ 2) ^ n) *
            (1 + y * q ^ 2 * (q ^ 2) ^ n))) := by
  have hB := finite_parameter_shift_div434 y q hy n
  have hD := denominator_parameter_shift_div434 y q hy hq n
  have hD0 := telescope_denominator_ne_zero y q hy hq n
  have h0 := one_sub_ne_zero_of_norm_lt_one434 y hy
  have hA1 := one_add_yqQ_ne_zero434 y q hy hq 0
  have hA2 := one_add_yq2Q_ne_zero434 y q hy hq 0
  have hE1 := one_add_yqQ_ne_zero434 y q hy hq n
  have hE2 := one_add_yq2Q_ne_zero434 y q hy hq n
  unfold telescopeTerm
  rw [hB, hD, mul_pow]
  field_simp [hD0, h0, hA1, hA2, hE1, hE2]

private theorem telescopeTerm_succ434
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    telescopeTerm y q (n + 1) =
      telescopeTerm y q n *
        (y * (1 - q * (q ^ 2) ^ n) * (1 - y * (q ^ 2) ^ n) /
          ((1 + y * q * (q ^ 2) ^ n) *
            (1 + y * q ^ 2 * (q ^ 2) ^ n))) := by
  have hD0 := telescope_denominator_ne_zero y q hy hq n
  have hE1 := one_add_yqQ_ne_zero434 y q hy hq n
  have hE2 := one_add_yq2Q_ne_zero434 y q hy hq n
  unfold telescopeTerm
  rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ,
    denominator_succ434, pow_succ]
  field_simp [hD0, hE1, hE2]
  ring

noncomputable def telescopeR (y q : ℂ) (n : ℕ) : ℂ :=
  (1 - y ^ 2 * (q ^ 2) ^ n) / (1 - y)

noncomputable def telescopeU (y q : ℂ) (n : ℕ) : ℂ :=
  telescopeR y q n * telescopeTerm y q n

noncomputable def shiftWeight (y q X : ℂ) : ℂ :=
  y * q * (1 + y) * (1 + y * q) * X * (1 - y * X) /
    ((1 - y) * (1 + y * q * X) * (1 + y * q ^ 2 * X))

noncomputable def successorWeight (y q X : ℂ) : ℂ :=
  y * (1 - q * X) * (1 - y * X) /
    ((1 + y * q * X) * (1 + y * q ^ 2 * X))

private theorem rational_certificate434
    (y q X : ℂ)
    (h0 : 1 - y ≠ 0)
    (h1 : 1 + y * q * X ≠ 0)
    (h2 : 1 + y * q ^ 2 * X ≠ 0) :
    1 + shiftWeight y q X =
      (1 - y ^ 2 * X) / (1 - y) -
        ((1 - y ^ 2 * q ^ 2 * X) / (1 - y)) *
          successorWeight y q X := by
  unfold shiftWeight successorWeight
  field_simp [h0, h1, h2]
  ring

set_option maxHeartbeats 1000000 in
private theorem scaled_parameter_shift434
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    (y * q * (1 + y) / (1 + y * q ^ 2)) *
        telescopeTerm (y * q ^ 2) q n =
      shiftWeight y q ((q ^ 2) ^ n) * telescopeTerm y q n := by
  rw [telescopeTerm_parameter_shift434 y q hy hq n]
  have h0 : 1 - y ≠ 0 := one_sub_ne_zero_of_norm_lt_one434 y hy
  have hA2 : 1 + y * q ^ 2 ≠ 0 := by
    simpa using one_add_yq2Q_ne_zero434 y q hy hq 0
  have hE1 := one_add_yqQ_ne_zero434 y q hy hq n
  have hE2 := one_add_yq2Q_ne_zero434 y q hy hq n
  unfold shiftWeight
  field_simp [h0, hA2, hE1, hE2]

private theorem telescope_term_difference434
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    telescopeTerm y q n +
        (y * q * (1 + y) / (1 + y * q ^ 2)) *
          telescopeTerm (y * q ^ 2) q n =
      telescopeU y q n - telescopeU y q (n + 1) := by
  rw [scaled_parameter_shift434 y q hy hq n]
  unfold telescopeU telescopeR
  rw [telescopeTerm_succ434 y q hy hq n]
  have h0 := one_sub_ne_zero_of_norm_lt_one434 y hy
  have h1 := one_add_yqQ_ne_zero434 y q hy hq n
  have h2 := one_add_yq2Q_ne_zero434 y q hy hq n
  have hcert := rational_certificate434 y q ((q ^ 2) ^ n) h0 h1 h2
  calc
    telescopeTerm y q n +
        shiftWeight y q ((q ^ 2) ^ n) * telescopeTerm y q n =
      (1 + shiftWeight y q ((q ^ 2) ^ n)) * telescopeTerm y q n := by ring
    _ = ((1 - y ^ 2 * (q ^ 2) ^ n) / (1 - y) -
          ((1 - y ^ 2 * q ^ 2 * (q ^ 2) ^ n) / (1 - y)) *
            successorWeight y q ((q ^ 2) ^ n)) *
          telescopeTerm y q n := by rw [hcert]
    _ = (1 - y ^ 2 * (q ^ 2) ^ n) / (1 - y) * telescopeTerm y q n -
        (1 - y ^ 2 * (q ^ 2) ^ (n + 1)) / (1 - y) *
          (telescopeTerm y q n * successorWeight y q ((q ^ 2) ^ n)) := by
      have hqstep : (q ^ 2) ^ (n + 1) = (q ^ 2) ^ n * q ^ 2 := by
        rw [pow_succ]
      rw [hqstep]
      ring
    _ = (1 - y ^ 2 * (q ^ 2) ^ n) / (1 - y) * telescopeTerm y q n -
        (1 - y ^ 2 * (q ^ 2) ^ (n + 1)) / (1 - y) *
          (telescopeTerm y q n *
            (y * (1 - q * (q ^ 2) ^ n) * (1 - y * (q ^ 2) ^ n) /
              ((1 + y * q * (q ^ 2) ^ n) *
                (1 + y * q ^ 2 * (q ^ 2) ^ n)))) := by
      simp [successorWeight]

private theorem telescopeR_norm_bound434
    (y q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    ‖telescopeR y q n‖ ≤
      (1 + ‖y‖ ^ 2) * ‖(1 - y)⁻¹‖ := by
  unfold telescopeR
  rw [div_eq_mul_inv, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  calc
    ‖1 - y ^ 2 * (q ^ 2) ^ n‖ ≤
        ‖(1 : ℂ)‖ + ‖y ^ 2 * (q ^ 2) ^ n‖ := norm_sub_le _ _
    _ = 1 + ‖y‖ ^ 2 * ‖q ^ 2‖ ^ n := by
      simp [norm_mul, norm_pow]
    _ ≤ 1 + ‖y‖ ^ 2 * 1 := by
      gcongr
      exact pow_le_one₀ (norm_nonneg (q ^ 2)) (norm_sq_lt_one434 q hq).le
    _ = 1 + ‖y‖ ^ 2 := by ring

private theorem telescopeU_summable
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    Summable (telescopeU y q) := by
  let C : ℝ := (1 + ‖y‖ ^ 2) * ‖(1 - y)⁻¹‖
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hT := telescopeTerm_summable y q hy hq
  have hmajor : Summable (fun n : ℕ => C * ‖telescopeTerm y q n‖) :=
    hT.norm.mul_left C
  apply hmajor.of_norm_bounded
  intro n
  unfold telescopeU
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right
    (by simpa [C] using telescopeR_norm_bound434 y q hq n)
    (norm_nonneg (telescopeTerm y q n))

private theorem telescopeU_zero434
    (y q : ℂ) (hy : ‖y‖ < 1) :
    telescopeU y q 0 = 1 + y := by
  have h0 := one_sub_ne_zero_of_norm_lt_one434 y hy
  unfold telescopeU telescopeR telescopeTerm
  simp [Upstream.finiteQPoch_zero, h0]
  field_simp [h0]
  ring

/-- The normalized series satisfies the elementary q-difference equation. -/
theorem telescopeSeries_functional
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    telescopeSeries y q +
        (y * q * (1 + y) / (1 + y * q ^ 2)) *
          telescopeSeries (y * q ^ 2) q =
      1 + y := by
  have hyq2 : ‖y * q ^ 2‖ < 1 :=
    norm_mul_lt_one434 y (q ^ 2) hy (norm_sq_lt_one434 q hq)
  have hT := telescopeTerm_summable y q hy hq
  have hTshift := telescopeTerm_summable (y * q ^ 2) q hyq2 hq
  have hscaled := hTshift.mul_left
    (y * q * (1 + y) / (1 + y * q ^ 2))
  have hU := telescopeU_summable y q hy hq
  have hUsucc : Summable (fun n : ℕ => telescopeU y q (n + 1)) := by
    simpa [Function.comp_def] using hU.comp_injective Nat.succ_injective
  calc
    telescopeSeries y q +
        (y * q * (1 + y) / (1 + y * q ^ 2)) *
          telescopeSeries (y * q ^ 2) q =
      ∑' n : ℕ, (telescopeTerm y q n +
        (y * q * (1 + y) / (1 + y * q ^ 2)) *
          telescopeTerm (y * q ^ 2) q n) := by
        rw [telescopeSeries, telescopeSeries,
          hT.tsum_add hscaled, tsum_mul_left]
    _ = ∑' n : ℕ, (telescopeU y q n - telescopeU y q (n + 1)) :=
      tsum_congr (telescope_term_difference434 y q hy hq)
    _ = (∑' n : ℕ, telescopeU y q n) -
        ∑' n : ℕ, telescopeU y q (n + 1) :=
      hU.tsum_sub hUsucc
    _ = telescopeU y q 0 := by
      rw [hU.tsum_eq_zero_add]
      ring
    _ = 1 + y := telescopeU_zero434 y q hy

/-! ## Uniform control on the quadratic parameter orbit -/

/-- Every point `a * Q^N` stays in the open unit disk when both `a` and `Q`
start there. -/
private theorem shifted_parameter_norm_lt_one434
    (a Q : ℂ) (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1) (N : ℕ) :
    ‖a * Q ^ N‖ < 1 := by
  rw [norm_mul, norm_pow]
  have hpow : ‖Q‖ ^ N ≤ 1 :=
    pow_le_one₀ (norm_nonneg Q) hQ.le
  calc
    ‖a‖ * ‖Q‖ ^ N ≤ ‖a‖ * 1 :=
      mul_le_mul_of_nonneg_left hpow (norm_nonneg a)
    _ = ‖a‖ := by ring
    _ < 1 := ha

/-- All shifted finite products `(a*Q^N;Q)_n` have one norm bound.  This is
proved locally from `finiteQPoch_add` and the two one-index bounds already
exported by Entry 1.4.3. -/
private theorem exists_shiftedFinitePoch_norm_bound434
    (a Q : ℂ) (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ,
      ‖Upstream.finiteQPoch (a * Q ^ N) Q n‖ ≤ C := by
  obtain ⟨B, hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound a Q hQ
  have hinf : qPochhammerInfinity a Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one a Q ha hQ
  obtain ⟨E, hE⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      a Q hQ hinf
  have hB0 : 0 ≤ B :=
    (norm_nonneg (Upstream.finiteQPoch a Q 0)).trans (hB 0)
  have hE0 : 0 ≤ E :=
    (norm_nonneg ((Upstream.finiteQPoch a Q 0)⁻¹)).trans (hE 0)
  refine ⟨E * B, mul_nonneg hE0 hB0, ?_⟩
  intro N n
  have hshift :
      Upstream.finiteQPoch (a * Q ^ N) Q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one
      (a * Q ^ N) Q
      (shifted_parameter_norm_lt_one434 a Q ha hQ N) hQ n
  have hprefix : Upstream.finiteQPoch a Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one a Q ha hQ N
  have htotal : Upstream.finiteQPoch a Q (N + n) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one a Q ha hQ (N + n)
  have hsplit := finiteQPoch_add a Q N n
  have heq :
      Upstream.finiteQPoch (a * Q ^ N) Q n =
        (Upstream.finiteQPoch a Q N)⁻¹ *
          Upstream.finiteQPoch a Q (N + n) := by
    field_simp [hshift, hprefix, htotal]
    rw [hsplit]
    ring
  rw [heq, norm_mul]
  exact mul_le_mul (hE N) (hB (N + n))
    (norm_nonneg _) hE0

/-- Reciprocals of all shifted finite products also have one two-index norm
bound. -/
private theorem exists_shiftedFinitePoch_inv_norm_bound434
    (a Q : ℂ) (ha : ‖a‖ < 1) (hQ : ‖Q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ,
      ‖(Upstream.finiteQPoch (a * Q ^ N) Q n)⁻¹‖ ≤ C := by
  obtain ⟨B, hB⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound a Q hQ
  have hinf : qPochhammerInfinity a Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one a Q ha hQ
  obtain ⟨E, hE⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      a Q hQ hinf
  have hB0 : 0 ≤ B :=
    (norm_nonneg (Upstream.finiteQPoch a Q 0)).trans (hB 0)
  have hE0 : 0 ≤ E :=
    (norm_nonneg ((Upstream.finiteQPoch a Q 0)⁻¹)).trans (hE 0)
  refine ⟨B * E, mul_nonneg hB0 hE0, ?_⟩
  intro N n
  have hshift :
      Upstream.finiteQPoch (a * Q ^ N) Q n ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one
      (a * Q ^ N) Q
      (shifted_parameter_norm_lt_one434 a Q ha hQ N) hQ n
  have hprefix : Upstream.finiteQPoch a Q N ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one a Q ha hQ N
  have htotal : Upstream.finiteQPoch a Q (N + n) ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one a Q ha hQ (N + n)
  have hsplit := finiteQPoch_add a Q N n
  have hinverse :
      (Upstream.finiteQPoch (a * Q ^ N) Q n)⁻¹ =
        Upstream.finiteQPoch a Q N *
          (Upstream.finiteQPoch a Q (N + n))⁻¹ := by
    field_simp [hshift, hprefix, htotal]
    rw [hsplit]
    ring
  rw [hinverse, norm_mul]
  exact mul_le_mul (hB N) (hE (N + n))
    (norm_nonneg _) hB0

/-- One geometric coefficient bound works simultaneously for every orbit
index `N` and every series index `n`. -/
private theorem exists_orbit_telescopeCoefficient_norm_bound434
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ,
      ‖telescopeCoefficient (y * (q ^ 2) ^ N) q n‖ ≤ C := by
  have hQ := norm_sq_lt_one434 q hq
  obtain ⟨Cq, hCq⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      q (q ^ 2) hQ
  obtain ⟨Cy, hCy0, hCy⟩ :=
    exists_shiftedFinitePoch_norm_bound434 y (q ^ 2) hy hQ
  have hyq : ‖-y * q‖ < 1 := by
    simpa [norm_neg] using norm_mul_lt_one434 y q hy hq
  obtain ⟨Cd, hCd0, hCd⟩ :=
    exists_shiftedFinitePoch_inv_norm_bound434 (-y * q) q hyq hq
  have hCq0 : 0 ≤ Cq :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans (hCq 0)
  refine ⟨Cq * Cy * Cd,
    mul_nonneg (mul_nonneg hCq0 hCy0) hCd0, ?_⟩
  intro N n
  have hQpow : (q ^ 2) ^ N = q ^ (2 * N) := by
    rw [← pow_mul]
  have hparameter :
      -(y * (q ^ 2) ^ N) * q =
        (-y * q) * q ^ (2 * N) := by
    rw [hQpow]
    ring
  unfold telescopeCoefficient
  rw [hparameter]
  simp only [norm_mul]
  have hfirst :
      ‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖Upstream.finiteQPoch
            (y * (q ^ 2) ^ N) (q ^ 2) n‖ ≤
        Cq * Cy :=
    mul_le_mul (hCq n) (hCy N n)
      (norm_nonneg _) hCq0
  exact mul_le_mul hfirst (hCd (2 * N) (2 * n))
    (norm_nonneg _) (mul_nonneg hCq0 hCy0)

/-- Fixed finite q-Pochhammer length is continuous at parameter zero.  This
local lemma avoids relying on any uncertain general continuity theorem name. -/
private theorem tendsto_finiteQPoch_parameter_zero434
    (u : ℕ → ℂ) (hu : Tendsto u atTop (𝓝 0))
    (Q : ℂ) (n : ℕ) :
    Tendsto (fun N : ℕ => Upstream.finiteQPoch (u N) Q n)
      atTop (𝓝 1) := by
  induction n with
  | zero =>
      simpa using
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1))
  | succ n ih =>
      have hfactor :
          Tendsto (fun N : ℕ => 1 - u N * Q ^ n)
            atTop (𝓝 1) := by
        simpa using
          (tendsto_const_nhds.sub (hu.mul_const (Q ^ n)))
      simpa [Upstream.finiteQPoch_succ] using ih.mul hfactor

/-- Normal convergence on the full quadratic orbit.  The majorant is the
single geometric series `C * ‖y‖^n`, independent of `N`. -/
theorem telescopeSeries_parameter_tendsto_one
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => telescopeSeries (y * (q ^ 2) ^ N) q)
      atTop (𝓝 1) := by
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  obtain ⟨C, hC0, hC⟩ :=
    exists_orbit_telescopeCoefficient_norm_bound434 y q hy hq
  have hbound : Summable (fun n : ℕ => C * ‖y‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg y) hy).mul_left C
  have hparameter :=
    RNotes.PartII.Chapter01.Entry_1_6_2.parameter_tendsto_zero y q hq
  have hdenParameter :
      Tendsto
        (fun N : ℕ => -(y * (q ^ 2) ^ N) * q)
        atTop (𝓝 0) := by
    simpa using hparameter.neg.mul_const q
  have hpointwise (n : ℕ) :
      Tendsto
        (fun N : ℕ =>
          telescopeTerm (y * (q ^ 2) ^ N) q n)
        atTop (𝓝 (limitTerm n)) := by
    cases n with
    | zero =>
        simp [telescopeTerm, limitTerm]
    | succ n =>
        have hnum :=
          tendsto_finiteQPoch_parameter_zero434
            (fun N : ℕ => y * (q ^ 2) ^ N)
            hparameter (q ^ 2) (n + 1)
        have hden :=
          tendsto_finiteQPoch_parameter_zero434
            (fun N : ℕ => -(y * (q ^ 2) ^ N) * q)
            hdenParameter q (2 * (n + 1))
        have hpow := hparameter.pow (n + 1)
        have hconstant :
            Tendsto
              (fun _ : ℕ =>
                Upstream.finiteQPoch q (q ^ 2) (n + 1))
              atTop
              (𝓝 (Upstream.finiteQPoch q (q ^ 2) (n + 1))) :=
          tendsto_const_nhds
        first | exact (((hconstant.mul hnum).mul hpow).div hden one_ne_zero)
              | (have hsimpa_aux := (((hconstant.mul hnum).mul hpow).div hden one_ne_zero); simp [telescopeTerm, limitTerm] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := (((hconstant.mul hnum).mul hpow).div hden one_ne_zero); simp [telescopeTerm, limitTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta telescopeTerm; simpa [telescopeTerm, limitTerm] using (((hconstant.mul hnum).mul hpow).div hden one_ne_zero))
              | (delta limitTerm; simpa [telescopeTerm, limitTerm] using (((hconstant.mul hnum).mul hpow).div hden one_ne_zero))
              | simpa [telescopeTerm, limitTerm] using (((hconstant.mul hnum).mul hpow).div hden one_ne_zero)
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖telescopeTerm (y * (q ^ 2) ^ N) q n‖ ≤
          C * ‖y‖ ^ n := by
    exact Eventually.of_forall fun N n => by
      have hQN : ‖(q ^ 2) ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg (q ^ 2))
          (norm_sq_lt_one434 q hq).le
      have harg :
          ‖y * (q ^ 2) ^ N‖ ≤ ‖y‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg y) hQN
      rw [telescopeTerm_eq_coefficient_mul, norm_mul, norm_pow]
      exact mul_le_mul (hC N n)
        (pow_le_pow_left₀ (norm_nonneg _) harg n)
        (pow_nonneg (norm_nonneg _) n) hC0
  have ht :=
    tendsto_tsum_of_dominated_convergence
      hbound hpointwise hdominated
  simpa [telescopeSeries, limitTerm] using ht

/-- The Entry-1.6.2 false-theta series has the same constant-term limit on
this orbit. -/
theorem falseThetaSeries_parameter_tendsto_one
    (y q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => falseThetaSeries (y * (q ^ 2) ^ N) q)
      atTop (𝓝 1) := by
  simpa [falseThetaSeries] using
    RNotes.PartII.Chapter01.Entry_1_6_2.squareSeries_parameter_tendsto_one
      (-y) q hq

/-! ## Homogeneous error equation and its finite iteration -/

/-- The false-theta side satisfies `F(y)=1-y*q*F(y*q²)`. -/
private theorem falseThetaSeries_functional434
    (y q : ℂ) (hq : ‖q‖ < 1) :
    falseThetaSeries y q =
      1 - y * q * falseThetaSeries (y * q ^ 2) q := by
  unfold falseThetaSeries
  rw [RNotes.PartII.Chapter01.Entry_1_6_2.squareSeries_functional (-y) q hq]
  have hshift : (-y) * q ^ 2 = -(y * q ^ 2) := by ring
  rw [hshift]
  ring

/-- Error between the normalized telescope series and the proposed
false-theta solution. -/
noncomputable def telescopeDifference (y q : ℂ) : ℂ :=
  telescopeSeries y q - (1 + y) * falseThetaSeries y q

/-- The inhomogeneous terms cancel. -/
private theorem telescopeDifference_functional
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    telescopeDifference y q =
      -(y * q * (1 + y) / (1 + y * q ^ 2)) *
        telescopeDifference (y * q ^ 2) q := by
  have hden : 1 + y * q ^ 2 ≠ 0 :=
    one_add_ne_zero_of_norm_lt_one434
      (y * q ^ 2)
      (norm_y_qpow_lt_one434 y q hy hq 2)
  have hS := telescopeSeries_functional y q hy hq
  have hS' :
      telescopeSeries y q =
        1 + y -
          (y * q * (1 + y) / (1 + y * q ^ 2)) *
            telescopeSeries (y * q ^ 2) q := by
    calc
      telescopeSeries y q =
          (telescopeSeries y q +
              (y * q * (1 + y) / (1 + y * q ^ 2)) *
                telescopeSeries (y * q ^ 2) q) -
            (y * q * (1 + y) / (1 + y * q ^ 2)) *
              telescopeSeries (y * q ^ 2) q := by ring
      _ = 1 + y -
            (y * q * (1 + y) / (1 + y * q ^ 2)) *
              telescopeSeries (y * q ^ 2) q := by
        rw [hS]
  have hF := falseThetaSeries_functional434 y q hq
  unfold telescopeDifference
  rw [hS', hF]
  field_simp [hden]
  ring

/-- Closed form for the product of the first `N` homogeneous coefficients. -/
noncomputable def entry434Multiplier (y q : ℂ) (N : ℕ) : ℂ :=
  ((-1 : ℂ) ^ N * y ^ N * q ^ (N ^ 2)) *
    ((1 + y) / (1 + y * q ^ (2 * N)))

set_option maxHeartbeats 1000000 in
/-- One more homogeneous step changes the closed multiplier by exactly the
next functional-equation coefficient. -/
private theorem entry434Multiplier_succ
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (N : ℕ) :
    entry434Multiplier y q N *
        (-( (y * (q ^ 2) ^ N) * q *
              (1 + y * (q ^ 2) ^ N) /
            (1 + (y * (q ^ 2) ^ N) * q ^ 2))) =
      entry434Multiplier y q (N + 1) := by
  have hQpow : (q ^ 2) ^ N = q ^ (2 * N) := by
    rw [← pow_mul]
  have hden0 : 1 + y * q ^ (2 * N) ≠ 0 :=
    one_add_ne_zero_of_norm_lt_one434
      (y * q ^ (2 * N))
      (norm_y_qpow_lt_one434 y q hy hq (2 * N))
  have hdenNext :
      1 + (y * q ^ (2 * N)) * q ^ 2 ≠ 0 := by
    apply one_add_ne_zero_of_norm_lt_one434
    have heq :
        (y * q ^ (2 * N)) * q ^ 2 =
          y * q ^ (2 * (N + 1)) := by
      rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]
      ring
    rw [heq]
    exact norm_y_qpow_lt_one434 y q hy hq (2 * (N + 1))
  have hdenNext' :
      1 + y * (q ^ (2 * N) * q ^ 2) ≠ 0 := by
    simpa [mul_assoc] using hdenNext
  have hsign :
      (-1 : ℂ) ^ (N + 1) = (-1 : ℂ) ^ N * (-1) := by
    rw [pow_succ]
  have hyPow : y ^ (N + 1) = y ^ N * y := by
    rw [pow_succ]
  have hqSquare :
      q ^ ((N + 1) ^ 2) =
        q ^ (N ^ 2) * q ^ (2 * N) * q := by
    have hsquare : (N + 1) ^ 2 = N ^ 2 + 2 * N + 1 := by
      ring
    rw [hsquare, pow_add, pow_add, pow_one]
  have hqTwice :
      q ^ (2 * (N + 1)) = q ^ (2 * N) * q ^ 2 := by
    rw [show 2 * (N + 1) = 2 * N + 2 by omega, pow_add]
  unfold entry434Multiplier
  rw [hQpow, hsign, hyPow, hqSquare, hqTwice]
  field_simp [hden0, hdenNext, hdenNext']

/-- Exact finite iteration of the homogeneous error equation. -/
theorem telescopeDifference_iterate
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) (N : ℕ) :
    telescopeDifference y q =
      entry434Multiplier y q N *
        telescopeDifference (y * (q ^ 2) ^ N) q := by
  induction N with
  | zero =>
      have hy1 : 1 + y ≠ 0 :=
        one_add_ne_zero_of_norm_lt_one434 y hy
      simp [entry434Multiplier, hy1]
  | succ N ih =>
      have hyN : ‖y * (q ^ 2) ^ N‖ < 1 :=
        shifted_parameter_norm_lt_one434
          y (q ^ 2) hy (norm_sq_lt_one434 q hq) N
      have harg :
          (y * (q ^ 2) ^ N) * q ^ 2 =
            y * (q ^ 2) ^ (N + 1) := by
        rw [pow_succ]
        ring
      calc
        telescopeDifference y q =
            entry434Multiplier y q N *
              telescopeDifference (y * (q ^ 2) ^ N) q := ih
        _ = entry434Multiplier y q N *
              (-( (y * (q ^ 2) ^ N) * q *
                    (1 + y * (q ^ 2) ^ N) /
                  (1 + (y * (q ^ 2) ^ N) * q ^ 2)) *
                telescopeDifference
                  (y * (q ^ 2) ^ (N + 1)) q) := by
            rw [telescopeDifference_functional
              (y * (q ^ 2) ^ N) q hyN hq, harg]
        _ = entry434Multiplier y q (N + 1) *
              telescopeDifference
                (y * (q ^ 2) ^ (N + 1)) q := by
            rw [← mul_assoc,
              entry434Multiplier_succ y q hy hq N]

/-! ## Vanishing of the iterated tail -/

/-- The explicit multiplier has quadratic q-decay. -/
theorem entry434Multiplier_tendsto_zero
    (y q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (entry434Multiplier y q) atTop (𝓝 0) := by
  have hmonomial0 :=
    (RNotes.PartII.Chapter01.Entry_1_6_2.squareTerm_summable
      (-y) q hq).tendsto_atTop_zero
  have hmonomial :
      Tendsto
        (fun N : ℕ =>
          (-1 : ℂ) ^ N * y ^ N * q ^ (N ^ 2))
        atTop (𝓝 0) := by
    apply hmonomial0.congr'
    exact Eventually.of_forall fun N => by
      unfold RNotes.PartII.Chapter01.Entry_1_6_2.squareTerm
      rw [show -y = (-1 : ℂ) * y by ring, mul_pow]
  have hone :
      Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have hdenQ :
      Tendsto
        (fun N : ℕ => 1 + y * (q ^ 2) ^ N)
        atTop (𝓝 1) := by
    simpa using hone.add
      (RNotes.PartII.Chapter01.Entry_1_6_2.parameter_tendsto_zero y q hq)
  have hden :
      Tendsto
        (fun N : ℕ => 1 + y * q ^ (2 * N))
        atTop (𝓝 1) := by
    apply hdenQ.congr'
    exact Eventually.of_forall fun N => by
      change 1 + y * (q ^ 2) ^ N = 1 + y * q ^ (2 * N)
      rw [show (q ^ 2) ^ N = q ^ (2 * N) by rw [← pow_mul]]
  have hnum :
      Tendsto (fun _ : ℕ => (1 + y : ℂ))
        atTop (𝓝 (1 + y)) :=
    tendsto_const_nhds
  have hratio :
      Tendsto
        (fun N : ℕ => (1 + y) / (1 + y * q ^ (2 * N)))
        atTop (𝓝 (1 + y)) := by
    first | exact hnum.div hden one_ne_zero | (have hsimpa_aux := hnum.div hden one_ne_zero; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnum.div hden one_ne_zero; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using hnum.div hden one_ne_zero
  first | exact hmonomial.mul hratio | (have hsimpa_aux := hmonomial.mul hratio; simp [entry434Multiplier] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hmonomial.mul hratio; simp [entry434Multiplier] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta entry434Multiplier; simpa [entry434Multiplier] using hmonomial.mul hratio) | simpa [entry434Multiplier] using hmonomial.mul hratio

/-- The error itself tends to zero at the far end of the parameter orbit. -/
theorem telescopeDifference_parameter_tendsto_zero
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        telescopeDifference (y * (q ^ 2) ^ N) q)
      atTop (𝓝 0) := by
  have hseries := telescopeSeries_parameter_tendsto_one y q hy hq
  have hfalse := falseThetaSeries_parameter_tendsto_one y q hq
  have hone :
      Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (𝓝 1) :=
    tendsto_const_nhds
  have hfactor :
      Tendsto
        (fun N : ℕ => 1 + y * (q ^ 2) ^ N)
        atTop (𝓝 1) := by
    simpa using hone.add
      (RNotes.PartII.Chapter01.Entry_1_6_2.parameter_tendsto_zero y q hq)
  simpa [telescopeDifference] using
    hseries.sub (hfactor.mul hfalse)

/-- This is the actual iterated remainder; it converges to zero. -/
theorem telescopeDifference_tail_tendsto_zero
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ =>
        entry434Multiplier y q N *
          telescopeDifference (y * (q ^ 2) ^ N) q)
      atTop (𝓝 0) := by
  simpa using
    (entry434Multiplier_tendsto_zero y q hq).mul
      (telescopeDifference_parameter_tendsto_zero y q hy hq)

/-- The normalized telescope series is exactly the false-theta solution. -/
theorem telescopeIdentity
    (y q : ℂ) (hy : ‖y‖ < 1) (hq : ‖q‖ < 1) :
    telescopeSeries y q =
      (1 + y) * falseThetaSeries y q := by
  have hrightZero :=
    telescopeDifference_tail_tendsto_zero y q hy hq
  have hconstant :
      Tendsto (fun _ : ℕ => telescopeDifference y q)
        atTop (𝓝 (telescopeDifference y q)) :=
    tendsto_const_nhds
  have hconstantZero :
      Tendsto (fun _ : ℕ => telescopeDifference y q)
        atTop (𝓝 0) := by
    apply hrightZero.congr'
    exact Eventually.of_forall fun N =>
      (telescopeDifference_iterate y q hy hq N).symm
  have hzero : telescopeDifference y q = 0 :=
    tendsto_nhds_unique hconstant hconstantZero
  simpa [telescopeDifference, sub_eq_zero] using hzero

/-! ## Identification with the printed Entry-4.3.4 series -/

/-- At `y=a*q`, the normalized summand is `(1+a*q)` times the displayed
left summand. -/
private theorem telescopeTerm_eq_one_add_mul_leftTerm434
    (a q : ℂ) (h : sourceDomain a q) (n : ℕ) :
    telescopeTerm (a * q) q n =
      (1 + a * q) * leftTerm a q n := by
  have hfactor := one_add_aq_ne_zero a q h
  have htail0 :=
    telescope_denominator_ne_zero (a * q) q h.2 h.1 n
  have htail :
      Upstream.finiteQPoch (-a * q ^ 2) q (2 * n) ≠ 0 := by
    convert htail0 using 1 <;> (try rfl) <;> ring
  unfold telescopeTerm leftTerm
  rw [denominator_split a q n]
  have hpower : (a * q) ^ n = a ^ n * q ^ n := by
    rw [mul_pow]
  rw [hpower]
  have hparameter : -(a * q) * q = -a * q ^ 2 := by
    ring
  rw [hparameter]
  have hprod : (1 + a * q) * Upstream.finiteQPoch
      (-a * q ^ 2) q (2 * n) ≠ 0 :=
    mul_ne_zero hfactor htail
  have hsum : a * q * Upstream.finiteQPoch
      (-a * q ^ 2) q (2 * n) +
      Upstream.finiteQPoch (-a * q ^ 2) q (2 * n) ≠ 0 := by
    convert hprod using 1 <;> (try rfl) <;> ring
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
  have hfactor' : 1 + q * a ≠ 0 := by
    convert hfactor using 1 <;> (try rfl) <;> ring
  have htail' :
      Upstream.finiteQPoch (-(q ^ 2 * a)) q (2 * n) ≠ 0 := by
    convert htail using 1 <;> (try rfl) <;> ring
  field_simp [hfactor', htail']

/-- Series-level left normalization. -/
theorem telescopeSeries_eq_one_add_mul_leftSeries434
    (a q : ℂ) (h : sourceDomain a q) :
    telescopeSeries (a * q) q =
      (1 + a * q) * leftSeries a q := by
  rw [telescopeSeries, leftSeries, ← tsum_mul_left]
  exact tsum_congr
    (telescopeTerm_eq_one_add_mul_leftTerm434 a q h)

/-- The Entry-1.6.2 square term at parameter `-(a*q)` is exactly the printed
false-theta summand. -/
private theorem falseThetaTerm_eq_rightTerm434
    (a q : ℂ) (n : ℕ) :
    RNotes.PartII.Chapter01.Entry_1_6_2.squareTerm (-(a * q)) q n =
      rightTerm a q n := by
  unfold RNotes.PartII.Chapter01.Entry_1_6_2.squareTerm rightTerm
  have hneg : -(a * q) = (-1 : ℂ) * (a * q) := by
    ring
  have hexponent : n * (n + 1) = n ^ 2 + n := by
    ring
  rw [hneg, mul_pow, mul_pow, hexponent, pow_add]
  ring

/-- Series-level right normalization. -/
theorem falseThetaSeries_eq_rightSeries434
    (a q : ℂ) :
    falseThetaSeries (a * q) q = rightSeries a q := by
  unfold falseThetaSeries
    RNotes.PartII.Chapter01.Entry_1_6_2.squareSeries rightSeries
  exact tsum_congr (falseThetaTerm_eq_rightTerm434 a q)

/-- Source-neutral core of the printed Entry-4.3.4 identity. -/
theorem sourceIdentityCore
    (a q : ℂ) (h : sourceDomain a q) :
    statement a q := by
  have htelescope := telescopeIdentity (a * q) q h.2 h.1
  rw [telescopeSeries_eq_one_add_mul_leftSeries434 a q h,
    falseThetaSeries_eq_rightSeries434 a q] at htelescope
  have hcancel :=
    mul_left_cancel₀ (one_add_aq_ne_zero a q h) htelescope
  simpa [statement] using hcancel

end

end RNotes.PartII.Chapter04.Entry_4_3_4


