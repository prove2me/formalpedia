-- Prove2me | Definitions.hex_e9.hex_ec.Def_RNotes_PartII_Chapter03_Entry_3_5_3
-- name    : RNotes_PartII_Chapter03_Entry_3_5_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:39:05.134542+00:00
-- url     : https://prove2.me/theorems/e9ece2bc-6303-555b-bfac-d3a3fd14c38a
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_5_3
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_5_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 74 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_5_3 of the rnote repository at ff7e780a.

import Definitions.hex_41.hex_bd.Def_RNotes_PartII_Chapter01_RogersFineReciprocalEndpoint
import Definitions.hex_b1.hex_fd.Def_RNotes_PartII_Chapter03_Entry_3_5_2

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.5.3

Entry 3.5.3 (pp. 69--71), equations (3.5.5)--(3.5.12), gives two
companion series evaluations.  The proof first takes two reciprocal-parameter
endpoints of Rogers--Fine, then forms their sum and difference; the difference
is evaluated by the quintuple product identity.
-/

namespace RNotes.PartII.Chapter03.Entry_3_5_3

open RNotes
open scoped Topology

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

def firstSourceExponent (n : ℕ) : ℕ :=
  4 * n + 5 * Chapter01.Entry_1_6_1.backwardTriangular n

def secondSourceExponent (n : ℕ) : ℕ :=
  1 + 6 * n + 5 * Chapter01.Entry_1_6_1.backwardTriangular n

def firstTransformedExponent (n : ℕ) : ℕ :=
  11 * n + 15 * Chapter01.Entry_1_6_1.backwardTriangular n

def secondTransformedExponent (n : ℕ) : ℕ :=
  1 + 14 * n + 15 * Chapter01.Entry_1_6_1.backwardTriangular n

noncomputable def firstSourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ firstSourceExponent n /
    Upstream.finiteQPoch (-(q ^ 2)) (q ^ 5) (n + 1)

noncomputable def firstSourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, firstSourceTerm q n

noncomputable def secondSourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ secondSourceExponent n /
    Upstream.finiteQPoch (-(q ^ 3)) (q ^ 5) (n + 1)

noncomputable def secondSourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, secondSourceTerm q n

noncomputable def firstTransformedTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ firstTransformedExponent n * (1 - q ^ (5 * n + 2))

noncomputable def firstTransformedSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, firstTransformedTerm q n

noncomputable def secondTransformedTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ secondTransformedExponent n * (1 - q ^ (5 * n + 3))

noncomputable def secondTransformedSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, secondTransformedTerm q n

theorem norm_q_pow_lt_one (q : ℂ) (hq : chapterDomain q)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

theorem one_add_pow_ne_zero (q : ℂ) (hq : chapterDomain q)
    (k : ℕ) (hk : k ≠ 0) : 1 + q ^ k ≠ 0 := by
  intro hzero
  have heq : q ^ k = -1 := eq_neg_of_add_eq_zero_right hzero
  have hnorm := norm_q_pow_lt_one q hq k hk
  rw [heq, norm_neg, norm_one] at hnorm
  exact (lt_irrefl 1) hnorm

theorem denominatorAdmissible
    (q : ℂ) (hq : chapterDomain q) (k : ℕ) (hk : k ≠ 0) :
    Chapter01.RogersFine.DenominatorAdmissible
      (-(q ^ k)) (q ^ 5) := by
  intro n
  apply finiteQPoch_ne_zero_of_norm_lt_one
  · simpa using norm_q_pow_lt_one q hq k hk
  · exact norm_q_pow_lt_one q hq 5 (by norm_num)

theorem finitePoch_succ_shift
    (q : ℂ) (k : ℕ) (n : ℕ) :
    Upstream.finiteQPoch (-(q ^ k)) (q ^ 5) (n + 1) =
      (1 + q ^ k) *
        Upstream.finiteQPoch (-(q ^ (k + 5))) (q ^ 5) n := by
  have hshift := finiteQPoch_parameter_shift (-(q ^ k)) (q ^ 5) n
  rw [Upstream.finiteQPoch_succ]
  calc
    Upstream.finiteQPoch (-(q ^ k)) (q ^ 5) n *
          (1 - -(q ^ k) * (q ^ 5) ^ n) =
        (1 - -(q ^ k) * (q ^ 5) ^ n) *
          Upstream.finiteQPoch (-(q ^ k)) (q ^ 5) n := by ring
    _ = (1 - -(q ^ k)) *
          Upstream.finiteQPoch (-(q ^ k) * q ^ 5) (q ^ 5) n :=
      hshift.symm
    _ = (1 + q ^ k) *
          Upstream.finiteQPoch (-(q ^ (k + 5))) (q ^ 5) n := by
      rw [show -(q ^ k) * q ^ 5 = -(q ^ (k + 5)) by rw [pow_add]; ring]
      ring

theorem firstSourceTerm_eq_endpointLeft
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    firstSourceTerm q n =
      (1 + q ^ 2)⁻¹ * Chapter01.RogersFineReciprocalEndpoint.leftTerm
        (q ^ 4) (-(q ^ 7)) (q ^ 5) 0 n := by
  have h1 := one_add_pow_ne_zero q hq 2 (by norm_num)
  have hden := denominatorAdmissible q hq 7 (by norm_num) n
  have hshift := finitePoch_succ_shift q 2 n
  rw [firstSourceTerm, Chapter01.RogersFineReciprocalEndpoint.leftTerm,
    Chapter01.Entry_1_6_1.affinePochhammer_zero]
  rw [hshift]
  field_simp [h1, hden]
  rw [firstSourceExponent, pow_add, pow_mul, pow_mul]

theorem secondSourceTerm_eq_endpointLeft
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    secondSourceTerm q n =
      q * (1 + q ^ 3)⁻¹ * Chapter01.RogersFineReciprocalEndpoint.leftTerm
        (q ^ 6) (-(q ^ 8)) (q ^ 5) 0 n := by
  have h1 := one_add_pow_ne_zero q hq 3 (by norm_num)
  have hden := denominatorAdmissible q hq 8 (by norm_num) n
  have hshift := finitePoch_succ_shift q 3 n
  rw [secondSourceTerm, Chapter01.RogersFineReciprocalEndpoint.leftTerm,
    Chapter01.Entry_1_6_1.affinePochhammer_zero]
  rw [hshift]
  field_simp [h1, hden]
  rw [secondSourceExponent, pow_add, pow_add, pow_mul, pow_mul]
  ring

theorem finitePoch_shift_cancellation
    (q : ℂ) (k : ℕ) (n : ℕ) :
    (1 + q ^ k) *
        Upstream.finiteQPoch (-(q ^ (k + 5))) (q ^ 5) n =
      (1 + q ^ (5 * n + k)) *
        Upstream.finiteQPoch (-(q ^ k)) (q ^ 5) n := by
  have hshift := finiteQPoch_parameter_shift (-(q ^ k)) (q ^ 5) n
  rw [show -(q ^ k) * q ^ 5 = -(q ^ (k + 5)) by
    rw [pow_add]
    ring] at hshift
  calc
    (1 + q ^ k) *
          Upstream.finiteQPoch (-(q ^ (k + 5))) (q ^ 5) n =
        (1 - -(q ^ k)) *
          Upstream.finiteQPoch (-(q ^ (k + 5))) (q ^ 5) n := by ring
    _ = (1 - -(q ^ k) * (q ^ 5) ^ n) *
          Upstream.finiteQPoch (-(q ^ k)) (q ^ 5) n := hshift
    _ = (1 + q ^ (5 * n + k)) *
          Upstream.finiteQPoch (-(q ^ k)) (q ^ 5) n := by
      have hpower : q ^ k * (q ^ 5) ^ n = q ^ (5 * n + k) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      rw [show -(q ^ k) * (q ^ 5) ^ n = -(q ^ (5 * n + k)) by
        rw [neg_mul, hpower]]
      ring

theorem two_mul_backwardTriangular (n : ℕ) :
    2 * Chapter01.Entry_1_6_1.backwardTriangular n = n * (n - 1) := by
  cases n with
  | zero => simp [Chapter01.Entry_1_6_1.backwardTriangular]
  | succ n =>
      simpa [Chapter01.Entry_1_6_1.backwardTriangular,
        RNotesQseries.triangular, Nat.mul_comm] using
        RNotesQseries.two_mul_triangular n

theorem firstEndpointRight_scaled_eq_transformed
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (n : ℕ) :
    (1 + q ^ 2)⁻¹ *
        Chapter01.RogersFineReciprocalEndpoint.rightTerm
          (q ^ 4) (-(q ^ 7)) (q ^ 5) 0 n =
      firstTransformedTerm q n := by
  have h1 := one_add_pow_ne_zero q hq 2 (by norm_num)
  have hden2 := denominatorAdmissible q hq 2 (by norm_num) n
  have hden7 := denominatorAdmissible q hq 7 (by norm_num) n
  have hb0 : -(q ^ 7) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 7 hq0)
  have hratio : q ^ 4 * q ^ 5 / -(q ^ 7) = -(q ^ 2) := by
    field_simp [hq0]
  have hshift := finitePoch_shift_cancellation q 2 n
  have hsign : (-1 : ℂ) ^ n * (-(q ^ 7)) ^ n = (q ^ 7) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have hlinear : (q ^ 4) ^ n * (q ^ 7) ^ n = (q ^ 11) ^ n := by
    rw [← mul_pow]
    congr 1
    rw [← pow_add]
  have hquadratic :
      (q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n *
          (q ^ 5) ^ (n * (n - 1)) =
        (q ^ 15) ^ Chapter01.Entry_1_6_1.backwardTriangular n := by
    rw [← two_mul_backwardTriangular n, pow_mul, ← mul_pow]
    congr 1
    ring
  have h15 : q ^ (15 * Chapter01.Entry_1_6_1.backwardTriangular n) =
      (q ^ 15) ^ Chapter01.Entry_1_6_1.backwardTriangular n := by
    rw [pow_mul]
  have hmono :
      (-1 : ℂ) ^ n * (q ^ 4) ^ n *
          (q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n *
          (-(q ^ 7)) ^ n * (q ^ 5) ^ (n * (n - 1)) =
        q ^ firstTransformedExponent n := by
    rw [firstTransformedExponent, pow_add, pow_mul, pow_mul]
    calc
      _ = ((-1 : ℂ) ^ n * (-(q ^ 7)) ^ n) *
            ((q ^ 4) ^ n) *
            ((q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n *
              (q ^ 5) ^ (n * (n - 1))) := by ring
      _ = _ := by rw [hsign, ← hlinear, hquadratic, h15]; ring
  have hcore :
      ((-1 : ℂ) ^ n * (q ^ 4) ^ n *
          (q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n) *
          ((-(q ^ 7)) ^ n *
            Upstream.finiteQPoch (-(q ^ 2)) (q ^ 5) n) *
          (q ^ 5) ^ (n * (n - 1)) =
        q ^ firstTransformedExponent n *
          Upstream.finiteQPoch (-(q ^ 2)) (q ^ 5) n := by
    calc
      _ = ((-1 : ℂ) ^ n * (q ^ 4) ^ n *
            (q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n *
            (-(q ^ 7)) ^ n * (q ^ 5) ^ (n * (n - 1))) *
          Upstream.finiteQPoch (-(q ^ 2)) (q ^ 5) n := by ring
      _ = _ := by rw [hmono]
  have hfactor : q ^ 4 * (q ^ 5) ^ (2 * n) = q ^ (10 * n + 4) := by
    rw [pow_mul, pow_add, pow_mul]
    have hbase : (q ^ 5) ^ 2 = q ^ 10 := by rw [← pow_mul]
    rw [hbase]
    ring
  rw [Chapter01.RogersFineReciprocalEndpoint.rightTerm,
    Chapter01.Entry_1_6_1.affinePochhammer_zero,
    Chapter01.Entry_1_6_1.affinePochhammer_eq_scaled
      (-(q ^ 7)) (q ^ 4 * q ^ 5) (q ^ 5) n hb0,
    hratio, hcore, hfactor]
  rw [firstTransformedTerm]
  field_simp [h1, hden2, hden7]
  simp only [mul_zero, Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter,
    mul_one]
  rw [show q ^ (10 * n + 4) = (q ^ (5 * n + 2)) ^ 2 by
    rw [pow_two, ← pow_add]
    congr 1
    omega]
  rw [hshift]
  ring

theorem secondEndpointRight_scaled_eq_transformed
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (n : ℕ) :
    q * (1 + q ^ 3)⁻¹ *
        Chapter01.RogersFineReciprocalEndpoint.rightTerm
          (q ^ 6) (-(q ^ 8)) (q ^ 5) 0 n =
      secondTransformedTerm q n := by
  have h1 := one_add_pow_ne_zero q hq 3 (by norm_num)
  have hden3 := denominatorAdmissible q hq 3 (by norm_num) n
  have hden8 := denominatorAdmissible q hq 8 (by norm_num) n
  have hb0 : -(q ^ 8) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 8 hq0)
  have hratio : q ^ 6 * q ^ 5 / -(q ^ 8) = -(q ^ 3) := by
    field_simp [hq0]
  have hshift := finitePoch_shift_cancellation q 3 n
  have hsign : (-1 : ℂ) ^ n * (-(q ^ 8)) ^ n = (q ^ 8) ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have hlinear : (q ^ 6) ^ n * (q ^ 8) ^ n = (q ^ 14) ^ n := by
    rw [← mul_pow]
    congr 1
    rw [← pow_add]
  have hquadratic :
      (q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n *
          (q ^ 5) ^ (n * (n - 1)) =
        (q ^ 15) ^ Chapter01.Entry_1_6_1.backwardTriangular n := by
    rw [← two_mul_backwardTriangular n, pow_mul, ← mul_pow]
    congr 1
    ring
  have h15 : q ^ (15 * Chapter01.Entry_1_6_1.backwardTriangular n) =
      (q ^ 15) ^ Chapter01.Entry_1_6_1.backwardTriangular n := by
    rw [pow_mul]
  have hmono :
      (-1 : ℂ) ^ n * (q ^ 6) ^ n *
          (q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n *
          (-(q ^ 8)) ^ n * (q ^ 5) ^ (n * (n - 1)) =
        q ^ (14 * n +
          15 * Chapter01.Entry_1_6_1.backwardTriangular n) := by
    rw [pow_add, pow_mul, pow_mul]
    calc
      _ = ((-1 : ℂ) ^ n * (-(q ^ 8)) ^ n) *
            ((q ^ 6) ^ n) *
            ((q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n *
              (q ^ 5) ^ (n * (n - 1))) := by ring
      _ = _ := by rw [hsign, ← hlinear, hquadratic, h15]; ring
  have hcore :
      ((-1 : ℂ) ^ n * (q ^ 6) ^ n *
          (q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n) *
          ((-(q ^ 8)) ^ n *
            Upstream.finiteQPoch (-(q ^ 3)) (q ^ 5) n) *
          (q ^ 5) ^ (n * (n - 1)) =
        q ^ (14 * n +
          15 * Chapter01.Entry_1_6_1.backwardTriangular n) *
          Upstream.finiteQPoch (-(q ^ 3)) (q ^ 5) n := by
    calc
      _ = ((-1 : ℂ) ^ n * (q ^ 6) ^ n *
            (q ^ 5) ^ Chapter01.Entry_1_6_1.backwardTriangular n *
            (-(q ^ 8)) ^ n * (q ^ 5) ^ (n * (n - 1))) *
          Upstream.finiteQPoch (-(q ^ 3)) (q ^ 5) n := by ring
      _ = _ := by rw [hmono]
  have hfactor : q ^ 6 * (q ^ 5) ^ (2 * n) = q ^ (10 * n + 6) := by
    rw [pow_mul, pow_add, pow_mul]
    have hbase : (q ^ 5) ^ 2 = q ^ 10 := by rw [← pow_mul]
    rw [hbase]
    ring
  rw [Chapter01.RogersFineReciprocalEndpoint.rightTerm,
    Chapter01.Entry_1_6_1.affinePochhammer_zero,
    Chapter01.Entry_1_6_1.affinePochhammer_eq_scaled
      (-(q ^ 8)) (q ^ 6 * q ^ 5) (q ^ 5) n hb0,
    hratio, hcore, hfactor]
  rw [secondTransformedTerm]
  field_simp [h1, hden3, hden8]
  simp only [mul_zero, Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter,
    mul_one]
  rw [show q ^ (10 * n + 6) = (q ^ (5 * n + 3)) ^ 2 by
    rw [pow_two, ← pow_add]
    congr 1
    omega]
  rw [hshift]
  rw [secondTransformedExponent, pow_add, pow_add, pow_mul, pow_mul]
  ring

/-! ## The two Rogers--Fine endpoints, equations (3.5.9)--(3.5.10) -/

theorem firstSourceSeries_eq_transformed
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    firstSourceSeries q = firstTransformedSeries q := by
  have hQ := norm_q_pow_lt_one q hq 5 (by norm_num)
  have hc := norm_q_pow_lt_one q hq 4 (by norm_num)
  have hQ0 : q ^ 5 ≠ 0 := pow_ne_zero 5 hq0
  have hb := denominatorAdmissible q hq 7 (by norm_num)
  have hend := Chapter01.RogersFineReciprocalEndpoint.endpointIdentity
    (q ^ 4) (-(q ^ 7)) (q ^ 5) hQ hQ0 hc hb
  rw [firstSourceSeries, firstTransformedSeries]
  calc
    (∑' n : ℕ, firstSourceTerm q n) =
        ∑' n : ℕ, (1 + q ^ 2)⁻¹ *
          Chapter01.RogersFineReciprocalEndpoint.leftTerm
            (q ^ 4) (-(q ^ 7)) (q ^ 5) 0 n :=
      tsum_congr (firstSourceTerm_eq_endpointLeft q hq)
    _ = (1 + q ^ 2)⁻¹ *
        Chapter01.RogersFineReciprocalEndpoint.leftSeries
          (q ^ 4) (-(q ^ 7)) (q ^ 5) 0 := by
      rw [Chapter01.RogersFineReciprocalEndpoint.leftSeries, tsum_mul_left]
    _ = (1 + q ^ 2)⁻¹ *
        Chapter01.RogersFineReciprocalEndpoint.rightSeries
          (q ^ 4) (-(q ^ 7)) (q ^ 5) 0 := by rw [hend]
    _ = ∑' n : ℕ, (1 + q ^ 2)⁻¹ *
          Chapter01.RogersFineReciprocalEndpoint.rightTerm
            (q ^ 4) (-(q ^ 7)) (q ^ 5) 0 n := by
      rw [Chapter01.RogersFineReciprocalEndpoint.rightSeries, tsum_mul_left]
    _ = ∑' n : ℕ, firstTransformedTerm q n :=
      tsum_congr (firstEndpointRight_scaled_eq_transformed q hq hq0)

theorem secondSourceSeries_eq_transformed
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    secondSourceSeries q = secondTransformedSeries q := by
  have hQ := norm_q_pow_lt_one q hq 5 (by norm_num)
  have hc := norm_q_pow_lt_one q hq 6 (by norm_num)
  have hQ0 : q ^ 5 ≠ 0 := pow_ne_zero 5 hq0
  have hb := denominatorAdmissible q hq 8 (by norm_num)
  have hend := Chapter01.RogersFineReciprocalEndpoint.endpointIdentity
    (q ^ 6) (-(q ^ 8)) (q ^ 5) hQ hQ0 hc hb
  rw [secondSourceSeries, secondTransformedSeries]
  calc
    (∑' n : ℕ, secondSourceTerm q n) =
        ∑' n : ℕ, q * (1 + q ^ 3)⁻¹ *
          Chapter01.RogersFineReciprocalEndpoint.leftTerm
            (q ^ 6) (-(q ^ 8)) (q ^ 5) 0 n :=
      tsum_congr (secondSourceTerm_eq_endpointLeft q hq)
    _ = q * (1 + q ^ 3)⁻¹ *
        Chapter01.RogersFineReciprocalEndpoint.leftSeries
          (q ^ 6) (-(q ^ 8)) (q ^ 5) 0 := by
      rw [Chapter01.RogersFineReciprocalEndpoint.leftSeries, tsum_mul_left]
    _ = q * (1 + q ^ 3)⁻¹ *
        Chapter01.RogersFineReciprocalEndpoint.rightSeries
          (q ^ 6) (-(q ^ 8)) (q ^ 5) 0 := by rw [hend]
    _ = ∑' n : ℕ, q * (1 + q ^ 3)⁻¹ *
          Chapter01.RogersFineReciprocalEndpoint.rightTerm
            (q ^ 6) (-(q ^ 8)) (q ^ 5) 0 n := by
      rw [Chapter01.RogersFineReciprocalEndpoint.rightSeries, tsum_mul_left]
    _ = ∑' n : ℕ, secondTransformedTerm q n :=
      tsum_congr (secondEndpointRight_scaled_eq_transformed q hq hq0)

/-! ## Absolute convergence and the elementary sum, equation (3.5.7) -/

noncomputable def firstBalancedTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ firstTransformedExponent n * (1 - q ^ (8 * n + 4))

noncomputable def firstBalancedSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, firstBalancedTerm q n

noncomputable def secondBalancedTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ secondTransformedExponent n * (1 - q ^ (2 * n + 1))

noncomputable def secondBalancedSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, secondBalancedTerm q n

theorem quadraticWeighted_summable
    (q : ℂ) (hq : chapterDomain q) (e r : ℕ → ℕ)
    (he : ∀ n : ℕ, n * (n - 1) ≤ e n) :
    Summable (fun n : ℕ => q ^ e n * (1 - q ^ r n)) := by
  have hmajor : Summable (fun n : ℕ =>
      2 * ((1 : ℝ) ^ n * ‖q ^ (n * (n - 1))‖)) :=
    (Chapter01.RogersFine.summable_pow_mul_backwardQuadratic
      1 q (by norm_num) hq).mul_left 2
  apply hmajor.of_norm_bounded
  intro n
  have hqpow : ‖q ^ r n‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hfactor : ‖1 - q ^ r n‖ ≤ 2 := by
    calc
      _ ≤ ‖(1 : ℂ)‖ + ‖q ^ r n‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_one]
        linarith
      _ = 2 := by norm_num
  have hpower : ‖q ^ e n‖ ≤ ‖q ^ (n * (n - 1))‖ := by
    rw [norm_pow, norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (he n)
  rw [norm_mul]
  calc
    ‖q ^ e n‖ * ‖1 - q ^ r n‖ ≤
        ‖q ^ (n * (n - 1))‖ * 2 :=
      mul_le_mul hpower hfactor (norm_nonneg _) (norm_nonneg _)
    _ = 2 * ((1 : ℝ) ^ n * ‖q ^ (n * (n - 1))‖) := by ring

theorem firstTransformedExponent_quadratic_le (n : ℕ) :
    n * (n - 1) ≤ firstTransformedExponent n := by
  have hback := two_mul_backwardTriangular n
  rw [firstTransformedExponent]
  omega

theorem secondTransformedExponent_quadratic_le (n : ℕ) :
    n * (n - 1) ≤ secondTransformedExponent n := by
  have hback := two_mul_backwardTriangular n
  rw [secondTransformedExponent]
  omega

theorem firstTransformedTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (firstTransformedTerm q) := by
  first | exact quadraticWeighted_summable q hq firstTransformedExponent (fun n => 5 * n + 2) firstTransformedExponent_quadratic_le
        | (have hsimpa_aux := quadraticWeighted_summable q hq firstTransformedExponent (fun n => 5 * n + 2) firstTransformedExponent_quadratic_le; simp [firstTransformedTerm] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := quadraticWeighted_summable q hq firstTransformedExponent (fun n => 5 * n + 2) firstTransformedExponent_quadratic_le; simp [firstTransformedTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta firstTransformedTerm; simpa [firstTransformedTerm] using quadraticWeighted_summable q hq firstTransformedExponent (fun n => 5 * n + 2) firstTransformedExponent_quadratic_le)
        | simpa [firstTransformedTerm] using quadraticWeighted_summable q hq firstTransformedExponent (fun n => 5 * n + 2) firstTransformedExponent_quadratic_le

theorem secondTransformedTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (secondTransformedTerm q) := by
  first | exact quadraticWeighted_summable q hq secondTransformedExponent (fun n => 5 * n + 3) secondTransformedExponent_quadratic_le
        | (have hsimpa_aux := quadraticWeighted_summable q hq secondTransformedExponent (fun n => 5 * n + 3) secondTransformedExponent_quadratic_le; simp [secondTransformedTerm] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := quadraticWeighted_summable q hq secondTransformedExponent (fun n => 5 * n + 3) secondTransformedExponent_quadratic_le; simp [secondTransformedTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta secondTransformedTerm; simpa [secondTransformedTerm] using quadraticWeighted_summable q hq secondTransformedExponent (fun n => 5 * n + 3) secondTransformedExponent_quadratic_le)
        | simpa [secondTransformedTerm] using quadraticWeighted_summable q hq secondTransformedExponent (fun n => 5 * n + 3) secondTransformedExponent_quadratic_le

theorem firstBalancedTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (firstBalancedTerm q) := by
  first | exact quadraticWeighted_summable q hq firstTransformedExponent (fun n => 8 * n + 4) firstTransformedExponent_quadratic_le
        | (have hsimpa_aux := quadraticWeighted_summable q hq firstTransformedExponent (fun n => 8 * n + 4) firstTransformedExponent_quadratic_le; simp [firstBalancedTerm] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := quadraticWeighted_summable q hq firstTransformedExponent (fun n => 8 * n + 4) firstTransformedExponent_quadratic_le; simp [firstBalancedTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta firstBalancedTerm; simpa [firstBalancedTerm] using quadraticWeighted_summable q hq firstTransformedExponent (fun n => 8 * n + 4) firstTransformedExponent_quadratic_le)
        | simpa [firstBalancedTerm] using quadraticWeighted_summable q hq firstTransformedExponent (fun n => 8 * n + 4) firstTransformedExponent_quadratic_le

theorem secondBalancedTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (secondBalancedTerm q) := by
  first | exact quadraticWeighted_summable q hq secondTransformedExponent (fun n => 2 * n + 1) secondTransformedExponent_quadratic_le
        | (have hsimpa_aux := quadraticWeighted_summable q hq secondTransformedExponent (fun n => 2 * n + 1) secondTransformedExponent_quadratic_le; simp [secondBalancedTerm] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := quadraticWeighted_summable q hq secondTransformedExponent (fun n => 2 * n + 1) secondTransformedExponent_quadratic_le; simp [secondBalancedTerm] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta secondBalancedTerm; simpa [secondBalancedTerm] using quadraticWeighted_summable q hq secondTransformedExponent (fun n => 2 * n + 1) secondTransformedExponent_quadratic_le)
        | simpa [secondBalancedTerm] using quadraticWeighted_summable q hq secondTransformedExponent (fun n => 2 * n + 1) secondTransformedExponent_quadratic_le

theorem transformed_sum_term (q : ℂ) (n : ℕ) :
    firstTransformedTerm q n + secondTransformedTerm q n =
      firstBalancedTerm q n + secondBalancedTerm q n := by
  have hcross₁ :
      firstTransformedExponent n + (5 * n + 2) =
        secondTransformedExponent n + (2 * n + 1) := by
    rw [firstTransformedExponent, secondTransformedExponent]
    omega
  have hcross₂ :
      secondTransformedExponent n + (5 * n + 3) =
        firstTransformedExponent n + (8 * n + 4) := by
    rw [firstTransformedExponent, secondTransformedExponent]
    omega
  have hp₁ :
      q ^ firstTransformedExponent n * q ^ (5 * n + 2) =
        q ^ secondTransformedExponent n * q ^ (2 * n + 1) := by
    rw [← pow_add, ← pow_add, hcross₁]
  have hp₂ :
      q ^ secondTransformedExponent n * q ^ (5 * n + 3) =
        q ^ firstTransformedExponent n * q ^ (8 * n + 4) := by
    rw [← pow_add, ← pow_add, hcross₂]
  rw [firstTransformedTerm, secondTransformedTerm,
    firstBalancedTerm, secondBalancedTerm]
  rw [mul_sub, mul_sub, mul_sub, mul_sub, hp₁, hp₂]
  ring

theorem transformed_sum
    (q : ℂ) (hq : chapterDomain q) :
    firstTransformedSeries q + secondTransformedSeries q =
      firstBalancedSeries q + secondBalancedSeries q := by
  rw [firstTransformedSeries, secondTransformedSeries,
    firstBalancedSeries, secondBalancedSeries,
    ← (firstTransformedTerm_summable q hq).tsum_add
      (secondTransformedTerm_summable q hq),
    ← (firstBalancedTerm_summable q hq).tsum_add
      (secondBalancedTerm_summable q hq)]
  exact tsum_congr (transformed_sum_term q)

/-! ## The bilateral difference and the quintuple specialization -/

noncomputable def bilateralDifferenceTerm (q : ℂ) : ℤ → ℂ :=
  Int.rec (firstTransformedTerm q) (fun n => -secondTransformedTerm q n)

noncomputable def bilateralDifferenceSeries (q : ℂ) : ℂ :=
  ∑' n : ℤ, bilateralDifferenceTerm q n

theorem choose_two_eq_backwardTriangular (n : ℕ) :
    Nat.choose n 2 = Chapter01.Entry_1_6_1.backwardTriangular n := by
  rw [Nat.choose_two_right]
  rfl

theorem bilateralDifferenceTerm_ofNat
    (q : ℂ) (n : ℕ) :
    bilateralDifferenceTerm q (n : ℤ) = firstTransformedTerm q n :=
  rfl

theorem bilateralDifferenceTerm_negSucc
    (q : ℂ) (n : ℕ) :
    bilateralDifferenceTerm q (Int.negSucc n) = -secondTransformedTerm q n :=
  rfl

theorem thetaDifference_ofNat
    (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    ramanujanThetaTerm (q ^ 11) (q ^ 4) (n : ℤ) -
        q ^ 2 * ramanujanThetaTerm (q ^ 16) q⁻¹ (n : ℤ) =
      firstTransformedTerm q n := by
  have hab₁ : q ^ 11 * q ^ 4 = q ^ 15 := by ring
  have hab₂ : q ^ 16 * q⁻¹ = q ^ 15 := by
    field_simp [hq0]
  rw [ramanujanThetaTerm_natCast, ramanujanThetaTerm_natCast,
    thetaNatTerm, thetaNatTerm, hab₁, hab₂,
    choose_two_eq_backwardTriangular, firstTransformedTerm,
    firstTransformedExponent, pow_add, pow_mul, pow_mul]
  rw [show q ^ (5 * n + 2) = (q ^ 5) ^ n * q ^ 2 by
    rw [← pow_mul, ← pow_add]]
  ring

theorem thetaDifference_negSucc
    (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    ramanujanThetaTerm (q ^ 11) (q ^ 4) (Int.negSucc n) -
        q ^ 2 * ramanujanThetaTerm (q ^ 16) q⁻¹ (Int.negSucc n) =
      -secondTransformedTerm q n := by
  have hab₁ : q ^ 11 * q ^ 4 = q ^ 15 := by ring
  have hab₂ : q ^ 16 * q⁻¹ = q ^ 15 := by
    field_simp [hq0]
  rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
    ramanujanThetaTerm_neg_natCast, ramanujanThetaTerm_neg_natCast,
    thetaNatTerm, thetaNatTerm, hab₁, hab₂,
    choose_two_eq_backwardTriangular]
  rw [secondTransformedTerm, secondTransformedExponent]
  have hbackSucc :
      Chapter01.Entry_1_6_1.backwardTriangular (n + 1) =
        RNotesQseries.triangular n := by
    simp [Chapter01.Entry_1_6_1.backwardTriangular,
      RNotesQseries.triangular, Nat.mul_comm]
  rw [hbackSucc, ← Chapter01.Entry_1_6_1.backwardTriangular_add]
  rw [inv_pow]
  field_simp [hq0]
  simp only [pow_add, pow_mul, pow_one]
  ring

theorem bilateralDifferenceTerm_eq_thetaDifference
    (q : ℂ) (hq0 : q ≠ 0) (n : ℤ) :
    bilateralDifferenceTerm q n =
      ramanujanThetaTerm (q ^ 11) (q ^ 4) n -
        q ^ 2 * ramanujanThetaTerm (q ^ 16) q⁻¹ n := by
  cases n with
  | ofNat n => exact (thetaDifference_ofNat q hq0 n).symm
  | negSucc n => exact (thetaDifference_negSucc q hq0 n).symm

theorem bilateralDifferenceTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (bilateralDifferenceTerm q) := by
  unfold bilateralDifferenceTerm
  apply (firstTransformedTerm_summable q hq).int_rec
  exact (secondTransformedTerm_summable q hq).neg

theorem bilateralDifferenceSeries_eq_transformedDifference
    (q : ℂ) (hq : chapterDomain q) :
    bilateralDifferenceSeries q =
      firstTransformedSeries q - secondTransformedSeries q := by
  have hfirst := firstTransformedTerm_summable q hq
  have hsecond := secondTransformedTerm_summable q hq
  unfold bilateralDifferenceSeries bilateralDifferenceTerm
  rw [
    tsum_int_rec hfirst hsecond.neg, firstTransformedSeries,
    secondTransformedSeries, tsum_neg]
  ring

theorem bilateralDifferenceSeries_eq_thetaDifference
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    bilateralDifferenceSeries q =
      ramanujanTheta (q ^ 11) (q ^ 4) -
        q ^ 2 * ramanujanTheta (q ^ 16) q⁻¹ := by
  have hq15 := norm_q_pow_lt_one q hq 15 (by norm_num)
  have htheta₁ : ThetaSummable (q ^ 11) (q ^ 4) := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [show q ^ 11 * q ^ 4 = q ^ 15 by ring]
    exact hq15
  have htheta₂ : ThetaSummable (q ^ 16) q⁻¹ := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [show q ^ 16 * q⁻¹ = q ^ 15 by field_simp [hq0]]
    exact hq15
  rw [bilateralDifferenceSeries]
  calc
    (∑' n : ℤ, bilateralDifferenceTerm q n) =
        ∑' n : ℤ, (ramanujanThetaTerm (q ^ 11) (q ^ 4) n -
          q ^ 2 * ramanujanThetaTerm (q ^ 16) q⁻¹ n) :=
      tsum_congr (bilateralDifferenceTerm_eq_thetaDifference q hq0)
    _ = (∑' n : ℤ, ramanujanThetaTerm (q ^ 11) (q ^ 4) n) -
        ∑' n : ℤ, q ^ 2 * ramanujanThetaTerm (q ^ 16) q⁻¹ n :=
      htheta₁.tsum_sub (htheta₂.mul_left (q ^ 2))
    _ = ramanujanTheta (q ^ 11) (q ^ 4) -
        q ^ 2 * ramanujanTheta (q ^ 16) q⁻¹ := by
      rw [tsum_mul_left]
      rfl

noncomputable def quintupleProduct (q : ℂ) : ℂ :=
  Upstream.quintupleTheoremProduct (q ^ 5) (q ^ 2)⁻¹

theorem bilateralDifferenceSeries_eq_quintupleSeries
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    bilateralDifferenceSeries q =
      Upstream.quintupleTheoremSeries (q ^ 5) (q ^ 2)⁻¹ := by
  let lambda : ℂ := -(q⁻¹)
  let x : ℂ := -(q ^ 2)
  have hlambda : lambda ≠ 0 := by
    dsimp [lambda]
    exact neg_ne_zero.mpr (inv_ne_zero hq0)
  have hx : x ≠ 0 := by
    dsimp [x]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hq0)
  have hbase : lambda * x ^ 3 = q ^ 5 := by
    dsimp [lambda, x]
    field_simp [hq0]
  have hparameter : -x⁻¹ = (q ^ 2)⁻¹ := by
    dsimp [x]
    field_simp [hq0]
  have hfirstA : -(lambda ^ 2 * x ^ 3) = q ^ 4 := by
    dsimp [lambda, x]
    field_simp [hq0]
  have hfirstB : -(lambda * x ^ 6) = q ^ 11 := by
    dsimp [lambda, x]
    field_simp [hq0]
  have hsecondA : -lambda = q⁻¹ := by
    dsimp [lambda]
    ring
  have hsecondB : -(lambda ^ 2 * x ^ 9) = q ^ 16 := by
    dsimp [lambda, x]
    field_simp [hq0]
  have hq5 := norm_q_pow_lt_one q hq 5 (by norm_num)
  have hsub :=
    RNotes.PartI.Chapter01.Entry_1_2_1.quintupleTheoremSeries_substitution
      lambda x hlambda hx (by
        rw [RNotes.PartI.Chapter01.Entry_1_2_1.sourceDomain, hbase]
        exact hq5)
  rw [RNotes.PartI.Chapter01.Entry_1_2_1.lhs] at hsub
  rw [hbase, hparameter, hfirstA, hfirstB, hsecondA, hsecondB] at hsub
  rw [bilateralDifferenceSeries_eq_thetaDifference q hq hq0,
    Chapter02.Entry_2_3_4.ramanujanTheta_symm (q ^ 11) (q ^ 4),
    Chapter02.Entry_2_3_4.ramanujanTheta_symm (q ^ 16) q⁻¹]
  dsimp [x] at hsub
  rw [show -(q ^ 2) * ramanujanTheta q⁻¹ (q ^ 16) =
      -(q ^ 2 * ramanujanTheta q⁻¹ (q ^ 16)) by ring] at hsub
  exact hsub.symm

theorem quintupleProduct_formula
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q =
      qPochhammerInfinity (q ^ 5) (q ^ 5) *
        qPochhammerInfinity (q ^ 3) (q ^ 5) *
        qPochhammerInfinity (q ^ 2) (q ^ 5) *
        qPochhammerInfinity q (q ^ 10) *
        qPochhammerInfinity (q ^ 9) (q ^ 10) := by
  have hq5 := norm_q_pow_lt_one q hq 5 (by norm_num)
  have hproduct := Upstream.quintupleTheoremProduct_eq_qPochhammer
    (q ^ 5) (q ^ 2)⁻¹ hq5
  have hzq : (q ^ 2)⁻¹ * q ^ 5 = q ^ 3 := by
    field_simp [hq0]
  have hzinv : ((q ^ 2)⁻¹ : ℂ)⁻¹ = q ^ 2 := by
    field_simp [hq0]
  have hzsq : ((q ^ 2)⁻¹) ^ 2 * q ^ 5 = q := by
    field_simp [hq0]
  have hzinvsq : (((q ^ 2)⁻¹ : ℂ)⁻¹) ^ 2 * q ^ 5 = q ^ 9 := by
    field_simp [hq0]
  have hbase : (q ^ 5) ^ 2 = q ^ 10 := by ring
  rw [quintupleProduct, hproduct, hzq, hzinvsq, hzinv, hzsq, hbase]

noncomputable def thetaProduct (q : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 2) (q ^ 10) *
    qPochhammerInfinity (q ^ 8) (q ^ 10) *
    qPochhammerInfinity (q ^ 10) (q ^ 10)

theorem quintupleProduct_mul_negativeEuler
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q * qPochhammerInfinity (-q) q = thetaProduct q := by
  have hq4 := norm_q_pow_lt_one q hq 4 (by norm_num)
  have hq5 := norm_q_pow_lt_one q hq 5 (by norm_num)
  have hq6 := norm_q_pow_lt_one q hq 6 (by norm_num)
  have hq10 := norm_q_pow_lt_one q hq 10 (by norm_num)
  have hsplit1 := qPochhammerInfinity_even_odd q (q ^ 5) hq5
  have hsplit4 := qPochhammerInfinity_even_odd (q ^ 4) (q ^ 5) hq5
  have hsplit1' :
      qPochhammerInfinity q (q ^ 5) =
        qPochhammerInfinity q (q ^ 10) *
          qPochhammerInfinity (q ^ 6) (q ^ 10) := by
    simpa [show (q ^ 5) ^ 2 = q ^ 10 by ring,
      show q * q ^ 5 = q ^ 6 by ring] using hsplit1
  have hsplit4' :
      qPochhammerInfinity (q ^ 4) (q ^ 5) =
        qPochhammerInfinity (q ^ 4) (q ^ 10) *
          qPochhammerInfinity (q ^ 9) (q ^ 10) := by
    simpa [show (q ^ 5) ^ 2 = q ^ 10 by ring,
      show q ^ 4 * q ^ 5 = q ^ 9 by ring] using hsplit4
  have hmod5 := Upstream.qPochhammerInfinity_self_eq_modFiveProducts q hq
  have hmod5' :
      qPochhammerInfinity q q =
        qPochhammerInfinity q (q ^ 5) *
        qPochhammerInfinity (q ^ 2) (q ^ 5) *
        qPochhammerInfinity (q ^ 3) (q ^ 5) *
        qPochhammerInfinity (q ^ 4) (q ^ 5) *
        qPochhammerInfinity (q ^ 5) (q ^ 5) := by
    simpa [Upstream.modFiveProduct_eq_qPochhammer] using hmod5
  have hEulerDecomp :
      quintupleProduct q *
          (qPochhammerInfinity (q ^ 4) (q ^ 10) *
            qPochhammerInfinity (q ^ 6) (q ^ 10)) =
        qPochhammerInfinity q q := by
    rw [quintupleProduct_formula q hq hq0]
    calc
      qPochhammerInfinity (q ^ 5) (q ^ 5) *
              qPochhammerInfinity (q ^ 3) (q ^ 5) *
              qPochhammerInfinity (q ^ 2) (q ^ 5) *
              qPochhammerInfinity q (q ^ 10) *
              qPochhammerInfinity (q ^ 9) (q ^ 10) *
            (qPochhammerInfinity (q ^ 4) (q ^ 10) *
              qPochhammerInfinity (q ^ 6) (q ^ 10)) =
          qPochhammerInfinity q (q ^ 5) *
              qPochhammerInfinity (q ^ 2) (q ^ 5) *
              qPochhammerInfinity (q ^ 3) (q ^ 5) *
              qPochhammerInfinity (q ^ 4) (q ^ 5) *
              qPochhammerInfinity (q ^ 5) (q ^ 5) := by
        rw [hsplit1', hsplit4']
        ring
      _ = qPochhammerInfinity q q := hmod5'.symm
  have heven := Entry_3_5_1.evenEulerProduct_modTen q hq
  have hEvenDecomp :
      thetaProduct q *
          (qPochhammerInfinity (q ^ 4) (q ^ 10) *
            qPochhammerInfinity (q ^ 6) (q ^ 10)) =
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by
    rw [thetaProduct]
    calc
      qPochhammerInfinity (q ^ 2) (q ^ 10) *
              qPochhammerInfinity (q ^ 8) (q ^ 10) *
              qPochhammerInfinity (q ^ 10) (q ^ 10) *
            (qPochhammerInfinity (q ^ 4) (q ^ 10) *
              qPochhammerInfinity (q ^ 6) (q ^ 10)) =
          qPochhammerInfinity (q ^ 2) (q ^ 10) *
            qPochhammerInfinity (q ^ 4) (q ^ 10) *
            qPochhammerInfinity (q ^ 6) (q ^ 10) *
            qPochhammerInfinity (q ^ 8) (q ^ 10) *
            qPochhammerInfinity (q ^ 10) (q ^ 10) := by ring
      _ = qPochhammerInfinity (q ^ 2) (q ^ 2) := heven.symm
  have hpair := qPochhammerInfinity_mul_neg q q hq
  have hcancel :
      qPochhammerInfinity (q ^ 4) (q ^ 10) *
          qPochhammerInfinity (q ^ 6) (q ^ 10) ≠ 0 :=
    mul_ne_zero
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 4) (q ^ 10) hq4 hq10)
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 6) (q ^ 10) hq6 hq10)
  apply mul_right_cancel₀ hcancel
  calc
    (quintupleProduct q * qPochhammerInfinity (-q) q) *
          (qPochhammerInfinity (q ^ 4) (q ^ 10) *
            qPochhammerInfinity (q ^ 6) (q ^ 10)) =
        (quintupleProduct q *
          (qPochhammerInfinity (q ^ 4) (q ^ 10) *
            qPochhammerInfinity (q ^ 6) (q ^ 10))) *
          qPochhammerInfinity (-q) q := by ring
    _ = qPochhammerInfinity q q * qPochhammerInfinity (-q) q := by
      rw [hEulerDecomp]
    _ = qPochhammerInfinity (q ^ 2) (q ^ 2) := hpair
    _ = thetaProduct q *
          (qPochhammerInfinity (q ^ 4) (q ^ 10) *
            qPochhammerInfinity (q ^ 6) (q ^ 10)) := hEvenDecomp.symm

theorem thetaProduct_eq_ramanujanTheta
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    thetaProduct q = ramanujanTheta (-(q ^ 2)) (-(q ^ 8)) := by
  have hq10 := norm_q_pow_lt_one q hq 10 (by norm_num)
  have htheta := ramanujanTheta_eq_thetaProduct
    (-(q ^ 2)) (-(q ^ 8))
    (neg_ne_zero.mpr (pow_ne_zero 2 hq0))
    (neg_ne_zero.mpr (pow_ne_zero 8 hq0)) (by
      rw [show -(q ^ 2) * -(q ^ 8) = q ^ 10 by ring]
      exact hq10)
  rw [ramanujanThetaProduct,
    show -(q ^ 2) * -(q ^ 8) = q ^ 10 by ring] at htheta
  simpa [thetaProduct] using htheta.symm

noncomputable def thetaQuotient (q : ℂ) : ℂ :=
  ramanujanTheta (-(q ^ 2)) (-(q ^ 8)) /
    qPochhammerInfinity (-q) q

theorem negativeEuler_ne_zero
    (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity (-q) q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa) hq

theorem quintupleProduct_eq_thetaQuotient
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q = thetaQuotient q := by
  apply (eq_div_iff (negativeEuler_ne_zero q hq)).mpr
  exact (quintupleProduct_mul_negativeEuler q hq hq0).trans
    (thetaProduct_eq_ramanujanTheta q hq hq0)

theorem transformed_difference
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    firstTransformedSeries q - secondTransformedSeries q =
      thetaQuotient q := by
  have hq5 := norm_q_pow_lt_one q hq 5 (by norm_num)
  have hquintuple := Upstream.quintupleTheorem_identity
    (q ^ 5) (q ^ 2)⁻¹ hq5 (pow_ne_zero 5 hq0)
      (inv_ne_zero (pow_ne_zero 2 hq0))
  calc
    firstTransformedSeries q - secondTransformedSeries q =
        bilateralDifferenceSeries q :=
      (bilateralDifferenceSeries_eq_transformedDifference q hq).symm
    _ = Upstream.quintupleTheoremSeries (q ^ 5) (q ^ 2)⁻¹ :=
      bilateralDifferenceSeries_eq_quintupleSeries q hq hq0
    _ = quintupleProduct q := hquintuple.symm
    _ = thetaQuotient q := quintupleProduct_eq_thetaQuotient q hq hq0

/-! ## The two companion evaluations, equations (3.5.5)--(3.5.6) -/

noncomputable def commonHalf (q : ℂ) : ℂ :=
  firstBalancedSeries q / 2 + secondBalancedSeries q / 2

noncomputable def thetaCorrection (q : ℂ) : ℂ :=
  ramanujanTheta (-(q ^ 2)) (-(q ^ 8)) /
    (2 * qPochhammerInfinity (-q) q)

noncomputable def equation355 (q : ℂ) : Prop :=
  secondSourceSeries q = commonHalf q - thetaCorrection q

noncomputable def equation356 (q : ℂ) : Prop :=
  firstSourceSeries q = commonHalf q + thetaCorrection q

noncomputable def statement (q : ℂ) : Prop :=
  equation355 q ∧ equation356 q

theorem thetaCorrection_eq_halfQuotient
    (q : ℂ) (hq : chapterDomain q) :
    thetaCorrection q = thetaQuotient q / 2 := by
  rw [thetaCorrection, thetaQuotient]
  field_simp [negativeEuler_ne_zero q hq]

theorem statement_of_nonzero
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    statement q := by
  have hfirst := firstSourceSeries_eq_transformed q hq hq0
  have hsecond := secondSourceSeries_eq_transformed q hq hq0
  have hsum :
      firstSourceSeries q + secondSourceSeries q =
        firstBalancedSeries q + secondBalancedSeries q := by
    rw [hfirst, hsecond]
    exact transformed_sum q hq
  have hdiff :
      firstSourceSeries q - secondSourceSeries q = thetaQuotient q := by
    rw [hfirst, hsecond]
    exact transformed_difference q hq hq0
  rw [statement, equation355, equation356, commonHalf,
    thetaCorrection_eq_halfQuotient q hq]
  constructor
  · calc
      secondSourceSeries q =
          ((firstSourceSeries q + secondSourceSeries q) -
            (firstSourceSeries q - secondSourceSeries q)) / 2 := by ring
      _ = (firstBalancedSeries q + secondBalancedSeries q -
            thetaQuotient q) / 2 := by rw [hsum, hdiff]
      _ = firstBalancedSeries q / 2 + secondBalancedSeries q / 2 -
            thetaQuotient q / 2 := by ring
  · calc
      firstSourceSeries q =
          ((firstSourceSeries q + secondSourceSeries q) +
            (firstSourceSeries q - secondSourceSeries q)) / 2 := by ring
      _ = (firstBalancedSeries q + secondBalancedSeries q +
            thetaQuotient q) / 2 := by rw [hsum, hdiff]
      _ = firstBalancedSeries q / 2 + secondBalancedSeries q / 2 +
            thetaQuotient q / 2 := by ring

theorem firstSourceSeries_zero : firstSourceSeries 0 = 1 := by
  rw [firstSourceSeries, tsum_eq_single 0]
  · simp [firstSourceTerm, firstSourceExponent, Upstream.finiteQPoch,
      Chapter01.Entry_1_6_1.backwardTriangular]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexp : firstSourceExponent n ≠ 0 := by
      rw [firstSourceExponent]
      omega
    simp [firstSourceTerm, zero_pow hexp]

theorem secondSourceSeries_zero : secondSourceSeries 0 = 0 := by
  rw [secondSourceSeries, ← tsum_zero]
  apply tsum_congr
  intro n
  have hexp : secondSourceExponent n ≠ 0 := by
    rw [secondSourceExponent]
    omega
  simp [secondSourceTerm, zero_pow hexp]

theorem firstBalancedSeries_zero : firstBalancedSeries 0 = 1 := by
  rw [firstBalancedSeries, tsum_eq_single 0]
  · norm_num [firstBalancedTerm, firstTransformedExponent,
      Chapter01.Entry_1_6_1.backwardTriangular]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexp : firstTransformedExponent n ≠ 0 := by
      rw [firstTransformedExponent]
      omega
    simp [firstBalancedTerm, zero_pow hexp]

theorem secondBalancedSeries_zero : secondBalancedSeries 0 = 0 := by
  rw [secondBalancedSeries, ← tsum_zero]
  apply tsum_congr
  intro n
  have hexp : secondTransformedExponent n ≠ 0 := by
    rw [secondTransformedExponent]
    omega
  simp [secondBalancedTerm, zero_pow hexp]

theorem thetaCorrection_zero : thetaCorrection 0 = 1 / 2 := by
  rw [thetaCorrection]
  simp [ramanujanTheta_right_zero,
    Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]

theorem statement_zero : statement 0 := by
  rw [statement, equation355, equation356, commonHalf,
    firstSourceSeries_zero, secondSourceSeries_zero,
    firstBalancedSeries_zero, secondBalancedSeries_zero,
    thetaCorrection_zero]
  norm_num

theorem sourceSpecializations
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    firstSourceSeries q = firstTransformedSeries q ∧
    secondSourceSeries q = secondTransformedSeries q ∧
    firstTransformedSeries q + secondTransformedSeries q =
      firstBalancedSeries q + secondBalancedSeries q ∧
    bilateralDifferenceSeries q =
      Upstream.quintupleTheoremSeries (q ^ 5) (q ^ 2)⁻¹ ∧
    quintupleProduct q = thetaQuotient q := by
  exact ⟨firstSourceSeries_eq_transformed q hq hq0,
    secondSourceSeries_eq_transformed q hq hq0,
    transformed_sum q hq,
    bilateralDifferenceSeries_eq_quintupleSeries q hq hq0,
    quintupleProduct_eq_thetaQuotient q hq hq0⟩

/-- Entry 3.5.3 on the full chapter disk, including the removable endpoint
`q=0`. -/
theorem statement_of_chapterDomain
    (q : ℂ) (hq : chapterDomain q) :
    statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_zero
  · exact statement_of_nonzero q hq hq0

end RNotes.PartII.Chapter03.Entry_3_5_3


