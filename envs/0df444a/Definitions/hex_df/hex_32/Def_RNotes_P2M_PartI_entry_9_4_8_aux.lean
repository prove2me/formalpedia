-- Prove2me | Definitions.hex_df.hex_32.Def_RNotes_P2M_PartI_entry_9_4_8_aux
-- name    : RNotes_P2M_PartI_entry_9_4_8_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T06:55:45.680691+00:00
-- url     : https://prove2.me/theorems/df32b2ed-39b0-5140-a136-ea88979033f6
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_4_8_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_4_8_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 46 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_4_8_aux of the rnote repository at 968ff9e5.

import Definitions.hex_be.hex_24.Def_RamanujanLostNotebook_PartI_ch09_ch09G
import Definitions.hex_6e.hex_1b.Def_RamanujanLostNotebook_PartI_ch09_ch09GTerm
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_ed.hex_cf.Def_RNotes_P2M_PartI_entry_9_4_3
import Definitions.hex_68.hex_66.Def_RNotes_P2M_PartI_entry_9_3_5_aux
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary lemmas for `entry_9_4_8` (odd Euler product times pentagonal false theta).

The proof follows the q-difference iteration in `t` at the single point `t = -1`:
the auxiliary functions `G` and `H` satisfy the same first-order difference
equation, so their difference satisfies a homogeneous equation whose iterate is
`(-q)^N / (-q^2;q^2)_N` times the value at `-q^(2N)`, and that prefactor
tends to zero while the value stays bounded.
-/
open scoped BigOperators Topology
namespace RamanujanLostNotebook.PartI
open RNotes
open Filter

noncomputable section

/-- `d k = q^(k^2)/(q^2;q^2)_k`. -/
def e948d (q : ℂ) (k : ℕ) : ℂ := q ^ (k * k) / qPoch (q ^ 2) (q ^ 2) k

/-- `c k = q^(2k) d k`. -/
def e948c (q : ℂ) (k : ℕ) : ℂ := q ^ (2 * k) * e948d q k

/-- `G t = ∑' k, c k * (1 - t)/(1 - t q^(2k))`. -/
def e948G (q t : ℂ) : ℂ :=
  ∑' k : ℕ, e948c q k * (1 - t) / (1 - t * q ^ (2 * k))

/-- `T t n = (-t)^n q^(2n^2+n) / ((-q^3;q^2)_n (t q^2;q^2)_n)`. -/
def e948T (q t : ℂ) (n : ℕ) : ℂ :=
  (-t) ^ n * q ^ (2 * n * n + n) /
    (qPoch (-q ^ 3) (q ^ 2) n * qPoch (t * q ^ 2) (q ^ 2) n)

/-- `H t = ( -q^3;q^2)_∞ * ∑' n, T t n`. -/
def e948H (q t : ℂ) : ℂ :=
  qPochInf (-q ^ 3) (q ^ 2) * ∑' n : ℕ, e948T q t n

/-- `W t n = T t n * (1 + q^(2n+1))`, the telescoping sequence. -/
def e948W (q t : ℂ) (n : ℕ) : ℂ := e948T q t n * (1 + q ^ (2*n+1))

/-- Monotonicity of powers of a real number in `[0,1]`. -/
lemma e948_pow_le_pow {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {m n : ℕ} (hmn : m ≤ n) :
    x ^ n ≤ x ^ m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  calc x ^ m * x ^ d ≤ x ^ m * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hx0 hx1) (pow_nonneg hx0 m)
    _ = x ^ m := by ring

/-! ## Euler's two products -/

/-- The Euler summand with base `q^2` and parameter `-q⁻¹` is `d k`. -/
lemma e948_eTerm_d (q : ℂ) (k : ℕ) :
    RNotes.PartII.Chapter07.EulerExpansion.eTerm (q ^ 2) (-q⁻¹) k = e948d q k := by
  unfold RNotes.PartII.Chapter07.EulerExpansion.eTerm e948d
  rw [e935_poch_eq]
  have hqpow : (q ^ 2) ^ (k * (k + 1) / 2) = q ^ (k * (k + 1)) := by
    rw [← pow_mul]
    congr 1
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have hneg : (-q⁻¹) ^ k = (-1 : ℂ) ^ k * (q ^ k)⁻¹ := by
    rw [neg_pow, inv_pow]
  have hnum : (-1 : ℂ) ^ k * (q ^ 2) ^ (k * (k + 1) / 2) * (-q⁻¹) ^ k =
      q ^ (k * k) := by
    rw [hqpow, hneg]
    have h2 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℂ) ^ k * q ^ (k * (k + 1)) * ((-1) ^ k * (q ^ k)⁻¹)
          = ((-1) ^ k * (-1) ^ k) * (q ^ (k * (k + 1)) * (q ^ k)⁻¹) := by ring
      _ = q ^ (k * (k + 1)) * (q ^ k)⁻¹ := by rw [h2, one_mul]
      _ = q ^ (k * k) := by
          rw [show k * (k + 1) = k * k + k by ring, pow_add]
          by_cases hq0 : q = 0
          · subst hq0
            rcases k with _ | k <;> simp
          · have hpow : q ^ k ≠ 0 := pow_ne_zero k hq0
            field_simp [hpow]
  rw [hnum]

/-- The Euler summand with base `q^2` and parameter `-q` is `c k`. -/
lemma e948_eTerm_c (q : ℂ) (k : ℕ) :
    RNotes.PartII.Chapter07.EulerExpansion.eTerm (q ^ 2) (-q) k = e948c q k := by
  unfold RNotes.PartII.Chapter07.EulerExpansion.eTerm e948c e948d
  rw [e935_poch_eq]
  have hqpow : (q ^ 2) ^ (k * (k + 1) / 2) = q ^ (k * (k + 1)) := by
    rw [← pow_mul]
    congr 1
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have hneg : (-q) ^ k = (-1 : ℂ) ^ k * q ^ k := neg_pow q k
  have hnum : (-1 : ℂ) ^ k * (q ^ 2) ^ (k * (k + 1) / 2) * (-q) ^ k =
      q ^ (2 * k) * q ^ (k * k) := by
    rw [hqpow, hneg]
    have h2 : (-1 : ℂ) ^ k * (-1) ^ k = 1 := by
      rw [← mul_pow]
      norm_num
    calc
      (-1 : ℂ) ^ k * q ^ (k * (k + 1)) * ((-1) ^ k * q ^ k)
          = ((-1) ^ k * (-1) ^ k) * (q ^ (k * (k + 1)) * q ^ k) := by ring
      _ = q ^ (k * (k + 1)) * q ^ k := by rw [h2, one_mul]
      _ = q ^ (2 * k) * q ^ (k * k) := by
          rw [← pow_add, show k * (k + 1) + k = k * k + 2 * k by ring, pow_add]
          ring
  rw [hnum, mul_div_assoc]

/-- `∑ d = (-q;q^2)_∞` (Euler with base `q^2`, parameter `-q⁻¹`). -/
lemma e948_sum_d (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, e948d q k) = qPochInf (-q) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := RNotes.PartII.Chapter07.EulerExpansion.eSeries_eq (q ^ 2) (-q⁻¹) hq2
  simp only [RNotes.PartII.Chapter07.EulerExpansion.eSeries] at h
  have harg : (-q⁻¹) * q ^ 2 = -q := by
    by_cases hq0 : q = 0
    · simp [hq0]
    · field_simp [hq0]
  rw [harg, ← e935_inf_eq] at h
  rw [← h]
  exact tsum_congr (fun k => (e948_eTerm_d q k).symm)

/-- `∑ c = (-q^3;q^2)_∞` (Euler with base `q^2`, parameter `-q`). -/
lemma e948_sum_c (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, e948c q k) = qPochInf (-q ^ 3) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := RNotes.PartII.Chapter07.EulerExpansion.eSeries_eq (q ^ 2) (-q) hq2
  simp only [RNotes.PartII.Chapter07.EulerExpansion.eSeries] at h
  have harg : (-q) * q ^ 2 = -q ^ 3 := by ring
  rw [harg, ← e935_inf_eq] at h
  rw [← h]
  exact tsum_congr (fun k => (e948_eTerm_c q k).symm)

/-! ## Summability -/

/-- `∑ c` converges absolutely. -/
lemma e948c_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (e948c q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact (RNotes.PartII.Chapter07.EulerExpansion.summable_eTerm (q ^ 2) (-q) hq2).congr
    (fun k => e948_eTerm_c q k)

/-- `∑ d` converges absolutely. -/
lemma e948d_summable (q : ℂ) (hq : ‖q‖ < 1) : Summable (e948d q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact (RNotes.PartII.Chapter07.EulerExpansion.summable_eTerm (q ^ 2) (-q⁻¹) hq2).congr
    (fun k => e948_eTerm_d q k)

/-- The summands of `G` converge absolutely when `‖t‖ ≤ 1` and `t ≠ 1`. -/
lemma e948_gterm_summable (q t : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ ≤ 1) (ht1 : t ≠ 1) :
    Summable (fun k : ℕ => e948c q k * (1 - t) / (1 - t * q ^ (2 * k))) := by
  have hc := e948c_summable q hq
  have hq2norm : ‖q‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hdenpos : 0 < 1 - ‖q‖ ^ 2 := by linarith
  let C : ℝ := 2 / (1 - ‖q‖ ^ 2)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hmajor : Summable (fun k : ℕ => C * ‖e948c q k‖) :=
    hc.norm.mul_left C
  apply hmajor.of_norm_bounded
  intro k
  rcases k with _ | k
  · have hc0 : e948c q 0 = 1 := by simp [e948c, e948d, qPoch]
    rw [hc0]
    simp only [Nat.mul_zero, pow_zero, mul_one, norm_one, one_mul]
    have htne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    rw [div_self htne, norm_one]
    dsimp [C]
    rw [le_div_iff₀ hdenpos]
    nlinarith [norm_nonneg q]
  · have hden : 1 - ‖q‖ ^ 2 ≤ ‖1 - t * q ^ (2 * (k + 1))‖ := by
      have htq : ‖t * q ^ (2 * (k + 1))‖ ≤ ‖q‖ ^ 2 := by
        rw [norm_mul, norm_pow]
        have hqpow : ‖q‖ ^ (2 * (k + 1)) ≤ ‖q‖ ^ 2 :=
          e948_pow_le_pow (norm_nonneg q) hq.le (by omega)
        calc ‖t‖ * ‖q‖ ^ (2 * (k + 1)) ≤ 1 * ‖q‖ ^ 2 := by
              exact mul_le_mul ht hqpow (pow_nonneg (norm_nonneg q) _) (by norm_num)
          _ = ‖q‖ ^ 2 := by ring
      have h := norm_sub_norm_le (1 : ℂ) (t * q ^ (2 * (k + 1)))
      simp only [norm_one] at h
      linarith
    have hnum : ‖1 - t‖ ≤ 2 := by
      have h := norm_sub_le (1 : ℂ) t
      simp only [norm_one] at h
      linarith
    have hdenpos' : 0 < ‖1 - t * q ^ (2 * (k + 1))‖ := lt_of_lt_of_le hdenpos hden
    have hratio : ‖1 - t‖ / ‖1 - t * q ^ (2 * (k + 1))‖ ≤ C := by
      calc ‖1 - t‖ / ‖1 - t * q ^ (2 * (k + 1))‖
          ≤ 2 / ‖1 - t * q ^ (2 * (k + 1))‖ :=
            div_le_div_of_nonneg_right hnum hdenpos'.le
        _ ≤ 2 / (1 - ‖q‖ ^ 2) :=
            div_le_div_of_nonneg_left (by norm_num) hdenpos hden
        _ = C := rfl
    calc ‖e948c q (k + 1) * (1 - t) / (1 - t * q ^ (2 * (k + 1)))‖
        = ‖e948c q (k + 1)‖ * (‖1 - t‖ / ‖1 - t * q ^ (2 * (k + 1))‖) := by
          rw [norm_div, norm_mul, mul_div_assoc]
      _ ≤ ‖e948c q (k + 1)‖ * C := mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
      _ = C * ‖e948c q (k + 1)‖ := by ring

/-- The summands of `T` converge absolutely when `‖t‖ ≤ 1`. -/
lemma e948T_summable (q t : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ ≤ 1) :
    Summable (e948T q t) := by
  have hq2lt : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2norm : ‖q‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖-q ^ 3‖ < 1 := by
    rw [norm_neg, norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htq2 : ‖t * q ^ 2‖ < 1 := by
    rw [norm_mul]
    calc ‖t‖ * ‖q ^ 2‖ ≤ 1 * ‖q ^ 2‖ := by
          exact mul_le_mul ht le_rfl (norm_nonneg _) (by norm_num)
      _ = ‖q ^ 2‖ := by ring
      _ < 1 := hq2lt
  have hinf1 : qPochhammerInfinity (-q ^ 3) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q ^ 3) (q ^ 2) hq3 hq2lt
  have hinf2 : qPochhammerInfinity (t * q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (t * q ^ 2) (q ^ 2) htq2 hq2lt
  obtain ⟨C1, hC1⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (-q ^ 3) (q ^ 2) hq2lt hinf1
  obtain ⟨C2, hC2⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (t * q ^ 2) (q ^ 2) hq2lt hinf2
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC20 : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  have htri : Summable (fun n : ℕ => ‖q‖ ^ (n * (n + 1) / 2)) := by
    have h := RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
      1 q (by norm_num) hq
    refine h.congr (fun n => ?_)
    have h2 := RNotesQseries.two_mul_triangular n
    have he : RNotesQseries.triangular n = n * (n + 1) / 2 := by omega
    rw [one_pow, one_mul, norm_pow, he]
  have hbase : Summable (fun n : ℕ => ‖q‖ ^ (2 * n * n + n)) :=
    Summable.of_nonneg_of_le (fun n => pow_nonneg (norm_nonneg q) _)
      (fun n => e948_pow_le_pow (norm_nonneg q) hq.le (by
        have h1 : n * (n + 1) / 2 ≤ n * (n + 1) := Nat.div_le_self _ _
        have h2 : n * (n + 1) ≤ 2 * n * n + n := by nlinarith [Nat.zero_le n]
        exact h1.trans h2)) htri
  have hmajor : Summable (fun n : ℕ => (C1 * C2) * ‖q‖ ^ (2 * n * n + n)) :=
    hbase.mul_left (C1 * C2)
  apply hmajor.of_norm_bounded
  intro n
  have hden1 : ‖(RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n)⁻¹‖ ≤ C1 := hC1 n
  have hden2 : ‖(RNotes.Upstream.finiteQPoch (t * q ^ 2) (q ^ 2) n)⁻¹‖ ≤ C2 := hC2 n
  have hprod : ‖(RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n *
      RNotes.Upstream.finiteQPoch (t * q ^ 2) (q ^ 2) n)⁻¹‖ ≤ C1 * C2 := by
    rw [mul_inv, norm_mul]
    exact mul_le_mul hden1 hden2 (norm_nonneg _) hC10
  have hnum : ‖t‖ ^ n * ‖q‖ ^ (2 * n * n + n) ≤ ‖q‖ ^ (2 * n * n + n) := by
    have ht_pow : ‖t‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg t) ht
    calc ‖t‖ ^ n * ‖q‖ ^ (2 * n * n + n) ≤ 1 * ‖q‖ ^ (2 * n * n + n) := by
          exact mul_le_mul ht_pow le_rfl (pow_nonneg (norm_nonneg q) _) (by norm_num)
      _ = ‖q‖ ^ (2 * n * n + n) := by ring
  rw [e948T, e935_poch_eq, e935_poch_eq, div_eq_mul_inv, norm_mul, norm_mul]
  simp only [norm_pow, norm_neg]
  calc (‖t‖ ^ n * ‖q‖ ^ (2 * n * n + n)) *
        ‖(RNotes.Upstream.finiteQPoch (-q ^ 3) (q ^ 2) n *
          RNotes.Upstream.finiteQPoch (t * q ^ 2) (q ^ 2) n)⁻¹‖
      ≤ ‖q‖ ^ (2 * n * n + n) * (C1 * C2) :=
        mul_le_mul hnum hprod (norm_nonneg _) (by positivity)
    _ = (C1 * C2) * ‖q‖ ^ (2 * n * n + n) := by ring

/-- The shifted `c`-series converges absolutely. -/
lemma e948_shift_summable (q t a : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ ≤ 1) :
    Summable (fun k : ℕ => a * e948c q k / (1 - t * q ^ (2 * (k + 1)))) := by
  have hc := e948c_summable q hq
  have hq2norm : ‖q‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hdenpos : 0 < 1 - ‖q‖ ^ 2 := by linarith
  let C : ℝ := ‖a‖ / (1 - ‖q‖ ^ 2)
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  have hmajor : Summable (fun k : ℕ => C * ‖e948c q k‖) :=
    hc.norm.mul_left C
  apply hmajor.of_norm_bounded
  intro k
  rw [norm_div, norm_mul]
  have hden : 1 - ‖q‖ ^ 2 ≤ ‖1 - t * q ^ (2 * (k + 1))‖ := by
    have htq : ‖t * q ^ (2 * (k + 1))‖ ≤ ‖q‖ ^ 2 := by
      rw [norm_mul, norm_pow]
      have hqpow : ‖q‖ ^ (2 * (k + 1)) ≤ ‖q‖ ^ 2 :=
        e948_pow_le_pow (norm_nonneg q) hq.le (by omega)
      calc ‖t‖ * ‖q‖ ^ (2 * (k + 1)) ≤ 1 * ‖q‖ ^ 2 := by
            exact mul_le_mul ht hqpow (pow_nonneg (norm_nonneg q) _) (by norm_num)
        _ = ‖q‖ ^ 2 := by ring
    have h := norm_sub_norm_le (1 : ℂ) (t * q ^ (2 * (k + 1)))
    simp only [norm_one] at h
    linarith
  have hdenpos' : 0 < ‖1 - t * q ^ (2 * (k + 1))‖ := lt_of_lt_of_le hdenpos hden
  calc ‖a‖ * ‖e948c q k‖ / ‖1 - t * q ^ (2 * (k + 1))‖
      ≤ ‖a‖ * ‖e948c q k‖ / (1 - ‖q‖ ^ 2) :=
        div_le_div_of_nonneg_left (by positivity) hdenpos hden
    _ = C * ‖e948c q k‖ := by
        dsimp [C]
        rw [div_eq_mul_inv]
        ring

/-- The tail of `∑ d` is `(-q;q²)_∞ - 1`. -/
lemma e948_d_shift_sum (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, e948d q (k + 1)) = qPochInf (-q) (q ^ 2) - 1 := by
  have h0 : e948d q 0 = 1 := by simp [e948d, qPoch]
  have h := (e948d_summable q hq).tsum_eq_zero_add
  rw [e948_sum_d q hq, h0] at h
  rw [eq_sub_iff_add_eq, add_comm]
  exact h.symm

/-! ## The `G` recurrence -/

/-- `d (k+1) * (1 - q^(2k+2)) = q * c k`. -/
lemma e948_dc_succ (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    e948d q (k + 1) * (1 - q ^ (2 * (k + 1))) = q * e948c q k := by
  unfold e948c e948d
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hP : qPoch (q ^ 2) (q ^ 2) (k + 1) =
      qPoch (q ^ 2) (q ^ 2) k * (1 - q ^ (2 * (k + 1))) := by
    simp only [qPoch, Finset.prod_range_succ]
    congr 1
    rw [← pow_mul, ← pow_add]
    ring_nf
  have hfac : 1 - q ^ (2 * (k + 1)) ≠ 0 := by
    intro hz
    have hn := congrArg norm (sub_eq_zero.mp hz).symm
    rw [norm_one, norm_pow] at hn
    have hlt : ‖q‖ ^ (2 * (k + 1)) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  rw [hP, div_mul_eq_mul_div, mul_div_mul_right _ _ hfac,
    show (k + 1) * (k + 1) = k * k + 2 * k + 1 by ring, pow_add, pow_add, pow_one]
  ring

/-- Termwise identity for the `G` recurrence at `k+1`. -/
lemma e948_gterm_succ (q t : ℂ) (hq : ‖q‖ < 1) (k : ℕ)
    (hk : 1 - t * q ^ (2 * (k + 1)) ≠ 0) :
    e948c q (k + 1) * (1 - t) / (1 - t * q ^ (2 * (k + 1))) =
      e948d q (k + 1) - q * e948c q k / (1 - t * q ^ (2 * (k + 1))) := by
  have hqc : q * e948c q k = e948d q (k + 1) * (1 - q ^ (2 * (k + 1))) :=
    (e948_dc_succ q hq k).symm
  have hc : e948c q (k + 1) = q ^ (2 * (k + 1)) * e948d q (k + 1) := by
    unfold e948c
    ring
  rw [hc, hqc]
  generalize q ^ (2 * (k + 1)) = x at hk ⊢
  rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hk]
  ring

/-- The `G` functional equation. -/
lemma e948G_functional (q t : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ ≤ 1) (ht1 : t ≠ 1) :
    e948G q t = qPochInf (-q) (q ^ 2) - q * e948G q (t * q ^ 2) / (1 - t * q ^ 2) := by
  have hq2norm : ‖q‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2lt : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact hq2norm
  have ht' : ‖t * q ^ 2‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖t‖ * ‖q ^ 2‖ ≤ 1 * 1 :=
          mul_le_mul ht hq2lt.le (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  have ht1' : t * q ^ 2 ≠ 1 := by
    intro hz
    have hn := congrArg norm hz
    rw [norm_one, norm_mul] at hn
    nlinarith [norm_nonneg t, norm_nonneg (q ^ 2), hq2lt]
  have hden (k : ℕ) : 1 - t * q ^ (2 * (k + 1)) ≠ 0 := by
    intro hz
    have hn := congrArg norm (sub_eq_zero.mp hz).symm
    rw [norm_one, norm_mul, norm_pow] at hn
    have hqpow : ‖q‖ ^ (2 * (k + 1)) ≤ ‖q‖ ^ 2 :=
      e948_pow_le_pow (norm_nonneg q) hq.le (by omega)
    have hle : ‖t‖ * ‖q‖ ^ (2 * (k + 1)) ≤ ‖q‖ ^ 2 :=
      calc ‖t‖ * ‖q‖ ^ (2 * (k + 1)) ≤ 1 * ‖q‖ ^ 2 :=
            mul_le_mul ht hqpow (pow_nonneg (norm_nonneg q) _) zero_le_one
        _ = ‖q‖ ^ 2 := one_mul _
    linarith
  have htq2ne : 1 - t * q ^ 2 ≠ 0 := by
    intro hz
    have hn := congrArg norm (sub_eq_zero.mp hz).symm
    rw [norm_one, norm_mul] at hn
    nlinarith [norm_nonneg t, norm_nonneg (q ^ 2), hq2lt]
  have hg := e948_gterm_summable q t hq ht ht1
  have hg' := e948_gterm_summable q (t * q ^ 2) hq ht' ht1'
  have hd1 : Summable (fun k : ℕ => e948d q (k + 1)) :=
    (summable_nat_add_iff 1).mpr (e948d_summable q hq)
  have hsh : Summable (fun k : ℕ => q * e948c q k / (1 - t * q ^ (2 * (k + 1)))) :=
    e948_shift_summable q t q hq ht
  have hsum1 : (∑' k : ℕ, e948c q (k + 1) * (1 - t) / (1 - t * q ^ (2 * (k + 1)))) =
      (∑' k : ℕ, e948d q (k + 1)) -
        ∑' k : ℕ, q * e948c q k / (1 - t * q ^ (2 * (k + 1))) := by
    rw [← hd1.tsum_sub hsh]
    exact tsum_congr (fun k => e948_gterm_succ q t hq k (hden k))
  have hGshift : e948G q (t * q ^ 2) =
      ∑' k : ℕ, e948c q k * (1 - t * q ^ 2) / (1 - t * q ^ (2 * (k + 1))) := by
    rw [e948G]
    apply tsum_congr
    intro k
    congr 1
    ring
  have hshift2 : (∑' k : ℕ, e948c q k / (1 - t * q ^ (2 * (k + 1)))) =
      (1 / (1 - t * q ^ 2)) * e948G q (t * q ^ 2) := by
    rw [hGshift, ← tsum_mul_left]
    apply tsum_congr
    intro k
    have h1 := hden k
    generalize 1 - t * q ^ (2 * (k + 1)) = X at h1 ⊢
    generalize 1 - t * q ^ 2 = Y at htq2ne ⊢
    field_simp
  have hshift : (∑' k : ℕ, q * e948c q k / (1 - t * q ^ (2 * (k + 1)))) =
      q * (1 / (1 - t * q ^ 2)) * e948G q (t * q ^ 2) := by
    have h1 : (∑' k : ℕ, q * e948c q k / (1 - t * q ^ (2 * (k + 1)))) =
        ∑' k : ℕ, q * (e948c q k / (1 - t * q ^ (2 * (k + 1)))) := by
      exact tsum_congr (fun k => mul_div_assoc q (e948c q k) _)
    rw [h1, tsum_mul_left, hshift2]
    ring
  have hg0 : e948c q 0 * (1 - t) / (1 - t * q ^ (2 * 0)) = 1 := by
    have htne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
    have hc0 : e948c q 0 = 1 := by simp [e948c, e948d, qPoch]
    rw [hc0, one_mul, Nat.mul_zero, pow_zero, mul_one, div_self htne]
  calc e948G q t
      = e948c q 0 * (1 - t) / (1 - t * q ^ (2 * 0)) +
          ∑' k : ℕ, e948c q (k + 1) * (1 - t) / (1 - t * q ^ (2 * (k + 1))) := by
        rw [e948G, hg.tsum_eq_zero_add]
    _ = 1 + ((∑' k : ℕ, e948d q (k + 1)) -
          ∑' k : ℕ, q * e948c q k / (1 - t * q ^ (2 * (k + 1)))) := by
        rw [hg0, hsum1]
    _ = 1 + ((qPochInf (-q) (q ^ 2) - 1) -
          q * (1 / (1 - t * q ^ 2)) * e948G q (t * q ^ 2)) := by
        rw [e948_d_shift_sum q hq, hshift]
    _ = qPochInf (-q) (q ^ 2) - q * e948G q (t * q ^ 2) / (1 - t * q ^ 2) := by
        ring

/-! ## The `H` recurrence -/

/-- The finite q-Pochhammer symbol is nonzero when `‖a‖ < 1` and `‖q‖ < 1`. -/
lemma e948_qPoch_ne_zero (a q : ℂ) (ha : ‖a‖ < 1) (hq : ‖q‖ < 1) (n : ℕ) :
    qPoch a q n ≠ 0 := by
  rw [qPoch]
  apply Finset.prod_ne_zero_iff.mpr
  intro k hk h
  have hn := congrArg norm (sub_eq_zero.mp h).symm
  rw [norm_one, norm_mul, norm_pow] at hn
  have hlt : ‖a‖ * ‖q‖^k < 1 := by
    calc ‖a‖ * ‖q‖^k ≤ ‖a‖ * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg q) hq.le) (norm_nonneg a)
      _ = ‖a‖ := mul_one _
      _ < 1 := ha
  linarith

/-- `(t q²;q²)_n (1 - t q^(2n+2)) = (1 - t q²) (t q⁴;q²)_n`. -/
lemma e948_qPoch_shift (t q : ℂ) (n : ℕ) :
    qPoch (t * q^2) (q^2) n * (1 - t * q ^ (2*n+2)) =
      (1 - t * q^2) * qPoch (t * q^4) (q^2) n := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
    simp only [qPoch] at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    have h1 : t * q^2 * (q^2)^n = t * q^(2*n+2) := by
      rw [← pow_mul, mul_assoc, ← pow_add, show 2 + 2*n = 2*n+2 by omega]
    have h2 : t * q^4 * (q^2)^n = t * q^(2*n+4) := by
      rw [← pow_mul, mul_assoc, ← pow_add, show 4 + 2*n = 2*n+4 by omega]
    rw [h1, h2, show 2*(n+1)+2 = 2*n+4 by omega]
    rw [ih]
    ring

/-- `T (t q²) n = T t n · q^(2n) (1 - t q²)/(1 - t q^(2n+2))`. -/
lemma e948T_shift (q t : ℂ) (n : ℕ)
    (hP : qPoch (-q^3) (q^2) n ≠ 0) (hQ : qPoch (t*q^2) (q^2) n ≠ 0)
    (htq2 : 1 - t*q^2 ≠ 0) (hden : 1 - t*q^(2*n+2) ≠ 0) :
    e948T q (t*q^2) n = e948T q t n * q^(2*n) * (1 - t*q^2)/(1 - t*q^(2*n+2)) := by
  have hQ' : qPoch (t*q^4) (q^2) n =
      qPoch (t*q^2) (q^2) n * (1-t*q^(2*n+2))/(1-t*q^2) := by
    rw [eq_div_iff htq2, mul_comm (qPoch (t*q^4) (q^2) n) (1-t*q^2)]
    exact (e948_qPoch_shift t q n).symm
  unfold e948T
  rw [show (t * q^2) * q^2 = t * q^4 by ring,
    show (-(t * q^2))^n = (-t)^n * (q^2)^n by
      rw [show -(t * q^2) = (-t) * q^2 by ring, mul_pow],
    ← pow_mul, hQ']
  field_simp [hP, hQ, htq2, hden]

/-- `T t (n+1) = T t n · (-t) q^(4n+3) / ((1+q^(2n+3))(1-t q^(2n+2)))`. -/
lemma e948T_succ (q t : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ ≤ 1) (n : ℕ) :
    e948T q t (n+1) = e948T q t n * (-t) * q^(4*n+3) /
      ((1 + q^(2*n+3)) * (1 - t * q^(2*n+2))) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖-q^3‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htq2lt : ‖t*q^2‖ < 1 := by
    rw [norm_mul]
    calc ‖t‖ * ‖q^2‖ ≤ 1 * ‖q^2‖ := mul_le_mul ht le_rfl (norm_nonneg _) (by norm_num)
      _ = ‖q^2‖ := by ring
      _ < 1 := hq2
  have hP : qPoch (-q^3) (q^2) n ≠ 0 := e948_qPoch_ne_zero _ _ hq3 hq2 n
  have hQ : qPoch (t*q^2) (q^2) n ≠ 0 := e948_qPoch_ne_zero _ _ htq2lt hq2 n
  have hfac1 : 1 + q^(2*n+3) ≠ 0 := by
    intro h
    have h' : (1:ℂ) - (-q^(2*n+3)) = 0 := by
      rw [show (1:ℂ) - (-q^(2*n+3)) = 1 + q^(2*n+3) by ring]
      exact h
    have hn := congrArg norm (sub_eq_zero.mp h').symm
    rw [norm_one, norm_neg, norm_pow] at hn
    have hlt : ‖q‖^(2*n+3) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  have hfac2 : 1 - t*q^(2*n+2) ≠ 0 := by
    intro h
    have hn := congrArg norm (sub_eq_zero.mp h).symm
    rw [norm_one, norm_mul, norm_pow] at hn
    have hq2norm : ‖q‖^2 < 1 := by rw [← norm_pow]; exact hq2
    have hqpow : ‖q‖^(2*n+2) ≤ ‖q‖^2 :=
      e948_pow_le_pow (norm_nonneg q) hq.le (by omega)
    have hle : ‖t‖ * ‖q‖^(2*n+2) ≤ ‖q‖^2 :=
      calc ‖t‖ * ‖q‖^(2*n+2) ≤ 1 * ‖q‖^2 :=
            mul_le_mul ht hqpow (pow_nonneg (norm_nonneg q) _) (by norm_num)
        _ = ‖q‖^2 := one_mul _
    linarith
  have hPn1 : qPoch (-q^3) (q^2) (n+1) = qPoch (-q^3) (q^2) n * (1 + q^(2*n+3)) := by
    rw [qPoch, Finset.prod_range_succ]
    congr 1
    have h3 : -q^3 * (q^2)^n = -q^(2*n+3) := by
      rw [show -q^3 * (q^2)^n = -(q^3 * (q^2)^n) by ring, ← pow_mul, ← pow_add,
        show 3 + 2*n = 2*n+3 by omega]
    rw [h3]; ring
  have hQn1 : qPoch (t*q^2) (q^2) (n+1) = qPoch (t*q^2) (q^2) n * (1 - t*q^(2*n+2)) := by
    rw [qPoch, Finset.prod_range_succ]
    congr 1
    have h4 : t * q^2 * (q^2)^n = t * q^(2*n+2) := by
      rw [← pow_mul, mul_assoc, ← pow_add, show 2 + 2*n = 2*n+2 by omega]
    rw [h4]
  have hexp : 2*(n+1)*(n+1) + (n+1) = 2*n*n + n + (4*n+3) := by ring
  unfold e948T
  rw [hPn1, hQn1, hexp]
  field_simp [hP, hQ, hfac1, hfac2]
  ring

/-- Termwise step of the `H` recurrence. -/
lemma e948_step (q t : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ ≤ 1) (n : ℕ) :
    e948T q t n + q * e948T q (t*q^2) n / (1 - t*q^2) =
      e948T q t n * (1 + q^(2*n+1)) - e948T q t (n+1) * (1 + q^(2*n+3)) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖-q^3‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htq2lt : ‖t*q^2‖ < 1 := by
    rw [norm_mul]
    calc ‖t‖ * ‖q^2‖ ≤ 1 * ‖q^2‖ := mul_le_mul ht le_rfl (norm_nonneg _) (by norm_num)
      _ = ‖q^2‖ := by ring
      _ < 1 := hq2
  have hP : qPoch (-q^3) (q^2) n ≠ 0 := e948_qPoch_ne_zero _ _ hq3 hq2 n
  have hQ : qPoch (t*q^2) (q^2) n ≠ 0 := e948_qPoch_ne_zero _ _ htq2lt hq2 n
  have htq2 : 1 - t*q^2 ≠ 0 := by
    intro h
    have hn := congrArg norm (sub_eq_zero.mp h).symm
    rw [norm_one, norm_mul] at hn
    nlinarith [norm_nonneg t, norm_nonneg (q^2), hq2]
  have hden : 1 - t*q^(2*n+2) ≠ 0 := by
    intro h
    have hn := congrArg norm (sub_eq_zero.mp h).symm
    rw [norm_one, norm_mul, norm_pow] at hn
    have hq2norm : ‖q‖^2 < 1 := by rw [← norm_pow]; exact hq2
    have hqpow : ‖q‖^(2*n+2) ≤ ‖q‖^2 :=
      e948_pow_le_pow (norm_nonneg q) hq.le (by omega)
    have hle : ‖t‖ * ‖q‖^(2*n+2) ≤ ‖q‖^2 :=
      calc ‖t‖ * ‖q‖^(2*n+2) ≤ 1 * ‖q‖^2 :=
            mul_le_mul ht hqpow (pow_nonneg (norm_nonneg q) _) (by norm_num)
        _ = ‖q‖^2 := one_mul _
    linarith
  have hfac1 : 1 + q^(2*n+3) ≠ 0 := by
    intro h
    have h' : (1:ℂ) - (-q^(2*n+3)) = 0 := by
      rw [show (1:ℂ) - (-q^(2*n+3)) = 1 + q^(2*n+3) by ring]
      exact h
    have hn := congrArg norm (sub_eq_zero.mp h').symm
    rw [norm_one, norm_neg, norm_pow] at hn
    have hlt : ‖q‖^(2*n+3) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  rw [e948T_shift q t n hP hQ htq2 hden, e948T_succ q t hq ht n, div_mul_eq_mul_div,
    mul_comm (1 + q^(2*n+3)) (1 - t*q^(2*n+2)), mul_div_mul_right _ _ hfac1]
  linear_combination
    (e948T q t n * q^(2*n+1) * (1 - t*q^(2*n+2))⁻¹) * mul_inv_cancel₀ htq2
      + (e948T q t n * q^(2*n+1)) * mul_inv_cancel₀ hden

/-- `(1+q) * (-q^3;q^2)_∞ = (-q;q^2)_∞`. -/
lemma e948_prod_shift (q : ℂ) (hq : ‖q‖ < 1) :
    qPochInf (-q^3) (q^2) * (1+q) = qPochInf (-q) (q^2) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  rw [e935_inf_eq (-q^3) (q^2), e935_inf_eq (-q) (q^2)]
  have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift (-q) (q^2) hq2 1
  rw [h]
  have hfin : RNotes.Upstream.finiteQPoch (-q) (q^2) 1 = 1+q := by
    rw [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_zero]
    ring
  rw [hfin, show (-q) * (q^2)^1 = -q^3 by ring]
  ring

/-- The `H` functional equation. -/
lemma e948H_functional (q t : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ ≤ 1) (ht1 : t ≠ 1) :
    e948H q t = qPochInf (-q) (q ^ 2) - q * e948H q (t * q ^ 2) / (1 - t * q ^ 2) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2norm : ‖q‖^2 < 1 := by rw [← norm_pow]; exact hq2
  have ht' : ‖t * q^2‖ ≤ 1 := by
    rw [norm_mul]
    calc ‖t‖ * ‖q^2‖ ≤ 1 * 1 := mul_le_mul ht hq2.le (norm_nonneg _) zero_le_one
      _ = 1 := by ring
  have ht1' : t * q^2 ≠ 1 := by
    intro hz
    have hn := congrArg norm hz
    rw [norm_one, norm_mul] at hn
    nlinarith [norm_nonneg t, norm_nonneg (q^2), hq2]
  have hT := e948T_summable q t hq ht
  have hT' := e948T_summable q (t*q^2) hq ht'
  have hWsum : Summable (e948W q t) := by
    have h2 : Summable (fun n : ℕ => 2 * ‖e948T q t n‖) := hT.norm.mul_left 2
    apply h2.of_norm_bounded
    intro n
    have hqle : ‖q^(2*n+1)‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
    have hfac : ‖1 + q^(2*n+1)‖ ≤ 2 := by
      calc ‖1 + q^(2*n+1)‖ ≤ ‖(1:ℂ)‖ + ‖q^(2*n+1)‖ := norm_add_le _ _
        _ ≤ 1 + 1 := by rw [norm_one]; linarith
        _ = 2 := by norm_num
    calc ‖e948W q t n‖ = ‖e948T q t n‖ * ‖1 + q^(2*n+1)‖ := by
          rw [e948W, norm_mul]
      _ ≤ ‖e948T q t n‖ * 2 := mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
      _ = 2 * ‖e948T q t n‖ := by ring
  have hWshift : Summable (fun n : ℕ => e948W q t (n+1)) :=
    (summable_nat_add_iff 1).mpr hWsum
  have hWlim : Tendsto (e948W q t) atTop (𝓝 0) := by
    have hmono : Tendsto (fun n : ℕ => 2*n+1) atTop atTop :=
      tendsto_atTop_atTop_of_monotone (fun a b hab => by omega) (fun b => ⟨b, by omega⟩)
    have hqpow : Tendsto (fun n : ℕ => q^(2*n+1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).comp hmono
    have hone : Tendsto (fun n : ℕ => (1:ℂ) + q^(2*n+1)) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds.add hqpow :
        Tendsto (fun n : ℕ => (1:ℂ) + q^(2*n+1)) atTop (𝓝 (1+0)))
    change Tendsto (fun n : ℕ => e948T q t n * (1 + q^(2*n+1))) atTop (𝓝 0)
    simpa using hT.tendsto_atTop_zero.mul hone
  have hW0 : e948W q t 0 = 1 + q := by
    simp [e948W, e948T, qPoch]
  have htel : (∑' n : ℕ, (e948W q t n - e948W q t (n+1))) = 1 + q := by
    have hWnorm : Summable (fun n : ℕ => ‖e948W q t n - e948W q t (n+1)‖) :=
      (hWsum.sub hWshift).norm
    rw [HasSum.tsum_eq]
    rw [hasSum_iff_tendsto_nat_of_summable_norm hWnorm]
    have hpart : ∀ N : ℕ, ∑ i ∈ Finset.range N, (e948W q t i - e948W q t (i+1)) =
        e948W q t 0 - e948W q t N := fun N => Finset.sum_range_sub' (e948W q t) N
    have hlim : Tendsto (fun N : ℕ => e948W q t 0 - e948W q t N) atTop (𝓝 (1+q)) := by
      have h := hWlim.const_sub (e948W q t 0)
      simpa [hW0] using h
    rw [show (fun N : ℕ => ∑ i ∈ Finset.range N, (e948W q t i - e948W q t (i+1))) =
        fun N => e948W q t 0 - e948W q t N from funext hpart]
    exact hlim
  have hstep : ∀ n : ℕ,
      e948T q t n + q * e948T q (t*q^2) n / (1 - t*q^2) =
        e948W q t n - e948W q t (n+1) := by
    intro n
    simp only [e948W]
    rw [show 2*(n+1)+1 = 2*n+3 by omega]
    exact e948_step q t hq ht n
  have hT'' : Summable (fun n : ℕ => q * e948T q (t*q^2) n / (1 - t*q^2)) := by
    have h := hT'.mul_left (q / (1 - t*q^2))
    refine h.congr (fun n => ?_)
    rw [div_mul_eq_mul_div]
  have hsumL : (∑' n : ℕ, (e948T q t n + q * e948T q (t*q^2) n / (1 - t*q^2))) = 1 + q := by
    rw [show (∑' n : ℕ, (e948T q t n + q * e948T q (t*q^2) n / (1 - t*q^2))) =
        ∑' n : ℕ, (e948W q t n - e948W q t (n+1)) from tsum_congr hstep]
    exact htel
  have hsplit : (∑' n : ℕ, (e948T q t n + q * e948T q (t*q^2) n / (1 - t*q^2))) =
      (∑' n : ℕ, e948T q t n) + (q/(1-t*q^2)) * (∑' n : ℕ, e948T q (t*q^2) n) := by
    rw [hT.tsum_add hT'']
    congr 1
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    rw [div_mul_eq_mul_div]
  have hkey : (∑' n : ℕ, e948T q t n) + (q/(1-t*q^2)) * (∑' n : ℕ, e948T q (t*q^2) n) = 1+q := by
    rw [← hsplit]
    exact hsumL
  have hmain : e948H q t + q/(1-t*q^2) * e948H q (t*q^2) = qPochInf (-q) (q^2) := by
    calc e948H q t + q/(1-t*q^2) * e948H q (t*q^2)
        = qPochInf (-q^3) (q^2) * (∑' n : ℕ, e948T q t n)
          + q/(1-t*q^2) * (qPochInf (-q^3) (q^2) * (∑' n : ℕ, e948T q (t*q^2) n)) := by rfl
      _ = qPochInf (-q^3) (q^2) * ((∑' n : ℕ, e948T q t n)
          + q/(1-t*q^2) * (∑' n : ℕ, e948T q (t*q^2) n)) := by ring
      _ = qPochInf (-q^3) (q^2) * (1+q) := by rw [hkey]
      _ = qPochInf (-q) (q^2) := e948_prod_shift q hq
  rw [eq_sub_iff_add_eq]
  rw [div_mul_eq_mul_div] at hmain
  exact hmain

/-! ## Uniform bounds -/

/-- The geometric majorant `‖q‖^(2n²+n)` is summable. -/
lemma e948_summable_geom (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => ‖q‖^(2*n*n+n)) := by
  have htri : Summable (fun n : ℕ => ‖q‖ ^ (n * (n + 1) / 2)) := by
    have h := RNotes.PartII.Chapter01.EntirePochSeries.summable_pow_mul_triangular
      1 q (by norm_num) hq
    refine h.congr (fun n => ?_)
    have h2 := RNotesQseries.two_mul_triangular n
    have he : RNotesQseries.triangular n = n * (n + 1) / 2 := by omega
    rw [one_pow, one_mul, norm_pow, he]
  exact Summable.of_nonneg_of_le (fun n => pow_nonneg (norm_nonneg q) _)
    (fun n => e948_pow_le_pow (norm_nonneg q) hq.le (by
      have h1 : n * (n + 1) / 2 ≤ n * (n + 1) := Nat.div_le_self _ _
      have h2 : n * (n + 1) ≤ 2 * n * n + n := by nlinarith [Nat.zero_le n]
      exact h1.trans h2)) htri

/-- A uniform bound for `G` on `‖t‖ ≤ 1`. -/
lemma e948G_uniform_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℂ, ‖t‖ ≤ 1 → t ≠ 1 → ‖e948G q t‖ ≤ C := by
  have hq2norm : ‖q‖^2 < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hdenpos : 0 < 1 - ‖q‖^2 := by linarith
  refine ⟨2/(1-‖q‖^2) * ∑' k, ‖e948c q k‖, ?_, ?_⟩
  · positivity
  · intro t ht ht1
    have hc := e948c_summable q hq
    have hg := e948_gterm_summable q t hq ht ht1
    have hterm : ∀ k : ℕ,
        ‖e948c q k * (1 - t) / (1 - t * q^(2*k))‖ ≤
          ‖e948c q k‖ * (2/(1-‖q‖^2)) := by
      intro k
      rcases k with _ | k
      · have hc0 : e948c q 0 = 1 := by simp [e948c, e948d, qPoch]
        rw [hc0]
        simp only [Nat.mul_zero, pow_zero, mul_one, norm_one, one_mul]
        have htne : 1 - t ≠ 0 := sub_ne_zero.mpr (Ne.symm ht1)
        rw [div_self htne, norm_one]
        rw [le_div_iff₀ hdenpos]
        nlinarith [norm_nonneg q]
      · have hden : 1 - ‖q‖^2 ≤ ‖1 - t * q^(2*(k+1))‖ := by
          have htq : ‖t * q^(2*(k+1))‖ ≤ ‖q‖^2 := by
            rw [norm_mul, norm_pow]
            have hqpow : ‖q‖^(2*(k+1)) ≤ ‖q‖^2 :=
              e948_pow_le_pow (norm_nonneg q) hq.le (by omega)
            calc ‖t‖ * ‖q‖^(2*(k+1)) ≤ 1 * ‖q‖^2 := by
                  exact mul_le_mul ht hqpow (pow_nonneg (norm_nonneg q) _) (by norm_num)
              _ = ‖q‖^2 := by ring
          have h := norm_sub_norm_le (1:ℂ) (t * q^(2*(k+1)))
          simp only [norm_one] at h
          linarith
        have hnum : ‖1 - t‖ ≤ 2 := by
          have h := norm_sub_le (1:ℂ) t
          simp only [norm_one] at h
          linarith
        have hdenpos' : 0 < ‖1 - t * q^(2*(k+1))‖ := lt_of_lt_of_le hdenpos hden
        have hratio : ‖1 - t‖ / ‖1 - t * q^(2*(k+1))‖ ≤ 2/(1-‖q‖^2) := by
          calc ‖1 - t‖ / ‖1 - t * q^(2*(k+1))‖
              ≤ 2 / ‖1 - t * q^(2*(k+1))‖ :=
                div_le_div_of_nonneg_right hnum hdenpos'.le
            _ ≤ 2 / (1 - ‖q‖^2) :=
                div_le_div_of_nonneg_left (by norm_num) hdenpos hden
        calc ‖e948c q (k+1) * (1-t) / (1 - t*q^(2*(k+1)))‖
            = ‖e948c q (k+1)‖ * (‖1-t‖/‖1 - t*q^(2*(k+1))‖) := by
              rw [norm_div, norm_mul, mul_div_assoc]
          _ ≤ ‖e948c q (k+1)‖ * (2/(1-‖q‖^2)) :=
              mul_le_mul_of_nonneg_left hratio (norm_nonneg _)
    have hmajor : Summable (fun k : ℕ => ‖e948c q k‖ * (2/(1-‖q‖^2))) :=
      hc.norm.mul_right _
    calc ‖e948G q t‖ = ‖∑' k : ℕ, e948c q k * (1-t)/(1-t*q^(2*k))‖ := rfl
      _ ≤ ∑' k : ℕ, ‖e948c q k * (1-t)/(1-t*q^(2*k))‖ :=
          norm_tsum_le_tsum_norm hg.norm
      _ ≤ ∑' k : ℕ, ‖e948c q k‖ * (2/(1-‖q‖^2)) :=
          Summable.tsum_le_tsum hterm hg.norm hmajor
      _ = 2/(1-‖q‖^2) * ∑' k : ℕ, ‖e948c q k‖ := by
          rw [tsum_mul_right]; ring

/-- A uniform bound for the `T` summands at `t = -q^(2N)`. -/
lemma e948T_uniform_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N n : ℕ,
      ‖e948T q (-q^(2*N)) n‖ ≤ C * ‖q‖^(2*n*n+n) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖-q^3‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq2' : ‖-q^2‖ < 1 := by
    rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hinf1 : qPochhammerInfinity (-q^3) (q^2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q^3) (q^2) hq3 hq2
  obtain ⟨C1, hC1⟩ := RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
    (-q^3) (q^2) hq2 hinf1
  have hC10 : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hadm : RNotes.PartII.Chapter01.QGauss.DenominatorAdmissible (-q^2) (q^2) := by
    intro n
    rw [← e935_poch_eq]
    exact e948_qPoch_ne_zero _ _ hq2' hq2 n
  obtain ⟨D, hD0, hD⟩ := RNotes.PartII.Chapter01.QGauss.exists_shiftedDenominator_inv_norm_bound
    (-q^2) (q^2) hq2 hadm
  refine ⟨C1 * D, mul_nonneg hC10 hD0, ?_⟩
  intro N n
  have harg : (-q^(2*N)) * q^2 = (-q^2) * (q^2)^N := by
    rw [show (-q^(2*N)) * q^2 = -(q^(2*N) * q^2) by ring, ← pow_add,
      show 2*N + 2 = 2*(N+1) by omega,
      show (-q^2) * (q^2)^N = -(q^2 * (q^2)^N) by ring, ← pow_mul, ← pow_add,
      show 2 + 2*N = 2*(N+1) by omega]
  have ht : ‖-q^(2*N)‖ ≤ 1 := by
    rw [norm_neg, norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have hPn : ‖(RNotes.Upstream.finiteQPoch (-q^3) (q^2) n)⁻¹‖ ≤ C1 := hC1 n
  have hQn : ‖(RNotes.Upstream.finiteQPoch ((-q^2)*(q^2)^N) (q^2) n)⁻¹‖ ≤ D := hD N n
  have hnorm : ‖e948T q (-q^(2*N)) n‖
      = ‖-q^(2*N)‖^n * ‖q‖^(2*n*n+n) *
        ‖(RNotes.Upstream.finiteQPoch (-q^3) (q^2) n *
          RNotes.Upstream.finiteQPoch ((-q^2)*(q^2)^N) (q^2) n)⁻¹‖ := by
    rw [e948T, e935_poch_eq, e935_poch_eq, harg, div_eq_mul_inv, norm_mul, norm_mul]
    simp only [norm_pow, norm_neg]
  rw [hnorm]
  have hbound : ‖(RNotes.Upstream.finiteQPoch (-q^3) (q^2) n *
      RNotes.Upstream.finiteQPoch ((-q^2)*(q^2)^N) (q^2) n)⁻¹‖ ≤ C1 * D := by
    rw [mul_inv, norm_mul]
    exact mul_le_mul hPn hQn (norm_nonneg _) hC10
  have h1 : ‖-q^(2*N)‖^n ≤ 1 := pow_le_one₀ (norm_nonneg _) ht
  have h2 : 0 ≤ ‖q‖^(2*n*n+n) := pow_nonneg (norm_nonneg q) _
  calc ‖-q^(2*N)‖^n * ‖q‖^(2*n*n+n) *
        ‖(RNotes.Upstream.finiteQPoch (-q^3) (q^2) n *
          RNotes.Upstream.finiteQPoch ((-q^2)*(q^2)^N) (q^2) n)⁻¹‖
      ≤ 1 * ‖q‖^(2*n*n+n) * (C1 * D) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h1 h2) hbound (norm_nonneg _)
          (mul_nonneg zero_le_one h2)
    _ = C1 * D * ‖q‖^(2*n*n+n) := by ring

/-- A uniform bound for `H` at `t = -q^(2N)`. -/
lemma e948H_uniform_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖e948H q (-q^(2*N))‖ ≤ C := by
  obtain ⟨C, hC0, hC⟩ := e948T_uniform_bound q hq
  have hbase := e948_summable_geom q hq
  refine ⟨‖qPochInf (-q^3) (q^2)‖ * C * ∑' n, ‖q‖^(2*n*n+n), ?_, ?_⟩
  · positivity
  · intro N
    have hN : ‖-q^(2*N)‖ ≤ 1 := by
      rw [norm_neg, norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    have hT := e948T_summable q (-q^(2*N)) hq hN
    have hmajor : Summable (fun n : ℕ => C * ‖q‖^(2*n*n+n)) := hbase.mul_left C
    calc ‖e948H q (-q^(2*N))‖
        = ‖qPochInf (-q^3) (q^2)‖ * ‖∑' n : ℕ, e948T q (-q^(2*N)) n‖ := by
          rw [e948H, norm_mul]
      _ ≤ ‖qPochInf (-q^3) (q^2)‖ * ∑' n : ℕ, ‖e948T q (-q^(2*N)) n‖ := by
          exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hT.norm) (norm_nonneg _)
      _ ≤ ‖qPochInf (-q^3) (q^2)‖ * ∑' n : ℕ, C * ‖q‖^(2*n*n+n) := by
          exact mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum (fun n => hC N n) hT.norm hmajor) (norm_nonneg _)
      _ = ‖qPochInf (-q^3) (q^2)‖ * (C * ∑' n : ℕ, ‖q‖^(2*n*n+n)) := by
          rw [tsum_mul_left]
      _ = ‖qPochInf (-q^3) (q^2)‖ * C * ∑' n : ℕ, ‖q‖^(2*n*n+n) := by ring


/-! ## The difference and its iteration -/

/-- `D t = G t - H t`; the two functional equations make `D` satisfy a homogeneous
first-order difference equation. -/
def e948D (q t : ℂ) : ℂ := e948G q t - e948H q t

lemma e948D_functional (q t : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ ≤ 1) (ht1 : t ≠ 1) :
    e948D q t = -q * e948D q (t*q^2) / (1 - t*q^2) := by
  unfold e948D
  rw [e948G_functional q t hq ht ht1, e948H_functional q t hq ht ht1]
  ring

/-- The homogeneous iteration at `t = -1`:
`D(-1) = (-q)^N / (-q^2;q^2)_N * D(-q^{2N})`. -/
lemma e948D_iterate (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    e948D q (-1) = (-q)^N / qPoch (-q^2) (q^2) N * e948D q (-(q^2)^N) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  induction N with
  | zero => simp [e948D, qPoch]
  | succ N ih =>
      have ht : ‖-(q^2)^N‖ ≤ 1 := by
        rw [norm_neg, norm_pow]
        exact pow_le_one₀ (norm_nonneg (q^2)) hq2.le
      have ht1 : -(q^2)^N ≠ 1 := by
        intro hz
        have hn := congrArg norm hz
        rw [norm_one, norm_neg, norm_pow] at hn
        have hle : ‖q^2‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg (q^2)) hq2.le
        by_cases hN : N = 0
        · subst hN; norm_num at hz
        · have hlt : ‖q^2‖ ^ N < 1 :=
            pow_lt_one₀ (norm_nonneg (q^2)) hq2 (by omega)
          linarith
      have hstep := e948D_functional q (-(q^2)^N) hq ht ht1
      have harg : -(q^2)^N * q^2 = -(q^2)^(N+1) := by
        rw [pow_succ]; ring
      have hden : 1 - -(q^2)^N * q^2 = 1 + q^(2*N+2) := by
        rw [harg]
        rw [show -(q^2)^(N+1) = -q^(2*N+2) by
          rw [show (q^2)^(N+1) = q^(2*N+2) by
            rw [show 2*N+2 = 2*(N+1) by ring, ← pow_mul]]]
        ring
      have hP : qPoch (-q^2) (q^2) (N+1) =
          qPoch (-q^2) (q^2) N * (1 + q^(2*N+2)) := by
        simp only [qPoch, Finset.prod_range_succ]
        congr 1
        rw [show (-q^2) * (q^2)^N = -q^(2*N+2) by
          rw [show (q^2)^N = q^(2*N) by rw [← pow_mul],
            show 2*N+2 = 2*N + 2 by rfl, pow_add]
          ring]
        ring
      have hQ : qPoch (-q^2) (q^2) N ≠ 0 :=
        e948_qPoch_ne_zero _ _ (by rw [norm_neg]; exact hq2) hq2 N
      have hD : 1 + q^(2*N+2) ≠ 0 := by
        intro hz
        have h1 : q^(2*N+2) = -1 := by linear_combination hz
        have hn := congrArg norm h1
        rw [norm_neg, norm_one, norm_pow] at hn
        have hlt : ‖q‖ ^ (2*N+2) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
        linarith
      calc e948D q (-1)
          = (-q)^N / qPoch (-q^2) (q^2) N * e948D q (-(q^2)^N) := ih
        _ = (-q)^N / qPoch (-q^2) (q^2) N *
              (-q * e948D q (-(q^2)^(N+1)) / (1 + q^(2*N+2))) := by
              rw [hstep, hden, harg]
        _ = (-q)^(N+1) / qPoch (-q^2) (q^2) (N+1) * e948D q (-(q^2)^(N+1)) := by
              rw [hP, pow_succ]
              field_simp [hQ, hD]
              ring

/-- A uniform bound for `D` at `t = -q^{2N}`. -/
lemma e948D_uniform_bound (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, ‖e948D q (-q^(2*N))‖ ≤ C := by
  obtain ⟨CG, hCG0, hCG⟩ := e948G_uniform_bound q hq
  obtain ⟨CH, hCH0, hCH⟩ := e948H_uniform_bound q hq
  refine ⟨CG + CH, add_nonneg hCG0 hCH0, ?_⟩
  intro N
  have ht : ‖-q^(2*N)‖ ≤ 1 := by
    rw [norm_neg, norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  have ht1 : -q^(2*N) ≠ 1 := by
    intro hz
    have hn := congrArg norm hz
    rw [norm_one, norm_neg, norm_pow] at hn
    have hle : ‖q‖ ^ (2 * N) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
    by_cases hN : N = 0
    · subst hN; norm_num at hz
    · have hlt : ‖q‖ ^ (2 * N) < 1 :=
        pow_lt_one₀ (norm_nonneg q) hq (by omega)
      linarith
  calc ‖e948D q (-q^(2*N))‖
      = ‖e948G q (-q^(2*N)) - e948H q (-q^(2*N))‖ := rfl
    _ ≤ ‖e948G q (-q^(2*N))‖ + ‖e948H q (-q^(2*N))‖ := norm_sub_le _ _
    _ ≤ CG + CH := add_le_add (hCG _ ht ht1) (hCH N)

/-! ## The vanishing prefactor and `D(-1) = 0` -/

/-- Convergence of the partial products `(-q^2;q^2)_N` to the infinite product. -/
lemma e948_poch_conv (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => qPoch (-q^2) (q^2) N) atTop (𝓝 (qPochInf (-q^2) (q^2))) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := RNotes.qPochhammer_converges (-q^2) (q^2) hq2
  have ht : Tendsto (fun N : ℕ => ∏ k ∈ Finset.range N,
      RNotes.qPochhammerFactor (-q^2) (q^2) k) atTop (𝓝 (qPochInf (-q^2) (q^2))) := by
    rw [e935_inf_eq (-q^2) (q^2)]
    exact h.tendsto_prod_nat
  refine ht.congr' (Eventually.of_forall fun N => ?_)
  simp only [qPoch, qPochhammerFactor]

/-- The iteration prefactor tends to zero. -/
lemma e948D_prefactor_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ‖(-q)^N / qPoch (-q^2) (q^2) N‖) atTop (𝓝 0) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hne : qPochInf (-q^2) (q^2) ≠ 0 := by
    rw [e935_inf_eq (-q^2) (q^2)]
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (-q^2) (q^2)
      (by rw [norm_neg]; exact hq2) hq2
  have hnormne : ‖qPochInf (-q^2) (q^2)‖ ≠ 0 := fun hz => hne (norm_eq_zero.mp hz)
  have hQ := (e948_poch_conv q hq).norm
  have hQinv : Tendsto (fun N : ℕ => (‖qPoch (-q^2) (q^2) N‖)⁻¹) atTop
      (𝓝 (‖qPochInf (-q^2) (q^2)‖)⁻¹) := hQ.inv₀ hnormne
  have hpow : Tendsto (fun N : ℕ => ‖q‖^N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one (by simpa using hq)
  have hprod := hpow.mul hQinv
  simpa [div_eq_mul_inv, norm_div, norm_pow, norm_neg] using hprod

/-- `D(-1) = 0`: the bounded iterate times the vanishing prefactor. -/
lemma e948D_zero (q : ℂ) (hq : ‖q‖ < 1) : e948D q (-1) = 0 := by
  obtain ⟨C, hC0, hC⟩ := e948D_uniform_bound q hq
  have hiter := e948D_iterate q hq
  have hpref := e948D_prefactor_tendsto q hq
  have hprefC : Tendsto (fun N : ℕ => C * ‖(-q)^N / qPoch (-q^2) (q^2) N‖) atTop (𝓝 0) := by
    simpa using hpref.const_mul C
  have hbound : ∀ N : ℕ,
      ‖(-q)^N / qPoch (-q^2) (q^2) N * e948D q (-(q^2)^N)‖ ≤
        C * ‖(-q)^N / qPoch (-q^2) (q^2) N‖ := by
    intro N
    have hCN : ‖e948D q (-(q^2)^N)‖ ≤ C := by
      have h := hC N
      rw [pow_mul] at h
      exact h
    rw [norm_mul]
    calc
      ‖(-q)^N / qPoch (-q^2) (q^2) N‖ * ‖e948D q (-(q^2)^N)‖
          ≤ ‖(-q)^N / qPoch (-q^2) (q^2) N‖ * C :=
            mul_le_mul_of_nonneg_left hCN (norm_nonneg _)
      _ = C * ‖(-q)^N / qPoch (-q^2) (q^2) N‖ := mul_comm _ _
  have hnorm0 : Tendsto (fun N : ℕ =>
      ‖(-q)^N / qPoch (-q^2) (q^2) N * e948D q (-(q^2)^N)‖) atTop (𝓝 (0:ℝ)) :=
    squeeze_zero (fun N => norm_nonneg _) hbound hprefC
  have hseq0 : Tendsto (fun N : ℕ =>
      (((-q)^N / qPoch (-q^2) (q^2) N * e948D q (-(q^2)^N)) : ℂ)) atTop (𝓝 0) :=
    (tendsto_zero_iff_norm_tendsto_zero
      (f := fun N : ℕ => (((-q)^N / qPoch (-q^2) (q^2) N * e948D q (-(q^2)^N)) : ℂ))).mpr hnorm0
  have hseq : Tendsto (fun N : ℕ =>
      (-q)^N / qPoch (-q^2) (q^2) N * e948D q (-(q^2)^N)) atTop (𝓝 (e948D q (-1))) := by
    refine tendsto_const_nhds.congr' (Eventually.of_forall fun N => ?_)
    exact hiter N
  exact (tendsto_nhds_unique hseq0 hseq).symm

/-! ## Product identities -/

/-- `(-q;q)_{m+2} = (-q;q)_m (1+q^{m+1})(1+q^{m+2})`. -/
lemma e948_qPoch_two (q : ℂ) (m : ℕ) :
    qPoch (-q) q (m+2) = qPoch (-q) q m * (1+q^(m+1)) * (1+q^(m+2)) := by
  simp only [qPoch]
  rw [Finset.prod_range_add]
  rw [Finset.prod_range_succ, Finset.prod_range_one]
  have hf1 : 1 - (-q) * q ^ (m+0) = 1 + q^(m+1) := by
    rw [Nat.add_zero, pow_succ]; ring
  have hf2 : 1 - (-q) * q ^ (m+1) = 1 + q^(m+2) := by
    rw [show m+2 = (m+1) + 1 by ring, pow_succ]; ring
  rw [hf1, hf2]; ring

/-- `(-q^3;q^2)_{n+1} = (-q^3;q^2)_n (1+q^{2n+3})`. -/
lemma e948_qPoch_odd_succ (q : ℂ) (n : ℕ) :
    qPoch (-q^3) (q^2) (n+1) = qPoch (-q^3) (q^2) n * (1+q^(2*n+3)) := by
  simp only [qPoch, Finset.prod_range_succ]
  congr 1
  rw [show (q^2)^n = q^(2*n) by rw [← pow_mul],
    show 2*n+3 = 2*n + 3 by rfl, pow_add]
  ring

/-- `(-q^2;q^2)_{n+1} = (-q^2;q^2)_n (1+q^{2n+2})`. -/
lemma e948_qPoch_even_succ (q : ℂ) (n : ℕ) :
    qPoch (-q^2) (q^2) (n+1) = qPoch (-q^2) (q^2) n * (1+q^(2*n+2)) := by
  simp only [qPoch, Finset.prod_range_succ]
  congr 1
  rw [show (q^2)^n = q^(2*n) by rw [← pow_mul],
    show 2*n+2 = 2*n + 2 by rfl, pow_add]
  ring

/-- `(-q;q)_{2n+1} = (1+q)(-q^3;q^2)_n(-q^2;q^2)_n`. -/
lemma e948_qPoch_odd_product (q : ℂ) (n : ℕ) :
    qPoch (-q) q (2*n+1) =
      (1+q) * (qPoch (-q^3) (q^2) n * qPoch (-q^2) (q^2) n) := by
  induction n with
  | zero => simp [qPoch]
  | succ n ih =>
      rw [show 2*(n+1)+1 = 2*n+3 by ring]
      rw [e948_qPoch_two q (2*n+1), e948_qPoch_odd_succ q n,
        e948_qPoch_even_succ q n, ih]
      ring

/-! ## Evaluating at `t = -1` -/

/-- Summability of the `G(-1)` series. -/
lemma e948G_neg_one_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun k : ℕ => 2 * e948c q k / (1 + q^(2*k))) := by
  have hq2norm : ‖q‖^2 < 1 := pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hdenpos : 0 < 1 - ‖q‖^2 := by linarith
  have hc := e948c_summable q hq
  have hmajor : Summable (fun k : ℕ => (2/(1-‖q‖^2)) * ‖e948c q k‖) :=
    hc.norm.mul_left _
  refine hmajor.of_norm_bounded ?_
  intro k
  have hden : 1 - ‖q‖^2 ≤ ‖1 + q^(2*k)‖ := by
    rcases k with _ | k
    · norm_num
      nlinarith [sq_nonneg (‖q‖ : ℝ)]
    · have h := norm_sub_norm_le (1:ℂ) (-q^(2*(k+1)))
      simp only [norm_one, norm_neg, sub_neg_eq_add] at h
      have hqk : ‖q^(2*(k+1))‖ ≤ ‖q‖^2 := by
        rw [norm_pow]
        exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (by omega)
      linarith
  have hdenpos' : 0 < ‖1 + q^(2*k)‖ := lt_of_lt_of_le hdenpos hden
  calc ‖2 * e948c q k / (1 + q^(2*k))‖
      = 2 * ‖e948c q k‖ / ‖1 + q^(2*k)‖ := by rw [norm_div, norm_mul]; norm_num
    _ ≤ 2 * ‖e948c q k‖ / (1 - ‖q‖^2) := by
        exact div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (norm_nonneg _)) hdenpos hden
    _ = (2/(1-‖q‖^2)) * ‖e948c q k‖ := by ring

/-- Termwise identity for the `G(-1)` series. -/
lemma e948_gterm_neg_one (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    2 * e948c q (n+1) / (1 + q^(2*(n+1))) =
      2 * (q^(((n+1)^2)+2*(n+1)) /
        (qPoch (q^2) (q^2) n * (1 - q^(4*(n+1))))) := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hP : qPoch (q^2) (q^2) (n+1) = qPoch (q^2) (q^2) n * (1 - q^(2*(n+1))) := by
    simp only [qPoch, Finset.prod_range_succ]
    congr 1
    rw [show (q^2)^n = q^(2*n) by rw [← pow_mul],
      show 2*(n+1) = 2*n + 2 by ring, pow_add]
    ring
  have hfac : 1 - q^(2*(n+1)) ≠ 0 := by
    intro hz
    have hn := congrArg norm (sub_eq_zero.mp hz).symm
    rw [norm_one, norm_pow] at hn
    have hlt : ‖q‖ ^ (2*(n+1)) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  have hfac2 : 1 + q^(2*(n+1)) ≠ 0 := by
    intro hz
    have h1 : q^(2*(n+1)) = -1 := by linear_combination hz
    have hn := congrArg norm h1
    rw [norm_neg, norm_one, norm_pow] at hn
    have hlt : ‖q‖ ^ (2*(n+1)) < 1 := pow_lt_one₀ (norm_nonneg q) hq (by omega)
    linarith
  have hPne : qPoch (q^2) (q^2) n ≠ 0 := e948_qPoch_ne_zero _ _ hq2 hq2 n
  have h4 : 1 - q^(4*(n+1)) = (1 - q^(2*(n+1))) * (1 + q^(2*(n+1))) := by
    rw [show 4*(n+1) = 2*(n+1) + 2*(n+1) by ring, pow_add]; ring
  unfold e948c e948d
  rw [hP, h4]
  field_simp [hPne, hfac, hfac2]
  rw [← pow_add, show 2*(n+1) + (n+1)*(n+1) = ((n+1)^2) + 2*(n+1) by ring]

/-- `G(-1) = 1 + 2 ∑ q^{(n+1)^2+2(n+1)}/((q^2;q^2)_n(1-q^{4(n+1)}))`. -/
lemma e948G_neg_one (q : ℂ) (hq : ‖q‖ < 1) :
    e948G q (-1) = 1 + 2 * (∑' n : ℕ,
      q^(((n+1)^2)+2*(n+1)) / (qPoch (q^2) (q^2) n * (1 - q^(4*(n+1))))) := by
  have hsum := e948G_neg_one_summable q hq
  have h0 : e948c q 0 = 1 := by simp [e948c, e948d, qPoch]
  have hsplit := hsum.tsum_eq_zero_add
  rw [e948G]
  rw [show (fun k : ℕ => e948c q k * (1 - (-1:ℂ)) / (1 - (-1:ℂ) * q^(2*k)))
        = fun k : ℕ => 2 * e948c q k / (1 + q^(2*k)) from funext (by intro k; ring)]
  rw [hsplit]
  have hf0 : 2 * e948c q 0 / (1 + q^(2*0)) = 1 := by
    rw [h0]; norm_num
  rw [hf0]
  have ht : ∀ n : ℕ, 2 * e948c q (n+1) / (1 + q^(2*(n+1))) =
      2 * (q^(((n+1)^2)+2*(n+1)) /
        (qPoch (q^2) (q^2) n * (1 - q^(4*(n+1))))) :=
    e948_gterm_neg_one q hq
  rw [show (∑' n : ℕ, 2 * e948c q (n+1) / (1 + q^(2*(n+1)))) =
      2 * (∑' n : ℕ, q^(((n+1)^2)+2*(n+1)) /
        (qPoch (q^2) (q^2) n * (1 - q^(4*(n+1))))) from by
    rw [← tsum_mul_left]
    exact tsum_congr ht]

/-- `H(-1) = (-q;q^2)_∞ · g(1)`. -/
lemma e948H_neg_one (q : ℂ) (hq : ‖q‖ < 1) :
    e948H q (-1) = qPochInf (-q) (q^2) * ch09G q 1 := by
  have hq2 : ‖q^2‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1q : (1+q : ℂ) ≠ 0 := by
    intro hz
    have h1 : q = -1 := by linear_combination hz
    have hn := congrArg norm h1
    rw [norm_neg, norm_one] at hn
    linarith
  have hterm : ∀ n : ℕ, e948T q (-1) n =
      (1+q) * (q^(n*(2*n+1)) / (qPoch (-q) q (2*n+1))) := by
    intro n
    have hA : qPoch (-q^3) (q^2) n * qPoch (-q^2) (q^2) n ≠ 0 := by
      apply mul_ne_zero
      · exact e948_qPoch_ne_zero (-q^3) (q^2)
          (by rw [norm_neg, norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) hq2 n
      · exact e948_qPoch_ne_zero (-q^2) (q^2) (by rw [norm_neg]; exact hq2) hq2 n
    unfold e948T
    have hneg : (-(-1 : ℂ))^n = 1 := by simp
    have harg : (-1 : ℂ) * q^2 = -q^2 := by ring
    have hexp : 2*n*n+n = n*(2*n+1) := by ring
    rw [hneg, one_mul, harg, hexp, e948_qPoch_odd_product q n]
    field_simp [h1q, hA]
  have hsum_eq : (∑' n : ℕ, e948T q (-1) n) =
      (1+q) * (∑' n : ℕ, q^(n*(2*n+1)) / (qPoch (-q) q (2*n+1))) := by
    rw [← tsum_mul_left]
    exact tsum_congr hterm
  obtain ⟨-, -, hg⟩ := entry_9_4_3 q hq
  rw [e948H, hsum_eq, hg]
  rw [← mul_assoc, e948_prod_shift q hq]

end
end RamanujanLostNotebook.PartI


