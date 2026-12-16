-- Prove2me | Definitions.hex_df.hex_d2.Def_RNotes_PartII_Chapter06_Entry_6_5_2_Proof
-- name    : RNotes_PartII_Chapter06_Entry_6_5_2_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T03:00:35.574134+00:00
-- url     : https://prove2.me/theorems/dfd2bf3f-5267-553a-9d1e-4aad3fa38729
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_5_2_Proof
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_5_2_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 52 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_5_2_Proof of the rnote repository at ff7e780a.

import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_cd.hex_c4.Def_RNotes_Upstream_QuintupleProduct
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_24.hex_b9.Def_RNotes_PartII_Chapter01_Entry_1_7_6
import Definitions.hex_54.hex_46.Def_RNotes_PartII_Chapter06_Entry_6_5_2

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 6.5.2 — proof core (even/odd `j`-averaging + theta products)

Route (printed pp. 137--139): let `j(q) := Σ qⁿ/(q²;q²)ₙ = 1/(q;q²)_∞`.
For `c(q) := Σ qⁿ/(q;q)_{2n}` the even indices filter to the average
`c(q²) = (1/2)(j(q)+j(−q))`, which Jacobi's triple product evaluates to
`f(q¹⁰,q⁶)/f(−q²)`, i.e. (6.5.8) after `q² ↦ q`.  The odd part
`q·d(q²) = (1/2)(j(q)−j(−q))` evaluates to `q·f(q²,q¹⁴)/f(−q²)`, i.e.
(6.5.10).  The θ-product reductions of `f(q⁵,q³)/f(−q)` and `f(q⁷,q)/f(−q)`
to the two-sided lanes (6.5.7)/(6.5.9) are the quintuple-product bridges.

This file builds the foundational summability and the `j`-series identity;
the higher product/θ bridges live in companion files.
-/

namespace RNotes.PartII.Chapter06.Entry_6_5_2

open RNotes
open scoped BigOperators

noncomputable section

/-! ## A. Left-hand series: summability and basic facts -/

/-- `c(q) = Σ qⁿ/(q;q)_{2n}` : the (6.5.7)/(6.5.8) left series. -/
noncomputable def cSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, Entry_6_5_2.firstLeftTerm q n

/-- `d(q) = Σ qⁿ/(q;q)_{2n+1}` : the (6.5.9)/(6.5.10) left series. -/
noncomputable def dSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, Entry_6_5_2.secondLeftTerm q n

/-- `j(q) = Σ qⁿ/(q²;q²)ₙ`.  The even/odd averaging kernel for this entry. -/
noncomputable def jTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / Upstream.finiteQPoch (q ^ 2) (q ^ 2) n

/-- `j(q) = Σ qⁿ/(q²;q²)ₙ`. -/
noncomputable def jSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, jTerm q n

/-- The norm power bound for `‖q‖`: `‖q‖^n`. -/
private theorem norm_pow_n (q : ℂ) (n : ℕ) : ‖q ^ n‖ = ‖q‖ ^ n := by
  exact norm_pow q n

/-- `qⁿ/(q;q)_{2n}` is absolutely summable on the chapter disk. -/
private theorem firstLeftTerm_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Entry_6_5_2.firstLeftTerm q) := by
  have hinf : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch q q hq
      (fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q
        (by simpa using hq) hq n)
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hinf
  have hscore : Summable (fun n : ℕ => ‖q‖ ^ n * C) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C
  apply Summable.of_norm_bounded hscore
  intro n
  unfold Entry_6_5_2.firstLeftTerm
  rw [div_eq_mul_inv, norm_mul, norm_pow_n q n]
  exact mul_le_mul rfl.le (hC (2 * n)) (norm_nonneg _) (by positivity)

/-- `qⁿ/(q;q)_{2n+1}` is absolutely summable on the chapter disk. -/
private theorem secondLeftTerm_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (Entry_6_5_2.secondLeftTerm q) := by
  have hinf : RNotes.qPochhammerInfinity q q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch q q hq
      (fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one q q
        (by simpa using hq) hq n)
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hinf
  have hscore : Summable (fun n : ℕ => ‖q‖ ^ n * C) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C
  apply Summable.of_norm_bounded hscore
  intro n
  unfold Entry_6_5_2.secondLeftTerm
  rw [div_eq_mul_inv, norm_mul, norm_pow_n q n]
  exact mul_le_mul rfl.le (hC (2 * n + 1)) (norm_nonneg _) (by positivity)

/-- `jTerm q` is absolutely summable on the chapter disk `‖q‖ < 1`. -/
private theorem jTerm_summable (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => jTerm q n) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hinf : RNotes.qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (q ^ 2) (q ^ 2) hq2
      (fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 2)
        (by simpa using hq2) hq2 n)
  obtain ⟨C, hC⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hq2 hinf
  have hscore : Summable (fun n : ℕ => ‖q‖ ^ n * C) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_right C
  apply Summable.of_norm_bounded hscore
  intro n
  unfold jTerm
  rw [div_eq_mul_inv, norm_mul, norm_pow_n q n]
  exact mul_le_mul rfl.le (hC n) (norm_nonneg _) (by positivity)

/-- The `n = 0` term of `1/(q;q²)_∞`. -/
private theorem jSeries_eq : jSeries q = ∑' n : ℕ, jTerm q n := rfl

/-! ## B. The `j`-series identity `j(q) = 1/(q;q²)_∞` (6.5.11) -/

/-- `(0;q)_n = 1`. -/
private theorem finiteQPoch_zero_param (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch 0 q n = 1 := by
  induction n with
  | zero => simp [Upstream.finiteQPoch]
  | succ n ih =>
      rw [Upstream.finiteQPoch_succ, ih]
      ring

/-- `(0;q)_∞ = 1`. -/
private theorem qPochhammerInfinity_zero (q : ℂ) :
    qPochhammerInfinity 0 q = 1 := by
  unfold qPochhammerInfinity
  simp [qPochhammerFactor]

/-- The analytic q-binomial series with `a = 0` is exactly `j`. -/
private theorem qBinom_zero_eq_jSeries (q : ℂ) :
    RNotes.qBinomialSeries 0 (q ^ 2) q = jSeries q := by
  unfold RNotes.qBinomialSeries jSeries
  apply tsum_congr
  intro n
  unfold RNotes.qBinomialTerm RNotes.qBinomialCoefficient jTerm
  rw [finiteQPoch_zero_param]
  rw [div_eq_mul_inv]
  ring

/-- `j(q) = Σ qⁿ/(q²;q²)ₙ = 1/(q;q²)_∞`, identity (6.5.11). -/
private theorem jSeries_eq_one_div (q : ℂ) (hq : ‖q‖ < 1) :
    jSeries q = 1 / qPochhammerInfinity q (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hb := RNotes.qBinomialTheorem 0 (q ^ 2) q hq2 hq
  calc
    jSeries q = RNotes.qBinomialSeries 0 (q ^ 2) q := (qBinom_zero_eq_jSeries q).symm
    _ = RNotes.qPochhammerInfinity (0 * q) (q ^ 2) /
        RNotes.qPochhammerInfinity q (q ^ 2) := hb
    _ = 1 / qPochhammerInfinity q (q ^ 2) := by
      simp [qPochhammerInfinity_zero]

/-! ## C. `c(q²)` even/odd decomposition `c(q²) = (1/2)(j(q)+j(−q))` -/

/-- `c(q²) = Σ q^{2m}/(q²;q²)_{2m}` is the even-indexed `j`-series. -/
private theorem cSeries_sq_eq_even_j (q : ℂ) :
    cSeries (q ^ 2) = ∑' m : ℕ, jTerm q (2 * m) := by
  unfold cSeries Entry_6_5_2.firstLeftTerm jTerm
  apply tsum_congr
  intro n
  rw [← pow_mul]

/-- The even indices of `j(−q)` equal those of `j(q)`. -/
private theorem jTerm_neg_even (q : ℂ) (m : ℕ) :
    jTerm (-q) (2 * m) = jTerm q (2 * m) := by
  unfold jTerm
  have hpq : (-q) ^ 2 = q ^ 2 := by ring
  have hden : Upstream.finiteQPoch ((-q) ^ 2) ((-q) ^ 2) (2 * m) =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * m) := by
    rw [hpq]
  have hnum : (-q) ^ (2 * m) = q ^ (2 * m) := by
    rw [neg_pow]
    have h1 : (-1 : ℂ) ^ (2 * m) = 1 := by
      rw [pow_mul]
      norm_num
    simp [h1]
  rw [hden, hnum]

/-- The odd indices of `j(−q)` are the negatives of those of `j(q)`. -/
private theorem jTerm_neg_odd (q : ℂ) (m : ℕ) :
    jTerm (-q) (2 * m + 1) = -jTerm q (2 * m + 1) := by
  unfold jTerm
  have hpq : (-q) ^ 2 = q ^ 2 := by ring
  have hden : Upstream.finiteQPoch ((-q) ^ 2) ((-q) ^ 2) (2 * m + 1) =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (2 * m + 1) := by
    rw [hpq]
  have hnum : (-q) ^ (2 * m + 1) = -q ^ (2 * m + 1) := by
    rw [neg_pow]
    have h1 : (-1 : ℂ) ^ (2 * m + 1) = -1 := by
      rw [pow_add]
      have h2 : (-1 : ℂ) ^ (2 * m) = 1 := by
        rw [pow_mul]
        norm_num
      rw [h2]
      norm_num
    simp [h1]
  rw [hden, hnum]
  ring

/-- `c(q²) = (1/2)(j(q)+j(−q))` on the chapter disk. -/
private theorem cSeries_sq_eq_half_sum (q : ℂ) (hq : ‖q‖ < 1) :
    cSeries (q ^ 2) = (1 / 2 : ℂ) * (jSeries q + jSeries (-q)) := by
  have hsnA := jTerm_summable q hq
  have hsnNeg := jTerm_summable (-q) (by simpa using hq)
  have he : Summable (fun n : ℕ => jTerm q (2 * n)) :=
    hsnA.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => jTerm q (2 * n + 1)) :=
    hsnA.comp_injective (fun _ _ h => by omega)
  have heN : Summable (fun n : ℕ => jTerm (-q) (2 * n)) :=
    hsnNeg.comp_injective (fun _ _ h => by omega)
  have hoN : Summable (fun n : ℕ => jTerm (-q) (2 * n + 1)) :=
    hsnNeg.comp_injective (fun _ _ h => by omega)
  have hsplitA : jSeries q =
      (∑' n : ℕ, jTerm q (2 * n)) + (∑' n : ℕ, jTerm q (2 * n + 1)) := by
    exact (tsum_even_add_odd he ho).symm
  have hsplitN : jSeries (-q) =
      (∑' n : ℕ, jTerm (-q) (2 * n)) + (∑' n : ℕ, jTerm (-q) (2 * n + 1)) := by
    exact (tsum_even_add_odd heN hoN).symm
  have hEN : (∑' n : ℕ, jTerm (-q) (2 * n)) = ∑' n : ℕ, jTerm q (2 * n) := by
    exact tsum_congr (jTerm_neg_even q)
  have hON : (∑' n : ℕ, jTerm (-q) (2 * n + 1)) =
      -∑' n : ℕ, jTerm q (2 * n + 1) := by
    rw [← tsum_neg]
    exact tsum_congr (jTerm_neg_odd q)
  -- j(q)+j(-q) = 2·(even part); then (1/2)·that = even part
  have hsum2 : jSeries q + jSeries (-q) =
      2 * ∑' n : ℕ, jTerm q (2 * n) := by
    rw [hsplitA, hsplitN, hEN, hON]
    ring_nf
  have hcore : (1 / 2 : ℂ) * (jSeries q + jSeries (-q)) =
      ∑' n : ℕ, jTerm q (2 * n) := by
    rw [hsum2]
    ring_nf
  -- c(q²) = even part
  rw [cSeries_sq_eq_even_j, hcore]

/-! ## C'. `q·d(q²)` odd decomposition `q·d(q²) = (1/2)(j(q)−j(−q))` -/

/-- `q·d(q²) = Σ q^{2m+1}/(q²;q²)_{2m+1}` is the odd-indexed `j`-series. -/
private theorem q_mul_dSeries_sq_eq_odd_j (q : ℂ) :
    q * dSeries (q ^ 2) = ∑' m : ℕ, jTerm q (2 * m + 1) := by
  unfold dSeries Entry_6_5_2.secondLeftTerm jTerm
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [← pow_mul]
  ring_nf

/-- `(1/2)(j(q)−j(−q)) = Σₘ jTerm q (2m+1)` on the chapter disk. -/
private theorem jSeries_sub_self_neg_odd (q : ℂ) (hq : ‖q‖ < 1) :
    (1 / 2 : ℂ) * (jSeries q - jSeries (-q)) =
      ∑' n : ℕ, jTerm q (2 * n + 1) := by
  have hsnA := jTerm_summable q hq
  have hsnNeg := jTerm_summable (-q) (by simpa using hq)
  have he : Summable (fun n : ℕ => jTerm q (2 * n)) :=
    hsnA.comp_injective (fun _ _ h => by omega)
  have ho : Summable (fun n : ℕ => jTerm q (2 * n + 1)) :=
    hsnA.comp_injective (fun _ _ h => by omega)
  have heN : Summable (fun n : ℕ => jTerm (-q) (2 * n)) :=
    hsnNeg.comp_injective (fun _ _ h => by omega)
  have hoN : Summable (fun n : ℕ => jTerm (-q) (2 * n + 1)) :=
    hsnNeg.comp_injective (fun _ _ h => by omega)
  have hsplitA : jSeries q =
      (∑' n : ℕ, jTerm q (2 * n)) + (∑' n : ℕ, jTerm q (2 * n + 1)) := by
    exact (tsum_even_add_odd he ho).symm
  have hsplitN : jSeries (-q) =
      (∑' n : ℕ, jTerm (-q) (2 * n)) + (∑' n : ℕ, jTerm (-q) (2 * n + 1)) := by
    exact (tsum_even_add_odd heN hoN).symm
  have hEN : (∑' n : ℕ, jTerm (-q) (2 * n)) = ∑' n : ℕ, jTerm q (2 * n) := by
    exact tsum_congr (jTerm_neg_even q)
  have hON : (∑' n : ℕ, jTerm (-q) (2 * n + 1)) =
      -∑' n : ℕ, jTerm q (2 * n + 1) := by
    rw [← tsum_neg]
    exact tsum_congr (jTerm_neg_odd q)
  have hsum2 : jSeries q - jSeries (-q) =
      2 * ∑' n : ℕ, jTerm q (2 * n + 1) := by
    rw [hsplitA, hsplitN, hEN, hON]
    ring_nf
  rw [hsum2]
  ring_nf

/-- `q·d(q²) = (1/2)(j(q)−j(−q))` on the chapter disk. -/
private theorem qMul_dSeries_sq_eq_half_sub (q : ℂ) (hq : ‖q‖ < 1) :
    q * dSeries (q ^ 2) = (1 / 2 : ℂ) * (jSeries q - jSeries (-q)) := by
  rw [q_mul_dSeries_sq_eq_odd_j, jSeries_sub_self_neg_odd q hq]

/-! ## D. Product bridges: `(q;q²)∞ f(q,q³) = (q²;q²)∞` and the negative twin -/

/-- `‖qⁱ‖ < 1` for `i ≠ 0`. -/
private theorem norm_pow_lt_one (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

/-- `(q;q²)∞ · f(q,q³) = (q²;q²)∞`, identity A1. -/
theorem poch_mul_thetaProduct_q_q3
    (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (q ^ 2) *
        ramanujanThetaProduct q (q ^ 3) =
      qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have hq8 : ‖q ^ 8‖ < 1 := norm_pow_lt_one q hq 8 (by norm_num)
  have hsplit_q := qPochhammerInfinity_even_odd q (q ^ 2) hq2
  have hsplit_q2 := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) hq2
  have hpair_q := qPochhammerInfinity_mul_neg q (q ^ 4) hq4
  have hpair_q3 := qPochhammerInfinity_mul_neg (q ^ 3) (q ^ 4) hq4
  have h_eo_q4 := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 4) hq4
  have hsplit_q' :
      qPochhammerInfinity q (q ^ 2) =
        qPochhammerInfinity q (q ^ 4) *
          qPochhammerInfinity (q ^ 3) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show q * q ^ 2 = q ^ 3 by ring] using hsplit_q
  have hsplit_q2' :
      qPochhammerInfinity (q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show q ^ 2 * q ^ 2 = q ^ 4 by ring] using hsplit_q2
  have hpair_q' :
      qPochhammerInfinity q (q ^ 4) *
          qPochhammerInfinity (-q) (q ^ 4) =
        qPochhammerInfinity (q ^ 2) (q ^ 8) := by
    simpa [show (q ^ 4) ^ 2 = q ^ 8 by ring] using hpair_q
  have hpair_q3' :
      qPochhammerInfinity (q ^ 3) (q ^ 4) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 4) =
        qPochhammerInfinity (q ^ 6) (q ^ 8) := by
    simpa [show (q ^ 3) ^ 2 = q ^ 6 by ring,
      show (q ^ 4) ^ 2 = q ^ 8 by ring] using hpair_q3
  have h_eo_q4' :
      qPochhammerInfinity (q ^ 2) (q ^ 4) =
        qPochhammerInfinity (q ^ 2) (q ^ 8) *
          qPochhammerInfinity (q ^ 6) (q ^ 8) := by
    simpa [show (q ^ 4) ^ 2 = q ^ 8 by ring,
      show q ^ 2 * q ^ 4 = q ^ 6 by ring] using h_eo_q4
  rw [ramanujanThetaProduct]
  rw [show q * q ^ 3 = q ^ 4 by ring]
  rw [hsplit_q']
  rw [show (-q ^ 3 : ℂ) = -(q ^ 3) by ring]
  rw [show
      (qPochhammerInfinity q (q ^ 4) * qPochhammerInfinity (q ^ 3) (q ^ 4)) *
          (qPochhammerInfinity (-q) (q ^ 4) *
            qPochhammerInfinity (-(q ^ 3)) (q ^ 4) *
            qPochhammerInfinity (q ^ 4) (q ^ 4)) =
        (qPochhammerInfinity q (q ^ 4) * qPochhammerInfinity (-q) (q ^ 4)) *
        (qPochhammerInfinity (q ^ 3) (q ^ 4) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 4)) *
        qPochhammerInfinity (q ^ 4) (q ^ 4) by ring]
  rw [hpair_q', hpair_q3', ← h_eo_q4', hsplit_q2']

/-- `(−q;q²)∞ · f(−q,−q³) = (q²;q²)∞`, identity A2. -/
theorem poch_mul_thetaProduct_negq_negq3
    (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-q) (q ^ 2) *
        ramanujanThetaProduct (-q) (-(q ^ 3)) =
      qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := norm_pow_lt_one q hq 2 (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := norm_pow_lt_one q hq 4 (by norm_num)
  have hs := qPochhammerInfinity_even_odd (-q) (q ^ 2) hq2
  have hsplit_q2 := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 2) hq2
  have hpair_q := qPochhammerInfinity_mul_neg q (q ^ 4) hq4
  have hpair_q3 := qPochhammerInfinity_mul_neg (q ^ 3) (q ^ 4) hq4
  have h_eo_q4 := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 4) hq4
  have hs' :
      qPochhammerInfinity (-q) (q ^ 2) =
        qPochhammerInfinity (-q) (q ^ 4) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show (-q) * q ^ 2 = -(q ^ 3) by ring] using hs
  have hsplit_q2' :
      qPochhammerInfinity (q ^ 2) (q ^ 2) =
        qPochhammerInfinity (q ^ 2) (q ^ 4) *
          qPochhammerInfinity (q ^ 4) (q ^ 4) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show q ^ 2 * q ^ 2 = q ^ 4 by ring] using hsplit_q2
  have hpair_q' :
      qPochhammerInfinity q (q ^ 4) *
          qPochhammerInfinity (-q) (q ^ 4) =
        qPochhammerInfinity (q ^ 2) (q ^ 8) := by
    simpa [show (q ^ 4) ^ 2 = q ^ 8 by ring] using hpair_q
  have hpair_q3' :
      qPochhammerInfinity (q ^ 3) (q ^ 4) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 4) =
        qPochhammerInfinity (q ^ 6) (q ^ 8) := by
    simpa [show (q ^ 3) ^ 2 = q ^ 6 by ring,
      show (q ^ 4) ^ 2 = q ^ 8 by ring] using hpair_q3
  have h_eo_q4' :
      qPochhammerInfinity (q ^ 2) (q ^ 4) =
        qPochhammerInfinity (q ^ 2) (q ^ 8) *
          qPochhammerInfinity (q ^ 6) (q ^ 8) := by
    simpa [show (q ^ 4) ^ 2 = q ^ 8 by ring,
      show q ^ 2 * q ^ 4 = q ^ 6 by ring] using h_eo_q4
  rw [ramanujanThetaProduct]
  rw [show (-q) * (-(q ^ 3)) = q ^ 4 by ring]
  rw [show -(-q) = q by ring, show -(-(q ^ 3)) = q ^ 3 by ring]
  rw [hs']
  rw [show
      (qPochhammerInfinity (-q) (q ^ 4) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 4)) *
          (qPochhammerInfinity q (q ^ 4) *
            qPochhammerInfinity (q ^ 3) (q ^ 4) *
            qPochhammerInfinity (q ^ 4) (q ^ 4)) =
        (qPochhammerInfinity q (q ^ 4) *
          qPochhammerInfinity (-q) (q ^ 4)) *
        (qPochhammerInfinity (q ^ 3) (q ^ 4) *
          qPochhammerInfinity (-(q ^ 3)) (q ^ 4)) *
        qPochhammerInfinity (q ^ 4) (q ^ 4) by ring]
  rw [hpair_q', hpair_q3', ← h_eo_q4', hsplit_q2']

/-! ## E. The even `f`-average: `(1/2)(f(q,q³)+f(-q,-q³)) = f(q¹⁰,q⁶)` -/

/-- Integers parametrize the even integers by `n -> 2n`. -/
private noncomputable def evenIntEquiv : ℤ ≃ {k : ℤ // Even k} :=
  Equiv.ofBijective
    (fun n : ℤ =>
      (⟨2 * n, ⟨n, by omega⟩⟩ : {k : ℤ // Even k}))
    ⟨by
      intro m n h
      have hval := congrArg Subtype.val h
      dsimp at hval
      omega,
    by
      rintro ⟨k, ⟨n, hn⟩⟩
      refine ⟨n, ?_⟩
      apply Subtype.ext
      dsimp
      omega⟩

/-- Simultaneously negating the two parameters `(q,q³)` leaves every even
theta term unchanged.  This is `thetaTerm_neg_even` specialised to the
second-parameter relation `z·q' = q³` (i.e. `z = q`, `q' = q²`). -/
private theorem qTerm_neg_even (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-q) (-(q ^ 3)) (2 * n) =
      ramanujanThetaTerm q (q ^ 3) (2 * n) := by
  have h :=
    RNotes.PartII.Chapter01.Entry_1_7_6.thetaTerm_neg_even (q ^ 2) q n
  convert h using 1 <;> (try rfl) <;> ring

/-- Simultaneously negating the two parameters `(q,q³)` negates every odd
theta term.  This is `thetaTerm_neg_odd` specialised to `z = q`, `q' = q²`. -/
private theorem qTerm_neg_odd (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm (-q) (-(q ^ 3)) (2 * n + 1) =
      -ramanujanThetaTerm q (q ^ 3) (2 * n + 1) := by
  have h :=
    RNotes.PartII.Chapter01.Entry_1_7_6.thetaTerm_neg_odd (q ^ 2) q n
  convert h using 1 <;> (try rfl) <;> ring

/-- Exponent identity for the positive even theta index `2n`. -/
private theorem even_exponent (n : ℕ) :
    2 * n + 4 * Nat.choose (2 * n) 2 = 6 * n + 16 * Nat.choose n 2 := by
  have h1 := RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq (2 * n)
  have h2 := RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  nlinarith

/-- Exponent identity for the negative even theta index `-2(n+1)`. -/
private theorem even_exponent_neg (n : ℕ) :
    3 * (2 * (n + 1)) + 4 * Nat.choose (2 * (n + 1)) 2 =
      10 * (n + 1) + 16 * Nat.choose (n + 1) 2 := by
  have h1 :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq (2 * (n + 1))
  have h2 := RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq (n + 1)
  nlinarith

/-- At every even integer `2n` the `(q,q³)` theta term has total `q`-exponent
`8n²−2n`, matching the term of `f(q¹⁰,q⁶)` at `−n`.  Proven for each integer
`n` by reducing to the natural/negative triangular exponents. -/
private theorem qTerm_even_eq_thetaQ10Q6 (q : ℂ) (n : ℤ) :
    ramanujanThetaTerm q (q ^ 3) (2 * n) =
      ramanujanThetaTerm (q ^ 10) (q ^ 6) (-n) := by
  cases n with
  | ofNat n =>
      change ramanujanThetaTerm q (q ^ 3) ((2 * n : ℕ) : ℤ) =
        ramanujanThetaTerm (q ^ 10) (q ^ 6) (-(n : ℤ))
      rw [ramanujanThetaTerm_natCast, ramanujanThetaTerm_neg_natCast]
      unfold thetaNatTerm
      rw [show q * q ^ 3 = q ^ 4 by ring,
        show q ^ 10 * q ^ 6 = q ^ 16 by ring,
        ← pow_mul q 6 n,
        ← pow_mul q 4 (Nat.choose (2 * n) 2),
        ← pow_mul q 16 (Nat.choose n 2)]
      calc
        q ^ (2 * n) * q ^ (4 * Nat.choose (2 * n) 2) =
            q ^ (2 * n + 4 * Nat.choose (2 * n) 2) := by rw [pow_add]
        _ = q ^ (6 * n + 16 * Nat.choose n 2) := by
          rw [even_exponent]
        _ = q ^ (6 * n) * q ^ (16 * Nat.choose n 2) := by rw [pow_add]
  | negSucc n =>
      change ramanujanThetaTerm q (q ^ 3) (-((2 * (n + 1) : ℕ) : ℤ)) =
        ramanujanThetaTerm (q ^ 10) (q ^ 6) ((n + 1 : ℕ) : ℤ)
      rw [ramanujanThetaTerm_neg_natCast, ramanujanThetaTerm_natCast]
      unfold thetaNatTerm
      rw [show q * q ^ 3 = q ^ 4 by ring,
        show q ^ 10 * q ^ 6 = q ^ 16 by ring,
        ← pow_mul q 3 (2 * (n + 1)),
        ← pow_mul q 4 (Nat.choose (2 * (n + 1)) 2),
        ← pow_mul q 10 (n + 1),
        ← pow_mul q 16 (Nat.choose (n + 1) 2)]
      calc
        q ^ (3 * (2 * (n + 1))) * q ^ (4 * Nat.choose (2 * (n + 1)) 2) =
            q ^ (3 * (2 * (n + 1)) +
              4 * Nat.choose (2 * (n + 1)) 2) := by rw [pow_add]
        _ = q ^ (10 * (n + 1) + 16 * Nat.choose (n + 1) 2) := by
          rw [even_exponent_neg]
        _ = q ^ (10 * (n + 1)) * q ^ (16 * Nat.choose (n + 1) 2) := by
          rw [pow_add]

/-- The even part of the `(q,q³)` theta series equals `f(q¹⁰,q⁶)`. -/
private theorem evenPart_eq_thetaQ10Q6 (q : ℂ) :
    (∑' n : ℤ, ramanujanThetaTerm q (q ^ 3) (2 * n)) =
      ramanujanTheta (q ^ 10) (q ^ 6) := by
  rw [ramanujanTheta]
  rw [← (Equiv.neg ℤ).tsum_eq (ramanujanThetaTerm (q ^ 10) (q ^ 6))]
  exact tsum_congr (qTerm_even_eq_thetaQ10Q6 q)

/-- `(1/2)(f(q,q³)+f(-q,-q³)) = f(q¹⁰,q⁶)`, the even average of the two
square-root theta series. -/
private theorem theta_even_average (q : ℂ) (hq : ‖q‖ < 1) :
    (1 / 2 : ℂ) *
        (ramanujanTheta q (q ^ 3) + ramanujanTheta (-q) (-(q ^ 3))) =
      ramanujanTheta (q ^ 10) (q ^ 6) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hfirst : ThetaSummable q (q ^ 3) := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [show q * q ^ 3 = q ^ 4 by ring] using hq4
  have hsecond : ThetaSummable (-q) (-(q ^ 3)) := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [show (-q) * (-(q ^ 3)) = q ^ 4 by ring] using hq4
  let g : ℤ → ℂ := fun k =>
    ramanujanThetaTerm q (q ^ 3) k + ramanujanThetaTerm (-q) (-(q ^ 3)) k
  have hg : Summable g := hfirst.add hsecond
  let evenSet : Set ℤ := {k | Even k}
  have hsplit := hg.tsum_subtype_add_tsum_subtype_compl evenSet
  have heven :
      (∑' k : {k : ℤ // k ∈ evenSet}, g k) =
        2 * (∑' n : ℤ, ramanujanThetaTerm q (q ^ 3) (2 * n)) := by
    calc
      (∑' k : {k : ℤ // k ∈ evenSet}, g k) =
          ∑' n : ℤ, g (2 * n) := by
        first | exact (evenIntEquiv.tsum_eq (fun k : {k : ℤ // k ∈ evenSet} => g k)).symm
              | (have hsimpa_aux := (evenIntEquiv.tsum_eq (fun k : {k : ℤ // k ∈ evenSet} => g k)).symm; simp [evenSet] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := (evenIntEquiv.tsum_eq (fun k : {k : ℤ // k ∈ evenSet} => g k)).symm; simp [evenSet] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta evenSet; simpa [evenSet] using (evenIntEquiv.tsum_eq (fun k : {k : ℤ // k ∈ evenSet} => g k)).symm)
              | simpa [evenSet] using (evenIntEquiv.tsum_eq (fun k : {k : ℤ // k ∈ evenSet} => g k)).symm
      _ = ∑' n : ℤ,
          (2 * ramanujanThetaTerm q (q ^ 3) (2 * n)) := by
        apply tsum_congr
        intro n
        dsimp [g]
        rw [qTerm_neg_even]
        ring
      _ = 2 * ∑' n : ℤ, ramanujanThetaTerm q (q ^ 3) (2 * n) := by
        rw [tsum_mul_left]
  have hodd :
      (∑' k : {k : ℤ // k ∈ evenSetᶜ}, g k) = 0 := by
    have hterm : ∀ k : {k : ℤ // k ∈ evenSetᶜ}, g k = 0 := by
      rintro ⟨k, hk⟩
      have hnotEven : ¬Even k := by
        simpa [evenSet] using hk
      rcases Int.even_or_odd k with ⟨n, hn⟩ | hodd'
      · exact (hnotEven ⟨n, hn⟩).elim
      · rcases hodd' with ⟨n, hn⟩
        dsimp [g]
        rw [hn, qTerm_neg_odd]
        ring
    calc
      (∑' k : {k : ℤ // k ∈ evenSetᶜ}, g k) =
          ∑' _k : {k : ℤ // k ∈ evenSetᶜ}, (0 : ℂ) :=
        tsum_congr hterm
      _ = 0 := tsum_zero
  rw [heven, hodd, add_zero] at hsplit
  have hsum : ramanujanTheta q (q ^ 3) + ramanujanTheta (-q) (-(q ^ 3)) =
      ∑' n : ℤ, g n := by
    rw [ramanujanTheta, ramanujanTheta]
    exact (hfirst.tsum_add hsecond).symm
  rw [hsum]
  rw [← hsplit]
  rw [← evenPart_eq_thetaQ10Q6]
  ring

/-! ## E'. The odd `f`-difference -/

/-- `f(q,q³) - f(-q,-q³) = 2q f(q²,q¹⁴)`, the odd projection at `(q,q³)`. -/
private theorem theta_odd_difference (q : ℂ) (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 3) - ramanujanTheta (-q) (-(q ^ 3)) =
      2 * q * ramanujanTheta (q ^ 2) (q ^ 14) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h :=
    RNotes.PartII.Chapter01.Entry_1_7_6.theta_odd_projection
      (q ^ 2) q hq2 (by ring)
  -- h : ramanujanTheta q (q * q ^ 2) - ramanujanTheta (-q) (-q * q ^ 2)
  --     = 2 * q * ramanujanTheta (q ^ 2) ((q ^ 2) ^ 7)
  rw [show q * q ^ 2 = q ^ 3 by ring] at h
  rw [show -q * q ^ 2 = -(q ^ 3) by ring] at h
  rw [show (q ^ 2) ^ 7 = q ^ 14 by ring_nf] at h
  exact h

/-- `(1/2)(f(q,q³)-f(-q,-q³)) = q·f(q²,q¹⁴)`. -/
private theorem theta_odd_difference_half (q : ℂ) (hq : ‖q‖ < 1) :
    (1 / 2 : ℂ) * (ramanujanTheta q (q ^ 3) - ramanujanTheta (-q) (-(q ^ 3))) =
      q * ramanujanTheta (q ^ 2) (q ^ 14) := by
  rw [theta_odd_difference q hq]
  ring

/-! ## F. Jacobi-product bridges from the reciprocals -/

/-- `(q²;q²)∞ ≠ 0` on the chapter disk. -/
private theorem q2Pochhammer_inf_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 2) hq2 hq2

/-- `(q;q²)∞ ≠ 0` on the chapter disk. -/
private theorem qPochhammer_inf_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q (q ^ 2) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2

/-- `(-q;q²)∞ ≠ 0` on the chapter disk. -/
private theorem negQPochhammer_inf_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity (-q) (q ^ 2) ≠ 0 := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) (q ^ 2) (by simpa using hq) hq2

/-- `f(q,q³) = (q²;q²)∞ / (q;q²)∞`, the bridge A1 in theta form. -/
private theorem reciprocal_pos_eq_theta_div (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    1 / qPochhammerInfinity q (q ^ 2) =
      ramanujanTheta q (q ^ 3) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden1 : qPochhammerInfinity q (q ^ 2) ≠ 0 := qPochhammer_inf_ne_zero q hq
  have hden2 : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 := q2Pochhammer_inf_ne_zero q hq
  have htp : ramanujanTheta q (q ^ 3) =
      ramanujanThetaProduct q (q ^ 3) := by
    apply ramanujanTheta_eq_thetaProduct q (q ^ 3) hq0 (pow_ne_zero 3 hq0)
    simpa [show q * q ^ 3 = q ^ 4 by ring] using hq4
  have hA := poch_mul_thetaProduct_q_q3 q hq
  rw [← htp] at hA
  have hr :
      ramanujanTheta q (q ^ 3) / qPochhammerInfinity (q ^ 2) (q ^ 2) =
        1 / qPochhammerInfinity q (q ^ 2) := by
    field_simp [hden1, hden2]
    rw [mul_comm]
    exact hA
  exact hr.symm

/-- `f(-q,-q³) = (q²;q²)∞ / (-q;q²)∞`, the bridge A2 in theta form. -/
private theorem reciprocal_neg_eq_theta_div (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    1 / qPochhammerInfinity (-q) (q ^ 2) =
      ramanujanTheta (-q) (-(q ^ 3)) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden1 : qPochhammerInfinity (-q) (q ^ 2) ≠ 0 := negQPochhammer_inf_ne_zero q hq
  have hden2 : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 := q2Pochhammer_inf_ne_zero q hq
  have htp : ramanujanTheta (-q) (-(q ^ 3)) =
      ramanujanThetaProduct (-q) (-(q ^ 3)) := by
    apply ramanujanTheta_eq_thetaProduct (-q) (-(q ^ 3))
      (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr (pow_ne_zero 3 hq0))
    simpa [show (-q) * (-(q ^ 3)) = q ^ 4 by ring] using hq4
  have hA := poch_mul_thetaProduct_negq_negq3 q hq
  rw [← htp] at hA
  have hr :
      ramanujanTheta (-q) (-(q ^ 3)) / qPochhammerInfinity (q ^ 2) (q ^ 2) =
        1 / qPochhammerInfinity (-q) (q ^ 2) := by
    field_simp [hden1, hden2]
    rw [mul_comm]
    exact hA
  exact hr.symm

/-! ## G. The odd quotient and the `c(q²)`/`d(q²)` theta forms -/

/-- `q·d(q²) = q·f(q²,q¹⁴)/(q²;q²)∞`. -/
private theorem q_mul_d_q2_eq_odd_theta_div (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    q * dSeries (q ^ 2) =
      q * ramanujanTheta (q ^ 2) (q ^ 14) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hc := qMul_dSeries_sq_eq_half_sub q hq
  have hjq := jSeries_eq_one_div q hq
  have hjneg := jSeries_eq_one_div (-q) (by simpa using hq)
  have hrp := reciprocal_pos_eq_theta_div q hq hq0
  have hrn := reciprocal_neg_eq_theta_div q hq hq0
  calc
    q * dSeries (q ^ 2) =
        (1 / 2 : ℂ) * (jSeries q - jSeries (-q)) := hc
    _ = (1 / 2 : ℂ) *
        (1 / qPochhammerInfinity q (q ^ 2) -
          1 / qPochhammerInfinity (-q) (q ^ 2)) := by
      rw [hjq, hjneg, show (-q) ^ 2 = q ^ 2 by ring]
    _ = (1 / 2 : ℂ) *
        (ramanujanTheta q (q ^ 3) / qPochhammerInfinity (q ^ 2) (q ^ 2) -
          ramanujanTheta (-q) (-(q ^ 3)) / qPochhammerInfinity (q ^ 2) (q ^ 2)) := by
      rw [hrp, hrn]
    _ = (1 / 2 : ℂ) *
        (ramanujanTheta q (q ^ 3) - ramanujanTheta (-q) (-(q ^ 3))) /
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      ring
    _ = q * ramanujanTheta (q ^ 2) (q ^ 14) /
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      rw [theta_odd_difference_half q hq]

/-- `d(q²) = f(q²,q¹⁴)/(q²;q²)∞` on `q ≠ 0`. -/
private theorem dSeries_sq_eq_theta_div (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    dSeries (q ^ 2) =
      ramanujanTheta (q ^ 2) (q ^ 14) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have h := q_mul_d_q2_eq_odd_theta_div q hq hq0
  apply (mul_left_cancel₀ hq0)
  simpa [mul_div_assoc] using h

/-- `c(q²) = f(q¹⁰,q⁶)/(q²;q²)∞` (even average). -/
theorem cSeries_sq_eq_theta_div (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    cSeries (q ^ 2) =
      ramanujanTheta (q ^ 10) (q ^ 6) / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
  have hc := cSeries_sq_eq_half_sum q hq
  have hjq := jSeries_eq_one_div q hq
  have hjneg := jSeries_eq_one_div (-q) (by simpa using hq)
  have hrp := reciprocal_pos_eq_theta_div q hq hq0
  have hrn := reciprocal_neg_eq_theta_div q hq hq0
  calc
    cSeries (q ^ 2) =
        (1 / 2 : ℂ) * (jSeries q + jSeries (-q)) := hc
    _ = (1 / 2 : ℂ) *
        (1 / qPochhammerInfinity q (q ^ 2) +
          1 / qPochhammerInfinity (-q) (q ^ 2)) := by
      rw [hjq, hjneg, show (-q) ^ 2 = q ^ 2 by ring]
    _ = (1 / 2 : ℂ) *
        (ramanujanTheta q (q ^ 3) / qPochhammerInfinity (q ^ 2) (q ^ 2) +
          ramanujanTheta (-q) (-(q ^ 3)) /
            qPochhammerInfinity (q ^ 2) (q ^ 2)) := by
      rw [hrp, hrn]
    _ = ((1 / 2 : ℂ) *
        (ramanujanTheta q (q ^ 3) + ramanujanTheta (-q) (-(q ^ 3)))) /
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      ring
    _ = ramanujanTheta (q ^ 10) (q ^ 6) /
          qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      rw [theta_even_average q hq]

/-! ## H. phi(-q) factor, theta symmetry, and the square-root bridge -/

/-- `phiNeg q = (q;q²)∞ · (q;q)∞`. -/
theorem phiNeg_eq_odd_mul_euler (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Entry_6_5_2.phiNeg q = qPochhammerInfinity q (q ^ 2) * qPochhammerInfinity q q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have htp : ramanujanTheta (-q) (-q) = ramanujanThetaProduct (-q) (-q) := by
    apply ramanujanTheta_eq_thetaProduct (-q) (-q)
      (neg_ne_zero.mpr hq0) (neg_ne_zero.mpr hq0)
    simpa [show (-q) * (-q) = q ^ 2 by ring] using hq2
  have hsplit := qPochhammerInfinity_even_odd q q hq
  unfold Entry_6_5_2.phiNeg
  rw [htp]
  unfold ramanujanThetaProduct
  rw [show (-q) * (-q) = q ^ 2 by ring]
  rw [hsplit]
  ring

/-- `(q;q)∞ ≠ 0`. -/
private theorem euler_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q q ≠ 0 :=
  qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq

/-- `phiNeg q ≠ 0`. -/
theorem phiNeg_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Entry_6_5_2.phiNeg q ≠ 0 := by
  rw [phiNeg_eq_odd_mul_euler q hq hq0]
  exact mul_ne_zero (qPochhammer_inf_ne_zero q hq) (euler_ne_zero q hq)

/-- `f(a,b) = f(b,a)` on the nondegenerate locus. -/
private theorem theta_swap (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a * b‖ < 1) :
    ramanujanTheta a b = ramanujanTheta b a := by
  rw [ramanujanTheta_eq_thetaProduct a b ha hb hab]
  rw [ramanujanTheta_eq_thetaProduct b a hb ha (by simpa [mul_comm] using hab)]
  unfold ramanujanThetaProduct
  rw [show b * a = a * b by ring]
  ring

/-- `(q.sqrt) ^ 2 = q`. -/
private theorem sqrt_sq (q : ℂ) : (Complex.sqrt q) ^ 2 = q := by
  by_cases h : q = 0
  · subst q
    simp
  · unfold Complex.sqrt
    rw [pow_two]
    rw [← Complex.cpow_add (2⁻¹ : ℂ) (2⁻¹ : ℂ) h]
    rw [show (2⁻¹ : ℂ) + 2⁻¹ = (1 : ℂ) by norm_num]
    rw [Complex.cpow_one]

/-- `‖q.sqrt‖ ^ 2 = ‖q‖`. -/
private theorem sqrt_norm_sq (q : ℂ) : ‖Complex.sqrt q‖ ^ 2 = ‖q‖ := by
  calc
    ‖Complex.sqrt q‖ ^ 2 = ‖(Complex.sqrt q) ^ 2‖ := by rw [← norm_pow]
    _ = ‖q‖ := by rw [sqrt_sq]

/-- The principal square root of a disk point lies in the disk. -/
private theorem sqrt_lt_one (q : ℂ) (hq : ‖q‖ < 1) : ‖q.sqrt‖ < 1 := by
  have hnonneg : 0 ≤ ‖q.sqrt‖ := norm_nonneg _
  have hslt : ‖q.sqrt‖ ^ 2 < 1 := by
    rw [sqrt_norm_sq]
    exact hq
  nlinarith

/-- The left series `d` at zero is `1`. -/
private theorem dSeries_zero : dSeries 0 = 1 := by
  unfold dSeries Entry_6_5_2.secondLeftTerm
  rw [tsum_eq_single 0]
  · simp [Upstream.finiteQPoch]
  · intro n hn
    simp [hn]

/-- `f(0⁷,0)/(0;0)∞ = 1`. -/
private theorem part04_rhs_zero :
    ramanujanTheta (0 ^ 7) 0 / qPochhammerInfinity 0 0 = 1 := by
  simp [ramanujanTheta_right_zero, qPochhammerInfinity, qPochhammerFactor]

/-- Formula (6.5.10): `d(q) = f(q⁷,q)/(q;q)∞` on the whole disk. -/
theorem part04 (q : ℂ) (hq : ‖q‖ < 1) :
    dSeries q = ramanujanTheta (q ^ 7) q / qPochhammerInfinity q q := by
  by_cases hq0 : q = 0
  · subst q
    rw [dSeries_zero, part04_rhs_zero]
  · let r : ℂ := Complex.sqrt q
    have hr2 : r ^ 2 = q := by
      dsimp [r]
      exact sqrt_sq q
    have hrnorm : ‖r‖ < 1 := by
      dsimp [r]
      exact sqrt_lt_one q hq
    have hr0 : r ≠ 0 := by
      intro hr
      apply hq0
      rw [← hr2, hr]
      simp
    have h := dSeries_sq_eq_theta_div r hrnorm hr0
    rw [hr2] at h
    have h14 : r ^ 14 = q ^ 7 := by
      rw [show r ^ 14 = (r ^ 2) ^ 7 by ring, hr2]
    rw [h14] at h
    have hswap := theta_swap q (q ^ 7) hq0 (pow_ne_zero 7 hq0)
      (by
        rw [show q * q ^ 7 = q ^ 8 by ring]
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num))
    simpa [hswap] using h

/-- Formula (6.5.8) on the whole complex disk. The even projection was
proved at a squared argument; choosing a complex square root removes that
auxiliary variable. The zero base is evaluated directly. -/
theorem part02 (q : ℂ) (hq : ‖q‖ < 1) : part02LiteralStatement q := by
  change cSeries q = _
  by_cases hq0 : q = 0
  · subst q
    have hc : cSeries 0 = 1 := by
      unfold cSeries firstLeftTerm
      rw [tsum_eq_single 0]
      · simp [Upstream.finiteQPoch]
      · intro n hn
        simp [hn]
    rw [hc]
    simp [ramanujanTheta_right_zero, qPochhammerInfinity, qPochhammerFactor]
  · let r := Complex.sqrt q
    have hr2 : r ^ 2 = q := sqrt_sq q
    have hr : ‖r‖ < 1 := sqrt_lt_one q hq
    have hr0 : r ≠ 0 := by
      intro h
      apply hq0
      rw [← hr2, h]
      simp
    have h := cSeries_sq_eq_theta_div r hr hr0
    have h10 : r ^ 10 = q ^ 5 := by rw [← hr2]; ring
    have h6 : r ^ 6 = q ^ 3 := by rw [← hr2]; ring
    simpa only [hr2, h10, h6] using h

end

end RNotes.PartII.Chapter06.Entry_6_5_2


