-- Prove2me | Definitions.hex_68.hex_66.Def_RNotes_P2M_PartI_entry_9_3_5_aux
-- name    : RNotes_P2M_PartI_entry_9_3_5_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T00:19:39.809219+00:00
-- url     : https://prove2.me/theorems/68669b53-0afc-5650-b42b-3608c8a53c92
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_9_3_5_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_9_3_5_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 12 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_9_3_5_aux of the rnote repository at a2359636.

import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_46.hex_68.Def_RNotes_Upstream_FiniteQBinomial
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Auxiliary lemmas for `entry_9_3_5` (the finite q-binomial + antidiagonal double sum).
-/
open scoped BigOperators
namespace RamanujanLostNotebook.PartI
open RNotes

/-- The finite q-Pochhammer symbol agrees with `RNotes.Upstream.finiteQPoch`. -/
lemma e935_poch_eq (a q : ℂ) (n : ℕ) :
    qPoch a q n = RNotes.Upstream.finiteQPoch a q n := by
  simpa only [qPoch] using (RNotes.finiteQPoch_eq_prod_range a q n).symm

/-- The infinite q-Pochhammer symbol agrees with `qPochhammerInfinity`. -/
lemma e935_inf_eq (a q : ℂ) :
    qPochInf a q = RNotes.qPochhammerInfinity a q := by
  simp [qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

/-- The summand of the antidiagonal double series, `K(k,m)`. -/
noncomputable def e935K (q a : ℂ) (k m : ℕ) : ℂ :=
  a^k * q^(3*k*(k+1)/2) * q^(m*(k+1)) / (qPoch q q k * qPoch q q m)

/-- `3 * (k(k+1)/2) = 3k(k+1)/2`. -/
lemma e935_exp3 (k : ℕ) : 3*(k*(k+1)/2) = 3*k*(k+1)/2 := by
  have h : 2 * (k*(k+1)/2) = k*(k+1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self k)
  have h2 : 2 * (3*k*(k+1)/2) = 3*k*(k+1) := by
    rw [show 3*k*(k+1) = 3*(k*(k+1)) by ring]
    exact Nat.two_mul_div_two_of_even (Even.mul_left (Nat.even_mul_succ_self k) 3)
  apply Nat.mul_left_cancel (by norm_num : 0 < 2)
  nlinarith [h, h2]

/-- Exponent identity for `K(k, n-k)`: `k(k-1)/2 + k(n+1) + n = 3k(k+1)/2 + (n-k)(k+1)`. -/
lemma e935_exp (k n : ℕ) (hk : k ≤ n) :
    k*(k-1)/2 + k*(n+1) + n = 3*k*(k+1)/2 + (n-k)*(k+1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left]
  cases k with
  | zero => simp
  | succ k' =>
    have h1 : 2 * ((k'+1)*((k'+1)-1)/2) = (k'+1)*((k'+1)-1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self (k'+1))
    have h2 : 2 * (3*(k'+1)*((k'+1)+1)/2) = 3*(k'+1)*((k'+1)+1) := by
      rw [show 3*(k'+1)*((k'+1)+1) = 3*((k'+1)*((k'+1)+1)) by ring]
      exact Nat.two_mul_div_two_of_even (Even.mul_left (Nat.even_mul_succ_self (k'+1)) 3)
    simp only [Nat.succ_sub_one] at h1 ⊢
    apply Nat.mul_left_cancel (by norm_num : 0 < 2)
    nlinarith [h1, h2]

/-- The finite q-binomial expansion of `(−a q^(n+1); q)_n`. -/
lemma e935_expansion (a q : ℂ) (n : ℕ) :
    qPoch (-a * q^(n+1)) q n =
      ∑ k ∈ Finset.range (n+1),
        RNotes.Upstream.gaussianBinomial q n k * q^(k*(k-1)/2) * a^k * q^(k*(n+1)) := by
  rw [e935_poch_eq, RNotes.Upstream.finiteQPoch_qBinomialExpansion]
  apply Finset.sum_congr rfl
  intro k hk
  have h1 : (-1 : ℂ)^k * (-a * q^(n+1))^k = a^k * q^(k*(n+1)) := by
    rw [show -a * q^(n+1) = (-1:ℂ) * (a * q^(n+1)) by ring, mul_pow]
    rw [← mul_assoc]
    rw [show (-1:ℂ)^k * (-1:ℂ)^k = 1 by
          rw [← pow_add, show k + k = 2*k by ring, pow_mul]; norm_num]
    rw [one_mul, mul_pow, ← pow_mul, Nat.mul_comm (n+1) k]
  calc
    RNotes.Upstream.gaussianBinomial q n k * q^(k*(k-1)/2) * (-1)^k * (-a * q^(n+1))^k
        = RNotes.Upstream.gaussianBinomial q n k * q^(k*(k-1)/2) *
            ((-1)^k * (-a * q^(n+1))^k) := by ring
    _ = _ := by rw [h1]; ring

/-- Termwise form of the antidiagonal regrouping: the expansion summand with index `k`
is `K(k, n-k)`. -/
lemma e935_term_eq (q a : ℂ) (hq : ‖q‖ < 1) {k n : ℕ} (hk : k ≤ n) :
    (RNotes.Upstream.gaussianBinomial q n k * q^(k*(k-1)/2) * a^k * q^(k*(n+1))) * q^n / qPoch q q n
      = e935K q a k (n-k) := by
  have hden : RNotes.Upstream.finiteQPoch q q n ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero q hq n
  have hdenk : RNotes.Upstream.finiteQPoch q q k ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero q hq k
  have hdenm : RNotes.Upstream.finiteQPoch q q (n-k) ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero q hq (n-k)
  have hg := RNotes.Upstream.gaussianBinomial_mul_finiteQPochhammer q n k hk
  change RNotes.Upstream.gaussianBinomial q n k * RNotesQseries.qPochhammer q k *
      RNotesQseries.qPochhammer q (n-k) = RNotesQseries.qPochhammer q n at hg
  rw [← RNotesQseries.qPoch_q_eq_qPochhammer q k,
      ← RNotesQseries.qPoch_q_eq_qPochhammer q (n-k),
      ← RNotesQseries.qPoch_q_eq_qPochhammer q n] at hg
  have hginv : RNotes.Upstream.gaussianBinomial q n k =
      RNotes.Upstream.finiteQPoch q q n /
        (RNotes.Upstream.finiteQPoch q q k * RNotes.Upstream.finiteQPoch q q (n-k)) := by
    rw [eq_div_iff (mul_ne_zero hdenk hdenm)]
    rw [← mul_assoc, hg]
  have hpow : q^(k*(k-1)/2) * q^(k*(n+1)) * q^n =
      q^(3*k*(k+1)/2) * q^((n-k)*(k+1)) := by
    rw [← pow_add, ← pow_add, e935_exp k n hk, pow_add]
  unfold e935K
  rw [e935_poch_eq q q n, e935_poch_eq q q k, e935_poch_eq q q (n-k)]
  rw [show (RNotes.Upstream.gaussianBinomial q n k * q^(k*(k-1)/2) * a^k * q^(k*(n+1))) * q^n
        = RNotes.Upstream.gaussianBinomial q n k * a^k *
          (q^(k*(k-1)/2) * q^(k*(n+1)) * q^n) by ring]
  rw [hpow, hginv]
  field_simp [hden, hdenk, hdenm]

/-- The `n`-th summand of the left series equals the sum of `K` over the antidiagonal. -/
lemma e935_antidiagonal (q a : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    (((qPoch ((-a) * q^(n+1)) q n) * q^n) / qPoch q q n)
      = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, e935K q a p.1 p.2 := by
  rw [e935_expansion a q n, Finset.sum_mul, Finset.sum_div]
  rw [Finset.Nat.antidiagonal_eq_map, Finset.sum_map]
  apply Finset.sum_congr rfl
  intro k hk
  exact e935_term_eq q a hq (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))

/-- The antidiagonal double series is summable. -/
lemma e935K_summable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun p : ℕ × ℕ => e935K q a p.1 p.2) := by
  obtain ⟨C, hC0, hC⟩ := RNotes.PartII.Chapter07.EulerExpansion.inv_bound q hq
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h1 : Summable (fun k : ℕ => ‖a‖^k * ‖q^3‖^(k*(k+1)/2)) :=
    RNotes.PartII.Chapter07.EulerExpansion.summable_tri ‖a‖ (q^3) (norm_nonneg a) hq3
  have h2 : Summable (fun m : ℕ => ‖q‖^m) :=
    summable_geometric_of_lt_one (norm_nonneg q) hq
  have h12 : Summable (fun p : ℕ × ℕ =>
      ‖a‖^p.1 * ‖q^3‖^(p.1*(p.1+1)/2) * ‖q‖^p.2) :=
    Summable.mul_of_nonneg h1 h2 (fun k => by positivity) (fun m => by positivity)
  refine Summable.of_norm_bounded (h12.mul_left (C^2)) ?_
  rintro ⟨k,m⟩
  have hB : ‖q‖ ≤ 1 := hq.le
  have hqm : ‖q‖^(m*(k+1)) ≤ ‖q‖^m :=
    pow_le_pow_of_le_one (norm_nonneg q) hB (by nlinarith [Nat.zero_le k])
  have hpow : ‖q^3‖^(k*(k+1)/2) = ‖q‖^(3*k*(k+1)/2) := by
    rw [norm_pow, ← pow_mul]
    congr 1
    exact e935_exp3 k
  have hinv : (‖RNotes.Upstream.finiteQPoch q q k *
      RNotes.Upstream.finiteQPoch q q m‖)⁻¹ ≤ C^2 := by
    rw [norm_mul, mul_inv_rev, ← norm_inv, ← norm_inv]
    have h := mul_le_mul (hC m) (hC k) (norm_nonneg _) hC0
    nlinarith
  have hx : ‖a^k * q^(3*k*(k+1)/2) * q^(m*(k+1))‖ ≤
      ‖a‖^k * ‖q‖^(3*k*(k+1)/2) * ‖q‖^m := by
    rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
    exact mul_le_mul_of_nonneg_left hqm (by positivity)
  calc
    ‖e935K q a k m‖ = ‖a^k * q^(3*k*(k+1)/2) * q^(m*(k+1))‖ *
        (‖RNotes.Upstream.finiteQPoch q q k * RNotes.Upstream.finiteQPoch q q m‖)⁻¹ := by
      rw [e935K, e935_poch_eq q q k, e935_poch_eq q q m, norm_div, div_eq_mul_inv]
    _ ≤ (‖a‖^k * ‖q‖^(3*k*(k+1)/2) * ‖q‖^m) * C^2 :=
      mul_le_mul hx hinv (by positivity) (by positivity)
    _ = C^2 * (‖a‖^k * ‖q^3‖^(k*(k+1)/2) * ‖q‖^m) := by
      rw [hpow]; ring

/-- The left series is summable. -/
lemma e935_LHS_summable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => (((qPoch ((-a) * q^(n+1)) q n) * q^n) / qPoch q q n)) := by
  have hK := e935K_summable q a hq
  have hsigma : Summable (fun x : Σ k : ℕ, Finset.HasAntidiagonal.antidiagonal k =>
      e935K q a (x.2 : ℕ × ℕ).1 (x.2 : ℕ × ℕ).2) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.summable_iff.mpr hK
  have hg : Summable (fun k : ℕ => ∑' c : Finset.HasAntidiagonal.antidiagonal k,
      e935K q a (c : ℕ × ℕ).1 (c : ℕ × ℕ).2) := hsigma.sigma
  have hg' : Summable (fun k : ℕ => ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      e935K q a p.1 p.2) := by
    refine hg.congr (fun k => ?_)
    exact Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal k)
      (fun p : ℕ × ℕ => e935K q a p.1 p.2)
  exact hg'.congr (fun k => (e935_antidiagonal q a hq k).symm)

/-- The right series is summable. -/
lemma e935_RHS_summable (q a : ℂ) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => a^n * q^(3*n*(n+1)/2)) := by
  have hq3 : ‖q^3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h := RNotes.PartII.Chapter07.EulerExpansion.summable_tri ‖a‖ (q^3) (norm_nonneg a) hq3
  refine Summable.of_norm_bounded (h.mul_left 1) ?_
  intro n
  have hpow : ‖q^3‖^(n*(n+1)/2) = ‖q‖^(3*n*(n+1)/2) := by
    rw [norm_pow, ← pow_mul]
    congr 1
    exact e935_exp3 n
  rw [norm_mul, norm_pow, norm_pow, hpow, one_mul]

/-- Row sum: `Σ_m K(k,m) = a^k q^(3k(k+1)/2) / (q;q)_∞`. -/
lemma e935_row (q a : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    (∑' m : ℕ, e935K q a k m) = a^k * q^(3*k*(k+1)/2) / qPochInf q q := by
  have hzk : ‖q^(k+1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have hqbt := RNotes.qBinomialTheorem 0 q (q^(k+1)) hq hzk
  have hz0 : RNotes.qPochhammerInfinity (0 * q^(k+1)) q = 1 := by
    simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
  rw [hz0] at hqbt
  have hseries : RNotes.qBinomialSeries 0 q (q^(k+1)) =
      ∑' m : ℕ, (q^(k+1))^m / RNotes.Upstream.finiteQPoch q q m := by
    unfold RNotes.qBinomialSeries
    apply tsum_congr
    intro m
    rw [RNotes.qBinomialTerm, RNotes.qBinomialCoefficient,
      RNotes.PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]
    ring
  have hshift : RNotes.qPochhammerInfinity q q =
      RNotes.Upstream.finiteQPoch q q k * RNotes.qPochhammerInfinity (q^(k+1)) q := by
    have h := RNotes.qPochhammerInfinity_eq_finite_mul_shift q q hq k
    rwa [show q * q^k = q^(k+1) by rw [pow_succ']] at h
  have hrow : (∑' m : ℕ, e935K q a k m) =
      (a^k * q^(3*k*(k+1)/2) / RNotes.Upstream.finiteQPoch q q k) *
        (∑' m : ℕ, (q^(k+1))^m / RNotes.Upstream.finiteQPoch q q m) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro m
    unfold e935K
    rw [e935_poch_eq q q k, e935_poch_eq q q m]
    rw [show (q^(k+1))^m = q^(m*(k+1)) by rw [← pow_mul, Nat.mul_comm]]
    ring
  have hdenk : RNotes.Upstream.finiteQPoch q q k ≠ 0 :=
    RNotes.finiteEulerPochhammer_ne_zero q hq k
  have htail : RNotes.qPochhammerInfinity (q^(k+1)) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q^(k+1)) q hzk hq
  rw [hrow, ← hseries, hqbt, e935_inf_eq, hshift]
  field_simp [hdenk, htail]

end RamanujanLostNotebook.PartI


