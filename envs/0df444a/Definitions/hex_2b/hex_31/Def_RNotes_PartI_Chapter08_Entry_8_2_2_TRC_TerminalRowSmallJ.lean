-- Prove2me | Definitions.hex_2b.hex_31.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowSmallJ
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowSmallJ
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:42:23.899534+00:00
-- url     : https://prove2.me/theorems/2b31ab62-03b3-5d14-949d-b8b21fa2b947
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowSmallJ
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowSmallJ` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowSmallJ of the rnote repository at 10f18208.

import Definitions.hex_a7.hex_30.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowLargeJ

set_option autoImplicit true
set_option relaxedAutoImplicit true

open Filter Topology

namespace RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowSmallJ

open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_Base
open RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRow

/-- First-nonzero-coefficient lemma: a summable coefficient sequence that is not
identically zero gives a series that is eventually nonzero along `q ^ m`. -/
theorem first_nonzero_eventually_ne (h : ℕ → ℂ) (hs : Summable fun n => ‖h n‖)
    (hne : ∃ n, h n ≠ 0) (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∑' n, h n * (q ^ m) ^ n ≠ 0 := by
  classical
  set d := Nat.find hne with hd
  have hdne : h d ≠ 0 := Nat.find_spec hne
  have hlt : ∀ n < d, h n = 0 := fun n hn => by
    by_contra H; exact Nat.find_min hne hn H
  have hqm : ∀ m : ℕ, ‖q ^ m‖ ≤ 1 := fun m => by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have hbd : ∀ (x : ℂ), ‖x‖ ≤ 1 → ∀ n, ‖h n * x ^ n‖ ≤ ‖h n‖ := by
    intro x hx n
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
  have hsplit : ∀ x : ℂ, ‖x‖ ≤ 1 →
      ∑' n, h n * x ^ n = x ^ d * ∑' k, h (k + d) * x ^ k := by
    intro x hx
    have hsum : Summable fun n => h n * x ^ n :=
      Summable.of_norm_bounded hs (hbd x hx)
    rw [← hsum.sum_add_tsum_nat_add d]
    rw [Finset.sum_eq_zero (fun n hn => by rw [hlt n (Finset.mem_range.1 hn)]; simp), zero_add]
    rw [← tsum_mul_left]
    congr 1; funext k; rw [pow_add]; ring
  have hs' : Summable fun k => ‖h (k + d)‖ := hs.comp_injective (add_left_injective d)
  have hpoint (k : ℕ) : Tendsto (fun m : ℕ => h (k + d) * (q ^ m) ^ k) atTop
      (𝓝 (if k = 0 then h d else 0)) := by
    have hp : Tendsto (fun m : ℕ => (q ^ m) ^ k) atTop (𝓝 ((0 : ℂ) ^ k)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).pow k
    have hh := (tendsto_const_nhds (x := h (k + d))).mul hp
    by_cases hk : k = 0
    · subst hk; simpa using hh
    · simpa [hk] using hh
  have hlim : Tendsto (fun m : ℕ => ∑' k, h (k + d) * (q ^ m) ^ k) atTop (𝓝 (h d)) := by
    have hh := tendsto_tsum_of_dominated_convergence hs' hpoint
      (Filter.Eventually.of_forall fun m k => by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hqm m)))
    simpa using hh
  have hev : ∀ᶠ m : ℕ in atTop, ∑' k, h (k + d) * (q ^ m) ^ k ≠ 0 :=
    hlim.eventually (eventually_ne_nhds hdne)
  filter_upwards [hev] with m hm
  rw [hsplit _ (hqm m)]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hq0)) hm

/-! ## Root facts -/

lemma rVal_mul_sVal : rVal * sVal = 1 := by
  unfold rVal sVal; linear_combination Entry_8_2_2_Omega.omega_cubed

lemma rVal_pow_six : rVal ^ 6 = 1 := by
  unfold rVal; linear_combination (omega ^ 3 + 1) * Entry_8_2_2_Omega.omega_cubed

lemma sVal_pow_six : sVal ^ 6 = 1 := by
  unfold sVal
  linear_combination (omega ^ 9 + omega ^ 6 + omega ^ 3 + 1) * Entry_8_2_2_Omega.omega_cubed

lemma pow_mod_six {t : ℂ} (ht : t ^ 6 = 1) (m : ℕ) : t ^ m = t ^ (m % 6) := by
  conv_lhs => rw [← Nat.div_add_mod m 6, pow_add, pow_mul, ht, one_pow, one_mul]

/-! ## Confluent coefficients -/

lemma coeff_ne_zero (t q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (ht : ‖t‖ = 1) :
    ∀ n, ConfluentBasis.confluentCoeff t q n ≠ 0 := by
  have ht0 : t ≠ 0 := fun h => by rw [h, norm_zero] at ht; norm_num at ht
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro hz
    have hrec := ConfluentBasis.confluentCoeff_succ t q hq ht n
    rw [hz, mul_zero] at hrec
    exact (mul_ne_zero (mul_ne_zero ht0 (pow_ne_zero _ hq0)) ih) hrec.symm

lemma coeff_summable_norm (t q : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ = 1) :
    Summable fun n => ‖ConfluentBasis.confluentCoeff t q n‖ := by
  have h := ConfluentBasis.confluentTerm_summable t q 1 hq ht
  have he : ConfluentBasis.confluentTerm t q 1 = ConfluentBasis.confluentCoeff t q := by
    funext n; simp [ConfluentBasis.confluentTerm]
  rw [he] at h
  exact summable_norm_iff.mpr h

/-- The shifted mode series: `t F_t(q x) + a F_t(x) = Σ c_n (t q^n + a) x^n`. -/
lemma shifted_series (t q a x : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ = 1) :
    t * ConfluentBasis.confluentF t q (q * x) + a * ConfluentBasis.confluentF t q x =
      ∑' n, ConfluentBasis.confluentCoeff t q n * (t * q ^ n + a) * x ^ n := by
  have s1 := ConfluentBasis.confluentTerm_summable t q (q * x) hq ht
  have s2 := ConfluentBasis.confluentTerm_summable t q x hq ht
  unfold ConfluentBasis.confluentF
  rw [← tsum_mul_left, ← tsum_mul_left, ← (s1.mul_left t).tsum_add (s2.mul_left a)]
  congr 1; funext n
  simp only [ConfluentBasis.confluentTerm, mul_pow]; ring

lemma Ut_succ_eq (q a : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    Ut q a (m + 1) = rVal ^ m *
      ∑' n, ConfluentBasis.confluentCoeff rVal q n * (rVal * q ^ n + a) * (q ^ m) ^ n := by
  rw [← shifted_series rVal q a (q ^ m) hq rVal_norm_one]
  unfold Ut U confluentF
  simp only [Nat.add_sub_cancel, pow_succ]
  ring_nf

lemma Vt_succ_eq (q a : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    Vt q a (m + 1) = sVal ^ m *
      ∑' n, ConfluentBasis.confluentCoeff sVal q n * (sVal * q ^ n + a) * (q ^ m) ^ n := by
  rw [← shifted_series sVal q a (q ^ m) hq sVal_norm_one]
  unfold Vt V confluentF
  simp only [Nat.add_sub_cancel, pow_succ]
  ring_nf

/-! ## Terminal row as a single series on each residue class mod 6 -/

lemma gterm_summable (t q a x : ℂ) (hq : ‖q‖ < 1) (ht : ‖t‖ = 1) (hx : ‖x‖ ≤ 1) :
    Summable fun n => ConfluentBasis.confluentCoeff t q n * (t * q ^ n + a) * x ^ n := by
  refine Summable.of_norm_bounded ((coeff_summable_norm t q hq ht).mul_right (1 + ‖a‖)) ?_
  intro n
  rw [norm_mul, norm_mul, norm_pow]
  have h1 : ‖t * q ^ n + a‖ ≤ 1 + ‖a‖ := by
    calc ‖t * q ^ n + a‖ ≤ ‖t * q ^ n‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 1 + ‖a‖ := by
        rw [norm_mul, ht, one_mul, norm_pow]
        gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
  have h2 : ‖x‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
  calc ‖ConfluentBasis.confluentCoeff t q n‖ * ‖t * q ^ n + a‖ * ‖x‖ ^ n
      ≤ ‖ConfluentBasis.confluentCoeff t q n‖ * (1 + ‖a‖) * 1 := by
        gcongr
    _ = ‖ConfluentBasis.confluentCoeff t q n‖ * (1 + ‖a‖) := by ring

/-- Coefficients of the terminal row on the residue class `ρ` mod 6. -/
noncomputable def hcoef (q a A B : ℂ) (ρ n : ℕ) : ℂ :=
  A * sVal ^ ρ * (ConfluentBasis.confluentCoeff sVal q n * (sVal * q ^ n + a)) -
    B * rVal ^ ρ * (ConfluentBasis.confluentCoeff rVal q n * (rVal * q ^ n + a))

lemma terminalRow_phase (q a : ℂ) (hq : ‖q‖ < 1) (m j : ℕ) :
    terminalRow q a m j =
      ∑' n, hcoef q a (U rVal q j) (V sVal q j) (m % 6) n * (q ^ m) ^ n := by
  have hx : ‖q ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  have hs := gterm_summable sVal q a (q ^ m) hq sVal_norm_one hx
  have hr := gterm_summable rVal q a (q ^ m) hq rVal_norm_one hx
  unfold terminalRow
  rw [Ut_succ_eq q a hq m, Vt_succ_eq q a hq m, pow_mod_six rVal_pow_six m,
    pow_mod_six sVal_pow_six m]
  have e : (fun n => hcoef q a (U rVal q j) (V sVal q j) (m % 6) n * (q ^ m) ^ n) =
      fun n => U rVal q j * sVal ^ (m % 6) *
          (ConfluentBasis.confluentCoeff sVal q n * (sVal * q ^ n + a) * (q ^ m) ^ n) -
        V sVal q j * rVal ^ (m % 6) *
          (ConfluentBasis.confluentCoeff rVal q n * (rVal * q ^ n + a) * (q ^ m) ^ n) := by
    funext n; unfold hcoef; ring
  rw [e, (hs.mul_left _).tsum_sub (hr.mul_left _), tsum_mul_left, tsum_mul_left]
  ring

lemma hcoef_summable_norm (q a A B : ℂ) (hq : ‖q‖ < 1) (ρ : ℕ) :
    Summable fun n => ‖hcoef q a A B ρ n‖ := by
  have hS := coeff_summable_norm sVal q hq sVal_norm_one
  have hR := coeff_summable_norm rVal q hq rVal_norm_one
  refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
    ((hS.mul_left (‖A‖ * (1 + ‖a‖))).add (hR.mul_left (‖B‖ * (1 + ‖a‖))))
  have hb : ∀ t : ℂ, ‖t‖ = 1 → ‖t * q ^ n + a‖ ≤ 1 + ‖a‖ := fun t ht => by
    calc ‖t * q ^ n + a‖ ≤ ‖t * q ^ n‖ + ‖a‖ := norm_add_le _ _
      _ ≤ 1 + ‖a‖ := by
        rw [norm_mul, ht, one_mul, norm_pow]
        gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
  unfold hcoef
  calc ‖A * sVal ^ ρ * (ConfluentBasis.confluentCoeff sVal q n * (sVal * q ^ n + a)) -
        B * rVal ^ ρ * (ConfluentBasis.confluentCoeff rVal q n * (rVal * q ^ n + a))‖
      ≤ ‖A * sVal ^ ρ * (ConfluentBasis.confluentCoeff sVal q n * (sVal * q ^ n + a))‖ +
        ‖B * rVal ^ ρ * (ConfluentBasis.confluentCoeff rVal q n * (rVal * q ^ n + a))‖ :=
        norm_sub_le _ _
    _ ≤ ‖A‖ * (1 + ‖a‖) * ‖ConfluentBasis.confluentCoeff sVal q n‖ +
        ‖B‖ * (1 + ‖a‖) * ‖ConfluentBasis.confluentCoeff rVal q n‖ := by
        simp only [norm_mul, norm_pow, sVal_norm_one, rVal_norm_one, one_pow, mul_one]
        have h1 := hb sVal sVal_norm_one
        have h2 := hb rVal rVal_norm_one
        nlinarith [norm_nonneg A, norm_nonneg B, norm_nonneg (ConfluentBasis.confluentCoeff sVal q n),
          norm_nonneg (ConfluentBasis.confluentCoeff rVal q n),
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (norm_nonneg A) (norm_nonneg (ConfluentBasis.confluentCoeff sVal q n))),
          mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg B) (norm_nonneg (ConfluentBasis.confluentCoeff rVal q n)))]

/-! ## Independence: the coefficient sequence is never identically zero -/

theorem hcoef_exists_ne (q a A B : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hAB : ¬(A = 0 ∧ B = 0)) (ρ : ℕ) : ∃ n, hcoef q a A B ρ n ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  set cs := ConfluentBasis.confluentCoeff sVal q with hcs
  set cr := ConfluentBasis.confluentCoeff rVal q with hcr
  have hcs0 := coeff_ne_zero sVal q hq hq0 sVal_norm_one
  have hcr0 := coeff_ne_zero rVal q hq hq0 rVal_norm_one
  set u := A * sVal ^ ρ with hu
  set v := B * rVal ^ ρ with hv
  have heq : ∀ n, u * (cs n * (sVal * q ^ n + a)) = v * (cr n * (rVal * q ^ n + a)) := by
    intro n; have := hcon n; unfold hcoef at this; rw [← hcs, ← hcr] at this
    linear_combination this
  have hq1 : q ≠ 1 := fun h => by rw [h, norm_one] at hq; exact lt_irrefl _ hq
  have hsr : sVal - rVal ≠ 0 := casoratian_ne_zero
  by_cases hu0 : u = 0
  · -- then A = 0, so B ≠ 0 and v ≠ 0; the r-side vanishes at n = 0, 1
    have hA : A = 0 := by
      rcases mul_eq_zero.1 hu0 with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ sVal_ne_zero)
    have hB : B ≠ 0 := fun hB => hAB ⟨hA, hB⟩
    have hv0 : v ≠ 0 := mul_ne_zero hB (pow_ne_zero _ rVal_ne_zero)
    have e0 := heq 0; have e1 := heq 1
    rw [hu0, zero_mul] at e0 e1
    have b0 : rVal * q ^ 0 + a = 0 := by
      rcases mul_eq_zero.1 e0.symm with h | h
      · exact absurd h hv0
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h (hcr0 0)
        · exact h
    have b1 : rVal * q ^ 1 + a = 0 := by
      rcases mul_eq_zero.1 e1.symm with h | h
      · exact absurd h hv0
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h (hcr0 1)
        · exact h
    have : rVal * (1 - q) = 0 := by linear_combination b0 - b1
    rcases mul_eq_zero.1 this with h | h
    · exact rVal_ne_zero h
    · exact hq1 (by linear_combination -h)
  by_cases hv0 : v = 0
  · have hB : B = 0 := by
      rcases mul_eq_zero.1 hv0 with h | h
      · exact h
      · exact absurd h (pow_ne_zero _ rVal_ne_zero)
    have hA : A ≠ 0 := fun hA => hAB ⟨hA, hB⟩
    have e0 := heq 0; have e1 := heq 1
    rw [hv0, zero_mul] at e0 e1
    have b0 : sVal * q ^ 0 + a = 0 := by
      rcases mul_eq_zero.1 e0 with h | h
      · exact absurd h hu0
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h (hcs0 0)
        · exact h
    have b1 : sVal * q ^ 1 + a = 0 := by
      rcases mul_eq_zero.1 e1 with h | h
      · exact absurd h hu0
      · rcases mul_eq_zero.1 h with h | h
        · exact absurd h (hcs0 1)
        · exact h
    have : sVal * (1 - q) = 0 := by linear_combination b0 - b1
    rcases mul_eq_zero.1 this with h | h
    · exact sVal_ne_zero h
    · exact hq1 (by linear_combination -h)
  -- main case: both u, v nonzero
  have key : ∀ n : ℕ,
      sVal * (rVal * q ^ n + a) * (1 - rVal ^ 2 * q ^ (n + 1)) * (sVal * q ^ (n + 1) + a) =
        rVal * (sVal * q ^ n + a) * (1 - sVal ^ 2 * q ^ (n + 1)) * (rVal * q ^ (n + 1) + a) := by
    intro n
    have hX := heq (n + 1)
    have hY := heq n
    have hRs := ConfluentBasis.confluentCoeff_succ sVal q hq sVal_norm_one n
    have hRr := ConfluentBasis.confluentCoeff_succ rVal q hq rVal_norm_one n
    rw [← hcs] at hRs; rw [← hcr] at hRr
    have hT : (v * cr n * q ^ (n + 1)) *
        (sVal * (rVal * q ^ n + a) * (1 - rVal ^ 2 * q ^ (n + 1)) * (sVal * q ^ (n + 1) + a) -
          rVal * (sVal * q ^ n + a) * (1 - sVal ^ 2 * q ^ (n + 1)) * (rVal * q ^ (n + 1) + a)) = 0 := by
      linear_combination
        ((sVal * q ^ n + a) * (1 - q ^ (n + 1)) * (1 - sVal ^ 2 * q ^ (n + 1)) *
            (1 - rVal ^ 2 * q ^ (n + 1))) * hX
        - (sVal * q ^ (n + 1) * (1 - rVal ^ 2 * q ^ (n + 1)) * (sVal * q ^ (n + 1) + a)) * hY
        - ((sVal * q ^ n + a) * u * (1 - rVal ^ 2 * q ^ (n + 1)) * (sVal * q ^ (n + 1) + a)) * hRs
        + ((sVal * q ^ n + a) * v * (1 - sVal ^ 2 * q ^ (n + 1)) * (rVal * q ^ (n + 1) + a)) * hRr
    have hne : v * cr n * q ^ (n + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hv0 (hcr0 n)) (pow_ne_zero _ hq0)
    exact sub_eq_zero.1 ((mul_eq_zero.1 hT).resolve_left hne)
  -- let n → ∞: (s - r) a² = 0
  let f : ℂ → ℂ := fun t =>
    sVal * (rVal * t + a) * (1 - rVal ^ 2 * (q * t)) * (sVal * (q * t) + a) -
      rVal * (sVal * t + a) * (1 - sVal ^ 2 * (q * t)) * (rVal * (q * t) + a)
  have hf0 : ∀ n : ℕ, f (q ^ n) = 0 := by
    intro n; have := key n; simp only [f]; rw [pow_succ'] at this; linear_combination this
  have hcont : Continuous f := by fun_prop
  have hlim : Tendsto (fun n : ℕ => f (q ^ n)) atTop (𝓝 (f 0)) :=
    (hcont.tendsto 0).comp (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq)
  have hfz : f 0 = 0 := by
    have hc : Tendsto (fun n : ℕ => f (q ^ n)) atTop (𝓝 0) := by
      simp only [hf0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hlim hc
  have ha : a = 0 := by
    have : (sVal - rVal) * a ^ 2 = 0 := by simp only [f] at hfz; linear_combination hfz
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hsr
    · exact pow_eq_zero_iff (by norm_num) |>.1 h
  -- n = 0 with a = 0 gives q (s - r) (1 + q) = 0
  have k0 := key 0
  rw [ha] at k0
  have hfin : q * (sVal - rVal) * (1 + q) = 0 := by
    linear_combination k0 - (q * (sVal - rVal) * (1 + q * (rVal * sVal + 1))) * rVal_mul_sVal
  have hq1' : 1 + q ≠ 0 := fun h => by
    have : q = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hq; exact lt_irrefl _ hq
  exact mul_ne_zero (mul_ne_zero hq0 hsr) hq1' hfin

/-! ## Small-`j` regime and the full statement -/

/-- For each fixed `j`, the terminal row is eventually nonzero in `m`. -/
theorem terminalRow_eventually_ne_fixed_j (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (j : ℕ) :
    ∀ᶠ m : ℕ in atTop, terminalRow q a m j ≠ 0 := by
  set A := U rVal q j
  set B := V sVal q j
  have hAB : ¬(A = 0 ∧ B = 0) := by
    rintro ⟨hA, hB⟩
    have h := terminalRow_eq_tp q a hq 0 j
    simp only [Nat.add_zero] at h
    have h0 : terminalRow q a j j = 0 := by
      unfold terminalRow; change A * _ - B * _ = 0; rw [hA, hB]; ring
    rw [h0] at h
    have htp : tp q a 0 (q ^ j) = 1 := by simp [tp]
    rw [htp, mul_one] at h
    exact casoratian_ne_zero h.symm
  have hall : ∀ᶠ m : ℕ in atTop, ∀ ρ ∈ Finset.range 6,
      ∑' n, hcoef q a A B ρ n * (q ^ m) ^ n ≠ 0 :=
    (Finset.eventually_all (Finset.range 6)).2 fun ρ _ =>
      first_nonzero_eventually_ne _ (hcoef_summable_norm q a A B hq ρ)
        (hcoef_exists_ne q a A B hq hq0 hAB ρ) q hq hq0
  filter_upwards [hall] with m hm
  rw [terminalRow_phase q a hq m j]
  exact hm (m % 6) (Finset.mem_range.2 (Nat.mod_lt _ (by norm_num)))

/-- Entry 8.2.2, the terminal-row nonvanishing (same statement as
`Entry_8_2_2_EventualRegularGeneral.terminalRow_eventually_ne`, proved here downstream). -/
theorem terminalRow_eventually_ne' (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, j ≤ m → terminalRow q a m j ≠ 0 := by
  obtain ⟨J, hJ⟩ := Entry_8_2_2_TRC_TerminalRowLargeJ.tp_large_j_exists q a hq hq0
  have hsmall : ∀ᶠ m : ℕ in atTop, ∀ j ∈ Finset.range J, terminalRow q a m j ≠ 0 :=
    (Finset.eventually_all (Finset.range J)).2 fun j _ =>
      terminalRow_eventually_ne_fixed_j q a hq hq0 j
  filter_upwards [hsmall] with m hm j hj
  by_cases hJj : J ≤ j
  · exact terminalRow_ne_of_tp q a hq hj (hJ j hJj (m - j))
  · exact hm j (Finset.mem_range.2 (by omega))

end RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowSmallJ


