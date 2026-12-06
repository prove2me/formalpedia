-- Prove2me | Definitions.hex_9f.hex_15.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualRegular
-- name    : RNotes_PartI_Chapter08_Entry_8_3_1_EventualRegular
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:26:16.582347+00:00
-- url     : https://prove2.me/theorems/9f156b8f-8954-5779-8301-1793b536b8d1
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_3_1_EventualRegular
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular of the rnote repository at 10f18208.

import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.2.2 / 8.3.1: eventual regularity of the omega continued-fraction tails

The existing reductions `entry_8_2_2_of_regular` / `approximant_omega_tendsto_of_regular` assume regularity for ALL N ≥ 2,
which is false for some ‖q‖ < 1 (see RUN_LOG_regularity_counterexample.md: q0 ≈ 0.60487 − 0.55645 i kills N = 3).
This file proves the EVENTUAL version, `eventually_regular_literal`, with no extra product hypotheses.

Source: ChatGPT Q8381 (chatgpt-answers/Q8381-01b8896d.md, §3), integrated and fixed by the coordinator on 2026-09-28
(4 compile fixes: confluentTerm/confluentCoeff unfolding, add_left_injective, Summable.tsum_sub, funext for aSeq).
No existing statement is changed; wiring it into the reductions needs master approval of the route change.
-/

namespace RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open scoped BigOperators

/-- Exactly the finite regularity condition used by the existing bridge. -/
def RegularAt (q a : ℂ) (N : ℕ) : Prop :=
  (∀ n : ℕ, n ≤ N - 2 → tail q a n (N - 1 - n) ≠ 0) ∧
    1 - 1 / tail q a (N - 2) 1 ≠ 0

private lemma succ_tendsto :
    Tendsto (fun n : ℕ => n + 1) atTop atTop := by
  apply tendsto_atTop_atTop.mpr
  intro b
  exact ⟨b, by intro n hn; omega⟩

/-- The cancelled mode has a nonzero first-order term when q is nonzero. -/
private theorem confluent_difference_eventually_ne
    (r q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hrnorm : ‖r‖ = 1) :
    ∀ᶠ m : ℕ in atTop,
      ConfluentBasis.confluentF r q (q ^ (m + 1)) -
        ConfluentBasis.confluentF r q (q ^ m) ≠ 0 := by
  classical
  let C : ℕ → ℂ := ConfluentBasis.confluentCoeff r q
  let f : ℕ → ℕ → ℂ := fun m n =>
    C (n + 1) * (q ^ (n + 1) - 1) * (q ^ m) ^ n
  let g : ℕ → ℂ := fun n =>
    if n = 0 then C 1 * (q - 1) else 0
  let bound : ℕ → ℝ := fun n => 2 * ‖C (n + 1)‖

  have hC : Summable C := by
    have h := ConfluentBasis.confluentTerm_summable r q 1 hq hrnorm
    have he : ConfluentBasis.confluentTerm r q 1 = C := by
      funext n; simp [ConfluentBasis.confluentTerm, C]
    rw [he] at h; exact h
  have hCn : Summable (fun n : ℕ => ‖C n‖) :=
    summable_norm_iff.mpr hC
  have hCn1 : Summable (fun n : ℕ => ‖C (n + 1)‖) :=
    hCn.comp_injective (add_left_injective 1)
  have hbound : Summable bound := hCn1.mul_left 2

  have hdom (m n : ℕ) : ‖f m n‖ ≤ bound n := by
    have hp1 : ‖q‖ ^ (n + 1) ≤ 1 :=
      pow_le_one₀ (norm_nonneg q) hq.le
    have hd : ‖q ^ (n + 1) - 1‖ ≤ 2 := by
      have hh := norm_sub_le (q ^ (n + 1)) (1 : ℂ)
      rw [norm_pow, norm_one] at hh
      linarith
    have hpm : ‖q ^ m‖ ≤ 1 := by
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg q) hq.le
    have hpn : ‖q ^ m‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg (q ^ m)) hpm
    dsimp only [f, bound]
    rw [norm_mul, norm_mul, norm_pow]
    calc
      ‖C (n + 1)‖ * ‖q ^ (n + 1) - 1‖ * ‖q ^ m‖ ^ n
          ≤ (‖C (n + 1)‖ * 2) * 1 := by
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
              hpn (pow_nonneg (norm_nonneg _) _)
              (mul_nonneg (norm_nonneg _) (by norm_num))
      _ = 2 * ‖C (n + 1)‖ := by ring

  have hpoint (n : ℕ) :
      Tendsto (fun m : ℕ => f m n) atTop (𝓝 (g n)) := by
    have hp : Tendsto (fun m : ℕ => (q ^ m) ^ n) atTop
        (𝓝 ((0 : ℂ) ^ n)) :=
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).pow n
    have hh : Tendsto
        (fun m : ℕ => C (n + 1) * (q ^ (n + 1) - 1) * (q ^ m) ^ n)
        atTop (𝓝 (C (n + 1) * (q ^ (n + 1) - 1) * (0 : ℂ) ^ n)) :=
      tendsto_const_nhds.mul hp
    by_cases hn : n = 0
    · subst n
      simpa [f, g] using hh
    · simpa [f, g, hn] using hh

  have hlimit : Tendsto (fun m : ℕ => ∑' n : ℕ, f m n)
      atTop (𝓝 (C 1 * (q - 1))) := by
    have hh := tendsto_tsum_of_dominated_convergence
      hbound hpoint (Filter.Eventually.of_forall hdom)
    simpa [g] using hh

  have hidentity (m : ℕ) :
      ConfluentBasis.confluentF r q (q ^ (m + 1)) -
          ConfluentBasis.confluentF r q (q ^ m) =
        q ^ m * ∑' n : ℕ, f m n := by
    have h1 := ConfluentBasis.confluentTerm_summable
      r q (q ^ (m + 1)) hq hrnorm
    have h0 := ConfluentBasis.confluentTerm_summable
      r q (q ^ m) hq hrnorm
    unfold ConfluentBasis.confluentF
    rw [← Summable.tsum_sub h1 h0, (h1.sub h0).tsum_eq_zero_add]
    simp only [ConfluentBasis.confluentTerm_zero, sub_self, zero_add]
    rw [← tsum_mul_left]
    apply tsum_congr
    intro n
    dsimp only [f, C, ConfluentBasis.confluentTerm]
    simp only [pow_succ, mul_pow]
    ring

  have hr0 : r ≠ 0 := by
    intro hz
    rw [hz, norm_zero] at hrnorm
    norm_num at hrnorm
  have hC1 : C 1 ≠ 0 := by
    have hrec : (1 - q) * (1 - r ^ 2 * q) * C 1 = r * q := by
      simpa [C] using
        ConfluentBasis.confluentCoeff_succ r q hq hrnorm 0
    intro hz
    rw [hz, mul_zero] at hrec
    exact (mul_ne_zero hr0 hq0) hrec.symm
  have hq1 : q - 1 ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hh := hq
    rw [heq, norm_one] at hh
    exact (lt_irrefl (1 : ℝ)) hh
  have hne : ∀ᶠ m : ℕ in atTop, (∑' n : ℕ, f m n) ≠ 0 :=
    hlimit.eventually (eventually_ne_nhds (mul_ne_zero hC1 hq1))
  filter_upwards [hne] with m hm
  rw [hidentity m]
  exact mul_ne_zero (pow_ne_zero m hq0) hm

/-- A nontrivial combination is eventually nonzero, even if its leading
coefficient vanishes, because the small coefficient B is eventually nonzero. -/
private theorem eventually_linear_ne
    (u v : ℂ) (A B : ℕ → ℂ) (d : ℂ)
    (huv : u ≠ 0 ∨ v ≠ 0)
    (hA : Tendsto A atTop (𝓝 d)) (hd : d ≠ 0)
    (hB : Tendsto B atTop (𝓝 0))
    (hB0 : ∀ᶠ m : ℕ in atTop, B m ≠ 0) :
    ∀ᶠ m : ℕ in atTop, u * A m - v * B m ≠ 0 := by
  by_cases hu : u = 0
  · have hv : v ≠ 0 := huv.resolve_left (by simpa [hu])
    filter_upwards [hB0] with m hm
    simp only [hu, zero_mul, zero_sub, neg_ne_zero]
    exact mul_ne_zero hv hm
  · have hh : Tendsto (fun m : ℕ => u * A m - v * B m)
        atTop (𝓝 (u * d)) := by
      have ht : Tendsto (fun m : ℕ => u * A m - v * B m)
          atTop (𝓝 (u * d - v * 0)) :=
        (tendsto_const_nhds.mul hA).sub (tendsto_const_nhds.mul hB)
      simpa using ht
    exact hh.eventually (eventually_ne_nhds (mul_ne_zero hu hd))

/-- The uniform-in-position step. The conclusion quantifies over ALL j,
not just any one fixed j. -/
private theorem eventually_all_linear_ne
    (u v A B : ℕ → ℂ) (d : ℂ)
    (hu : Tendsto (fun j : ℕ => ‖u j‖) atTop (𝓝 1))
    (hv : Tendsto (fun j : ℕ => ‖v j‖) atTop (𝓝 1))
    (hpair : ∀ j : ℕ, u j ≠ 0 ∨ v j ≠ 0)
    (hA : Tendsto A atTop (𝓝 d)) (hd : d ≠ 0)
    (hB : Tendsto B atTop (𝓝 0))
    (hB0 : ∀ᶠ m : ℕ in atTop, B m ≠ 0) :
    ∀ᶠ m : ℕ in atTop, ∀ j : ℕ, u j * A m - v j * B m ≠ 0 := by
  have hdpos : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have hul : ∀ᶠ j : ℕ in atTop, (1 / 2 : ℝ) < ‖u j‖ :=
    hu.eventually (eventually_gt_nhds (by norm_num))
  have hvl : ∀ᶠ j : ℕ in atTop, ‖v j‖ < (2 : ℝ) :=
    hv.eventually (eventually_lt_nhds (by norm_num))
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hul.and hvl)

  have hAl : ∀ᶠ m : ℕ in atTop, ‖d‖ / 2 < ‖A m‖ :=
    hA.norm.eventually (eventually_gt_nhds (by linarith))
  have hBl : ∀ᶠ m : ℕ in atTop, ‖B m‖ < ‖d‖ / 8 := by
    have hn : Tendsto (fun m : ℕ => ‖B m‖) atTop (𝓝 (0 : ℝ)) := by
      simpa using hB.norm
    exact hn.eventually (eventually_lt_nhds (by positivity))

  have hlow : ∀ t : ℕ, ∀ᶠ m : ℕ in atTop,
      ∀ j : ℕ, j < t → u j * A m - v j * B m ≠ 0 := by
    intro t
    induction t with
    | zero =>
        exact Filter.Eventually.of_forall (by intro m j hj; omega)
    | succ t ih =>
        have ht := eventually_linear_ne (u t) (v t) A B d
          (hpair t) hA hd hB hB0
        filter_upwards [ih, ht] with m hm ht'
        intro j hj
        by_cases hjt : j < t
        · exact hm j hjt
        · have hjeq : j = t := by omega
          subst j
          exact ht'

  filter_upwards [hlow K, hAl, hBl] with m hm hAm hBm
  intro j
  by_cases hj : j < K
  · exact hm j hj
  · have hjK : K ≤ j := by omega
    have huj := (hK j hjK).1
    have hvj := (hK j hjK).2
    have hleft : ‖d‖ / 4 < ‖u j‖ * ‖A m‖ := by
      calc
        ‖d‖ / 4 = (1 / 2 : ℝ) * (‖d‖ / 2) := by ring
        _ < ‖u j‖ * (‖d‖ / 2) :=
          mul_lt_mul_of_pos_right huj (by positivity)
        _ ≤ ‖u j‖ * ‖A m‖ :=
          mul_le_mul_of_nonneg_left hAm.le (norm_nonneg _)
    have hright : ‖v j‖ * ‖B m‖ < ‖d‖ / 4 := by
      calc
        ‖v j‖ * ‖B m‖ ≤ 2 * ‖B m‖ :=
          mul_le_mul_of_nonneg_right hvj.le (norm_nonneg _)
        _ < 2 * (‖d‖ / 8) :=
          mul_lt_mul_of_pos_left hBm (by norm_num)
        _ = ‖d‖ / 4 := by ring
    intro hz
    have heq := congrArg norm (sub_eq_zero.mp hz)
    simp only [norm_mul] at heq
    linarith

noncomputable def aSeq (q : ℂ) (m : ℕ) : ℂ :=
  (V sVal q (m + 1) - rVal * V sVal q m) / sVal ^ m

noncomputable def bSeq (q : ℂ) (m : ℕ) : ℂ :=
  (U rVal q (m + 1) - rVal * U rVal q m) / sVal ^ m

noncomputable def row (q : ℂ) (m j : ℕ) : ℂ :=
  U rVal q j * aSeq q m - V sVal q j * bSeq q m

private lemma aSeq_formula (q : ℂ) (m : ℕ) :
    aSeq q m =
      sVal * ConfluentBasis.confluentF sVal q (q ^ (m + 1)) -
        rVal * ConfluentBasis.confluentF sVal q (q ^ m) := by
  dsimp only [aSeq, V, Entry_8_2_2_Continuant.confluentF]
  rw [pow_succ]
  field_simp [pow_ne_zero m sVal_ne_zero]
  <;> ring

private lemma bSeq_formula (q : ℂ) (m : ℕ) :
    bSeq q m = (rVal ^ m / sVal ^ m) * rVal *
      (ConfluentBasis.confluentF rVal q (q ^ (m + 1)) -
        ConfluentBasis.confluentF rVal q (q ^ m)) := by
  dsimp only [bSeq, U, Entry_8_2_2_Continuant.confluentF]
  rw [pow_succ]
  ring

private lemma aSeq_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (aSeq q) atTop (𝓝 (sVal - rVal)) := by
  have hF := ConfluentBasis.confluentF_tendsto_one
    sVal q hq sVal_norm_one
  have hh : Tendsto
      (fun m : ℕ =>
        sVal * ConfluentBasis.confluentF sVal q (q ^ (m + 1)) -
          rVal * ConfluentBasis.confluentF sVal q (q ^ m))
      atTop (𝓝 (sVal * 1 - rVal * 1)) :=
    (tendsto_const_nhds.mul (hF.comp succ_tendsto)).sub
      (tendsto_const_nhds.mul hF)
  have he : aSeq q = fun m : ℕ =>
      sVal * ConfluentBasis.confluentF sVal q (q ^ (m + 1)) -
        rVal * ConfluentBasis.confluentF sVal q (q ^ m) := funext (aSeq_formula q)
  rw [he]
  simpa only [mul_one] using hh

private lemma bSeq_tendsto (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (bSeq q) atTop (𝓝 0) := by
  have hF := ConfluentBasis.confluentF_tendsto_one
    rVal q hq rVal_norm_one
  have hdiff : Tendsto
      (fun m : ℕ =>
        ConfluentBasis.confluentF rVal q (q ^ (m + 1)) -
          ConfluentBasis.confluentF rVal q (q ^ m))
      atTop (𝓝 0) := by
    simpa using (hF.comp succ_tendsto).sub hF
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [bSeq_formula, norm_mul, norm_div, norm_pow,
    rVal_norm_one, sVal_norm_one, one_pow, div_one, one_mul,
    norm_zero] using hdiff.norm

private lemma bSeq_eventually_ne (q : ℂ)
    (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ᶠ m : ℕ in atTop, bSeq q m ≠ 0 := by
  have hh := confluent_difference_eventually_ne
    rVal q hq hq0 rVal_norm_one
  filter_upwards [hh] with m hm
  rw [bSeq_formula]
  exact mul_ne_zero
    (mul_ne_zero
      (div_ne_zero (pow_ne_zero m rVal_ne_zero)
        (pow_ne_zero m sVal_ne_zero)) rVal_ne_zero) hm

private lemma wronskian_at (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) :
    U rVal q j * V sVal q (j + 1) -
      U rVal q (j + 1) * V sVal q j = sVal - rVal := by
  have hc : ∀ n : ℕ,
      casoratian (U rVal q) (V sVal q) (n + 1) = UV_casoratian q := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
        change casoratian (U rVal q) (V sVal q) (n + 2) = _
        rw [UV_casoratian_constant q hq n, ih]
  have hh := (hc j).trans (UV_casoratian_eq q hq)
  simpa only [casoratian, Nat.add_sub_cancel] using hh

private lemma row_recurrence (q : ℂ) (hq : ‖q‖ < 1) (m j : ℕ) :
    row q m (j + 2) =
      (1 + q ^ (j + 1)) * row q m (j + 1) - row q m j := by
  dsimp only [row]
  rw [U_recurrence_all rVal q rVal_ne_zero hq rVal_norm_one rVal_poly j,
    V_recurrence_all sVal q sVal_ne_zero hq sVal_norm_one sVal_poly j]
  ring

private lemma row_terminal (q : ℂ) (m : ℕ) :
    row q m (m + 1) = rVal * row q m m := by
  dsimp only [row, aSeq, bSeq]
  ring

/-- No infinite-product evaluation is used in this nonvanishing theorem. -/
private theorem rows_eventually_regular
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ᶠ m : ℕ in atTop,
      (∀ j : ℕ, row q m j ≠ 0) ∧ row q m 0 - row q m 1 ≠ 0 := by
  have hD : sVal - rVal ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
  have hpair (j : ℕ) : U rVal q j ≠ 0 ∨ V sVal q j ≠ 0 := by
    by_cases hu : U rVal q j = 0
    · right
      intro hv
      have hw := wronskian_at q hq j
      exact hD (by simpa [hu, hv] using hw.symm)
    · exact Or.inl hu
  have hpair01 :
      U rVal q 0 - U rVal q 1 ≠ 0 ∨
        V sVal q 0 - V sVal q 1 ≠ 0 := by
    by_cases hu : U rVal q 0 - U rVal q 1 = 0
    · right
      intro hv
      have heu := sub_eq_zero.mp hu
      have hev := sub_eq_zero.mp hv
      have hw := wronskian_at q hq 0
      rw [heu, hev] at hw
      exact hD (by simpa using hw.symm)
    · exact Or.inl hu

  have hun : Tendsto (fun j : ℕ => ‖U rVal q j‖) atTop (𝓝 1) := by
    simpa only [norm_div, norm_pow, rVal_norm_one, one_pow,
      div_one, norm_one] using (U_asymptotic q hq).norm
  have hvn : Tendsto (fun j : ℕ => ‖V sVal q j‖) atTop (𝓝 1) := by
    simpa only [norm_div, norm_pow, sVal_norm_one, one_pow,
      div_one, norm_one] using (V_asymptotic q hq).norm
  have hA := aSeq_tendsto q hq
  have hB := bSeq_tendsto q hq
  have hB0 := bSeq_eventually_ne q hq hq0
  have hall := eventually_all_linear_ne
    (U rVal q) (V sVal q) (aSeq q) (bSeq q) (sVal - rVal)
    hun hvn hpair hA hD hB hB0
  have houter := eventually_linear_ne
    (U rVal q 0 - U rVal q 1)
    (V sVal q 0 - V sVal q 1)
    (aSeq q) (bSeq q) (sVal - rVal)
    hpair01 hA hD hB hB0
  filter_upwards [hall, houter] with m hm ho
  refine ⟨hm, ?_⟩
  intro hz
  apply ho
  dsimp only [row] at hz
  linear_combination hz

/-- Recover the literal nested tails from a nonvanishing backward solution.
This lemma uses no asymptotics and makes every cancellation explicit. -/
private theorem regular_of_row
    (q a : ℂ) (m : ℕ) (hm : 1 ≤ m) (Y : ℕ → ℂ)
    (hY : ∀ j : ℕ, Y j ≠ 0)
    (hrec : ∀ j : ℕ,
      Y (j + 2) = (1 + q ^ (j + 1)) * Y (j + 1) - Y j)
    (hterminal : Y (m + 1) = -a * Y m)
    (houter : Y 0 - Y 1 ≠ 0) :
    RegularAt q a (m + 1) := by
  have htail : ∀ n k : ℕ, 1 ≤ k → k + n = m →
      tail q a n k = Y (k - 1) / Y k := by
    intro n
    induction n with
    | zero =>
        intro k hk hkm
        have hkeq : k = m := by omega
        subst k
        have hs := hrec (m - 1)
        rw [show m - 1 + 2 = m + 1 by omega,
          show m - 1 + 1 = m by omega, hterminal] at hs
        dsimp only [tail]
        apply (eq_div_iff (hY m)).mpr
        linear_combination -hs
    | succ n ih =>
        intro k hk hkm
        have hn := ih (k + 1) (by omega) (by omega)
        have hs := hrec (k - 1)
        rw [show k - 1 + 2 = k + 1 by omega,
          show k - 1 + 1 = k by omega] at hs
        rw [tail, hn]
        simp only [Nat.add_sub_cancel, one_div_div]
        field_simp [hY k]
        <;> linear_combination -hs
  constructor
  · intro n hn
    have hk : 1 ≤ m - n := by omega
    have hkn : (m - n) + n = m := by omega
    have ht := htail n (m - n) hk hkn
    have ht' : tail q a n (m + 1 - 1 - n) =
        Y (m - n - 1) / Y (m - n) := by
      simpa only [Nat.add_sub_cancel] using ht
    rw [ht']
    exact div_ne_zero (hY _) (hY _)
  · have ht : tail q a (m + 1 - 2) 1 = Y 0 / Y 1 := by
      simpa using htail (m + 1 - 2) 1 (by omega) (by omega)
    rw [ht]
    intro hz
    have he : (1 : ℂ) = Y 1 / Y 0 := by
      simpa only [one_div_div] using sub_eq_zero.mp hz
    have he' : Y 0 = Y 1 := by
      simpa only [one_mul] using (eq_div_iff (hY 0)).mp he
    exact houter (sub_eq_zero.mpr he')

private lemma one_add_omega_eq_sVal : 1 + omega = sVal := by
  dsimp only [sVal]
  linear_combination Entry_8_2_2_Omega.omega_squared_add_omega_add_one

private lemma one_sub_inv_sVal : 1 - 1 / sVal = sVal := by
  field_simp [sVal_ne_zero]
  <;> linear_combination -sVal_poly

private lemma tail_zero (n k : ℕ) (hk : 1 ≤ k) :
    tail 0 omega n k = sVal := by
  induction n generalizing k with
  | zero =>
      simpa only [tail, zero_pow (by omega : k ≠ 0), add_zero] using
        one_add_omega_eq_sVal
  | succ n ih =>
      rw [tail, ih (k + 1) (by omega),
        zero_pow (by omega : k ≠ 0), add_zero]
      exact one_sub_inv_sVal

/-- Eventual regularity needs only the open-unit-disk hypothesis. -/
theorem eventually_regular (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ N0 : ℕ, ∀ N ≥ N0, RegularAt q omega N := by
  by_cases hq0 : q = 0
  · subst q
    refine ⟨2, ?_⟩
    intro N hN
    constructor
    · intro n hn
      rw [tail_zero n (N - 1 - n) (by omega)]
      exact sVal_ne_zero
    · rw [tail_zero (N - 2) 1 (by omega), one_sub_inv_sVal]
      exact sVal_ne_zero
  · obtain ⟨M, hM⟩ :=
      Filter.eventually_atTop.mp (rows_eventually_regular q hq hq0)
    refine ⟨max (M + 1) 2, ?_⟩
    intro N hN
    have hm : 1 ≤ N - 1 := by omega
    have hmM : M ≤ N - 1 := by omega
    obtain ⟨hrows, houter⟩ := hM (N - 1) hmM
    have ht : row q (N - 1) ((N - 1) + 1) =
        -omega * row q (N - 1) (N - 1) := by
      simpa only [rVal] using row_terminal q (N - 1)
    have hh := regular_of_row q omega (N - 1) hm
      (row q (N - 1)) hrows (row_recurrence q hq (N - 1)) ht houter
    simpa only [show N - 1 + 1 = N by omega] using hh

/-- The two products in the question are automatically nonzero.
They are not premises of eventually_regular. -/
theorem product_hypotheses (q : ℂ) (hq : ‖q‖ < 1) :
    qPochInf (omega * q) q ≠ 0 ∧ qPochInf q (q ^ 3) ≠ 0 := by
  have how : ‖omega * q‖ < 1 := by
    rw [norm_mul, Entry_8_2_2_Omega.omega_norm_one, one_mul]
    exact hq
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num : (3 : ℕ) ≠ 0)
  constructor
  · change RNotes.qPochhammerInfinity (omega * q) q ≠ 0
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (omega * q) q how hq
  · change RNotes.qPochhammerInfinity q (q ^ 3) ≠ 0
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      q (q ^ 3) hq hq3

/-- The literal spelling requested in the question. -/
theorem eventually_regular_literal (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ N0 : ℕ, ∀ N ≥ N0,
      (∀ n : ℕ, n ≤ N - 2 → tail q omega n (N - 1 - n) ≠ 0) ∧
      1 - 1 / tail q omega (N - 2) 1 ≠ 0 :=
  eventually_regular q hq

end RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular


