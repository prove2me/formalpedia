-- Prove2me | Definitions.hex_ff.hex_02.Def_RNotes_P2M_PartI_theorem_6_4_1_aux
-- name    : RNotes_P2M_PartI_theorem_6_4_1_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T07:08:46.634697+00:00
-- url     : https://prove2.me/theorems/ff0275a7-ebd9-5068-a5de-044807d77b1b
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_6_4_1_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_6_4_1_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 5 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_6_4_1_aux of the rnote repository at d8d674d3.

import Definitions.hex_fa.hex_45.Def_RamanujanLostNotebook_PartI_ch06_ch6Continuants
import Definitions.hex_e1.hex_24.Def_RamanujanLostNotebook_PartI_ch06_ch6G
import Definitions.hex_fc.hex_55.Def_RamanujanLostNotebook_PartI_ch06_ch6HasCF
import Definitions.hex_60.hex_db.Def_RamanujanLostNotebook_PartI_ch06_ch6RegularCF
import Definitions.hex_3a.hex_9b.Def_RamanujanLostNotebook_PartI_ch06_ch6Term
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_e0.hex_93.Def_RNotes_P2M_PartI_entry_6_3_1_i_aux
import Definitions.hex_da.hex_eb.Def_RNotes_P2M_PartI_lemma_6_2_2_i
import Definitions.hex_ea.hex_12.Def_RNotes_P2M_PartI_lemma_6_4_1_i
import Definitions.hex_d3.hex_7b.Def_RNotes_P2M_PartI_lemma_6_4_1_ii
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_37.hex_4b.Def_RNotes_PartII_Chapter01_Entry_1_4_3
import Definitions.hex_80.hex_7b.Def_RNotes_PartII_Chapter01_Entry_1_7_3
import Definitions.hex_04.hex_15.Def_RNotes_PartII_Chapter07_EulerExpansion
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RamanujanLostNotebook.PartI
open RNotes
open Filter
open scoped Topology BigOperators

noncomputable section

/-- General continuant limit for one component. If `X (n+1) = d (n+1) * X n +
u (n+1) * Xprev n` and the invariant `X n * T (n+1) + Xprev n * (u (n+1) * T (n+2)) = Ti`
holds, with `T → K ≠ 0`, `‖c‖ < 1`, and summable coefficient errors, then
`X n → Ti / (K * (1+c))`. -/
theorem ch6_component_limit (u d X Xprev T : ℕ → ℂ) (c K Ti : ℂ)
    (hc : ‖c‖ < 1) (hK : K ≠ 0)
    (hT : Tendsto T atTop (𝓝 K))
    (hXrec : ∀ n, X (n+1) = d (n+1) * X n + u (n+1) * Xprev n)
    (hXprev_succ : ∀ n, Xprev (n+1) = X n)
    (hinv : ∀ n, X n * T (n+1) + Xprev n * (u (n+1) * T (n+2)) = Ti)
    (hsum : Summable (fun n => ‖d (n+1) + c - 1‖ + ‖u (n+1) - c‖)) :
    Tendsto X atTop (𝓝 (Ti / (K * (1+c)))) := by
  let r : ℝ := ‖c‖
  let s : ℝ := 1 - r
  have hs_pos : 0 < s := by dsimp [s, r]; linarith
  have hs_le_one : s ≤ 1 := by dsimp [s, r]; linarith [norm_nonneg c]
  have hr_nonneg : 0 ≤ r := by dsimp [r]; exact norm_nonneg c
  have hr_lt_one : r < 1 := by dsimp [r]; exact hc
  have ht_eq : ∀ n, ‖d (n+1) + c - 1‖ + ‖u (n+1) - c‖ =
      ((‖d (n+1) + c - 1‖ + ‖u (n+1) - c‖) / s) * s := by
    intro n; field_simp [ne_of_gt hs_pos]
  let t : ℕ → ℝ := fun n => (‖d (n+1) + c - 1‖ + ‖u (n+1) - c‖) / s
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n => by dsimp [t]; positivity
  have ht_summable : Summable t := hsum.div_const s
  let E : ℕ → ℂ := fun n => X n + c * Xprev n
  let M : ℕ → ℝ := fun n => max ‖E n‖ (s * max ‖X n‖ ‖Xprev n‖)
  have hM_nonneg : ∀ n, 0 ≤ M n := fun n => by dsimp [M]; positivity
  -- Coefficient limits.
  have hsum0 : Tendsto (fun n => ‖d (n+1) + c - 1‖ + ‖u (n+1) - c‖) atTop (𝓝 0) :=
    hsum.tendsto_atTop_zero
  have hu_tendsto : Tendsto (fun n => u (n+1)) atTop (𝓝 c) := by
    have h2 : Tendsto (fun n => ‖u (n+1) - c‖) atTop (𝓝 0) :=
      squeeze_zero' (Filter.Eventually.of_forall (fun n => norm_nonneg _))
        (Filter.Eventually.of_forall (fun n =>
          le_add_of_nonneg_left (norm_nonneg (d (n+1) + c - 1)))) hsum0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact h2
  have hd_tendsto : Tendsto (fun n => d (n+1)) atTop (𝓝 (1 - c)) := by
    have h2 : Tendsto (fun n => ‖d (n+1) + c - 1‖) atTop (𝓝 0) :=
      squeeze_zero' (Filter.Eventually.of_forall (fun n => norm_nonneg _))
        (Filter.Eventually.of_forall (fun n =>
          le_add_of_nonneg_right (norm_nonneg (u (n+1) - c)))) hsum0
    have h3 : Tendsto (fun n => (d (n+1) + c - 1)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa using h2
    have h4 := h3.sub (tendsto_const_nhds (x := c - 1))
    simpa using h4
  -- The key boundedness step.
  have hM_step : ∀ n, M (n+1) ≤ (1 + t n) * M n := by
    intro n
    have hBn : max ‖X n‖ ‖Xprev n‖ ≤ M n / s := by
      have h := le_max_right ‖E n‖ (s * max ‖X n‖ ‖Xprev n‖)
      rw [le_div_iff₀ hs_pos]
      nlinarith [h]
    have hXn : ‖X n‖ ≤ M n / s := le_trans (le_max_left _ _) hBn
    have hXpn : ‖Xprev n‖ ≤ M n / s := le_trans (le_max_right _ _) hBn
    have hE_bound : ‖E (n+1)‖ ≤ (1 + t n) * M n := by
      have hrecE : E (n+1) = E n + (d (n+1) + c - 1) * X n + (u (n+1) - c) * Xprev n := by
        dsimp [E]
        rw [hXprev_succ n, hXrec n]
        ring
      rw [hrecE]
      have h1 : ‖E n + (d (n+1) + c - 1) * X n + (u (n+1) - c) * Xprev n‖ ≤
          ‖E n‖ + ‖d (n+1) + c - 1‖ * ‖X n‖ + ‖u (n+1) - c‖ * ‖Xprev n‖ := by
        calc
          _ ≤ ‖E n + (d (n+1) + c - 1) * X n‖ + ‖(u (n+1) - c) * Xprev n‖ := norm_add_le _ _
          _ ≤ (‖E n‖ + ‖(d (n+1) + c - 1) * X n‖) + ‖(u (n+1) - c) * Xprev n‖ := by
                gcongr; exact norm_add_le _ _
          _ = _ := by rw [norm_mul, norm_mul]
      have h2 : ‖d (n+1) + c - 1‖ * ‖X n‖ ≤ ‖d (n+1) + c - 1‖ * (M n / s) :=
        mul_le_mul_of_nonneg_left hXn (norm_nonneg _)
      have h3 : ‖u (n+1) - c‖ * ‖Xprev n‖ ≤ ‖u (n+1) - c‖ * (M n / s) :=
        mul_le_mul_of_nonneg_left hXpn (norm_nonneg _)
      have h4 : ‖d (n+1) + c - 1‖ * (M n / s) + ‖u (n+1) - c‖ * (M n / s) =
          (t n * s) * (M n / s) := by
        rw [← add_mul, ← ht_eq n]
      have h5 : (t n * s) * (M n / s) = t n * M n := by
        field_simp [ne_of_gt hs_pos]
      have hE_le : ‖E n‖ ≤ M n := le_max_left _ _
      nlinarith [h1, h2, h3, h4, h5, hE_le]
    have hB_succ : s * max ‖X (n+1)‖ ‖X n‖ ≤ (1 + t n) * M n := by
      have hXrec' : X (n+1) = E (n+1) - c * X n := by
        dsimp [E]
        rw [hXprev_succ n]
        ring
      have hX1 : s * ‖X (n+1)‖ ≤ (1 + t n) * M n := by
        calc
          s * ‖X (n+1)‖ = s * ‖E (n+1) - c * X n‖ := by rw [hXrec']
          _ ≤ s * (‖E (n+1)‖ + r * ‖X n‖) := by
                gcongr
                calc
                  ‖E (n+1) - c * X n‖ ≤ ‖E (n+1)‖ + ‖c * X n‖ := norm_sub_le _ _
                  _ = ‖E (n+1)‖ + r * ‖X n‖ := by rw [norm_mul]
          _ ≤ s * ((1 + t n) * M n) + r * (s * ‖X n‖) := by
                have hE' : ‖E (n+1)‖ ≤ (1 + t n) * M n := hE_bound
                have hXn' : s * ‖X n‖ ≤ M n := by
                  dsimp [M]
                  exact le_trans (mul_le_mul_of_nonneg_left (le_max_left ‖X n‖ ‖Xprev n‖) hs_pos.le)
                    (le_max_right ‖E n‖ (s * max ‖X n‖ ‖Xprev n‖))
                nlinarith [hE', hXn', hs_pos, hr_nonneg]
          _ ≤ (1 + t n) * M n := by
                have hXn' : s * ‖X n‖ ≤ M n := by
                  dsimp [M]
                  exact le_trans (mul_le_mul_of_nonneg_left (le_max_left ‖X n‖ ‖Xprev n‖) hs_pos.le)
                    (le_max_right ‖E n‖ (s * max ‖X n‖ ‖Xprev n‖))
                have h1 : s * ((1 + t n) * M n) + r * (s * ‖X n‖) ≤
                    s * ((1 + t n) * M n) + r * M n := by
                  gcongr
                have hsr : s + r = 1 := by dsimp [s]; ring
                have h2 : s * ((1 + t n) * M n) + r * M n = (1 + s * t n) * M n := by
                  linear_combination (t n) * M n * hsr
                have hst : s * t n ≤ t n := by nlinarith [hs_le_one, ht_nonneg n]
                have h3 : (1 + s * t n) * M n ≤ (1 + t n) * M n := by
                  nlinarith [hst, hM_nonneg n]
                linarith [h1, h2, h3]
      have hX0 : s * ‖X n‖ ≤ (1 + t n) * M n := by
        have hXn' : s * ‖X n‖ ≤ M n := by
                  dsimp [M]
                  exact le_trans (mul_le_mul_of_nonneg_left (le_max_left ‖X n‖ ‖Xprev n‖) hs_pos.le)
                    (le_max_right ‖E n‖ (s * max ‖X n‖ ‖Xprev n‖))
        nlinarith [hXn', hs_pos, ht_nonneg n, hM_nonneg n]
      have hmax : s * max ‖X (n+1)‖ ‖X n‖ = max (s * ‖X (n+1)‖) (s * ‖X n‖) := by
        rw [mul_max_of_nonneg _ _ (le_of_lt hs_pos)]
      rw [hmax]
      exact max_le hX1 hX0
    dsimp [M] at hE_bound hB_succ ⊢
    rw [hXprev_succ n]
    exact max_le hE_bound hB_succ
  -- Boundedness of M, X, Xprev, E.
  let P : ℕ → ℝ := fun n => M 0 * ∏ j ∈ Finset.range n, (1 + t j)
  have hP_bound : ∃ C : ℝ, ∀ n, P n ≤ C := by
    have ht_norm : Summable (fun n => ‖t n‖) := by
      apply ht_summable.congr
      intro n
      rw [Real.norm_eq_abs, abs_of_nonneg (ht_nonneg n)]
    have hmult : Multipliable (fun j : ℕ => (1 + t j)) :=
      multipliable_one_add_of_summable ht_norm
    have hconv : Tendsto (fun n => ∏ j ∈ Finset.range n, (1 + t j)) atTop
        (𝓝 (∏' j : ℕ, (1 + t j))) := hmult.tendsto_prod_tprod_nat
    obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hconv).exists_norm_le
    refine ⟨M 0 * C, fun n => ?_⟩
    have h := hC _ ⟨n, rfl⟩
    have hprod_nonneg : 0 ≤ ∏ j ∈ Finset.range n, (1 + t j) :=
      Finset.prod_nonneg (fun j _ => by linarith [ht_nonneg j])
    have hprod_le : ∏ j ∈ Finset.range n, (1 + t j) ≤ C := by
      simpa only [Real.norm_eq_abs, abs_of_nonneg hprod_nonneg] using h
    exact mul_le_mul_of_nonneg_left hprod_le (hM_nonneg 0)
  have hM_le_P : ∀ n, M n ≤ P n := by
    intro n
    induction n with
    | zero => simp [P]
    | succ n ih =>
      have hstep := hM_step n
      have hmul : (1 + t n) * M n ≤ (1 + t n) * P n :=
        mul_le_mul_of_nonneg_left ih (by linarith [ht_nonneg n])
      have heq : (1 + t n) * P n = P (n+1) := by
        dsimp [P]
        rw [Finset.prod_range_succ]
        ring
      calc
        M (n+1) ≤ (1 + t n) * M n := hstep
        _ ≤ (1 + t n) * P n := hmul
        _ = P (n+1) := heq
  obtain ⟨C, hC⟩ := hP_bound
  have hM_bound : ∀ n, M n ≤ C := fun n => le_trans (hM_le_P n) (hC n)
  have hX_bound : ∀ n, ‖X n‖ ≤ C / s := by
    intro n
    have hB : s * max ‖X n‖ ‖Xprev n‖ ≤ M n := by
      dsimp [M]
      exact le_max_right _ _
    have hB2 : max ‖X n‖ ‖Xprev n‖ ≤ C / s := by
      rw [le_div_iff₀ hs_pos]
      nlinarith [hB, hM_bound n]
    exact le_trans (le_max_left _ _) hB2
  have hXprev_bound : ∀ n, ‖Xprev n‖ ≤ C / s := by
    intro n
    have hB : s * max ‖X n‖ ‖Xprev n‖ ≤ M n := by
      dsimp [M]
      exact le_max_right _ _
    have hB2 : max ‖X n‖ ‖Xprev n‖ ≤ C / s := by
      rw [le_div_iff₀ hs_pos]
      nlinarith [hB, hM_bound n]
    exact le_trans (le_max_right _ _) hB2
  have hE_bound : ∀ n, ‖E n‖ ≤ C := by
    intro n
    exact le_trans (by dsimp [M]; exact le_max_left _ _) (hM_bound n)
  -- Limit of E.
  have hT1 : Tendsto (fun n => T (n+1)) atTop (𝓝 K) :=
    hT.comp (tendsto_atTop_atTop.2 (fun N => ⟨N, fun n hn => by omega⟩))
  have hT2 : Tendsto (fun n => T (n+2)) atTop (𝓝 K) :=
    hT.comp (tendsto_atTop_atTop.2 (fun N => ⟨N+2, fun n hn => by omega⟩))
  have huT : Tendsto (fun n => u (n+1) * T (n+2) - c * T (n+1)) atTop (𝓝 0) := by
    have h := (hu_tendsto.mul hT2).sub ((tendsto_const_nhds (x := c)).mul hT1)
    simpa using h
  have hprod : Tendsto (fun n => Xprev n * (u (n+1) * T (n+2) - c * T (n+1))) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, norm_mul]
    have hbound : Tendsto (fun n => (C / s) * ‖u (n+1) * T (n+2) - c * T (n+1)‖) atTop (𝓝 0) := by
      simpa using huT.norm.const_mul (C / s)
    apply squeeze_zero' (Filter.Eventually.of_forall (fun _ => by positivity)) ?_ hbound
    apply Filter.Eventually.of_forall
    intro n
    exact mul_le_mul_of_nonneg_right (hXprev_bound n) (norm_nonneg _)
  have hET : Tendsto (fun n => E n * T (n+1)) atTop (𝓝 Ti) := by
    have h := (tendsto_const_nhds (x := Ti)).sub hprod
    rw [sub_zero] at h
    apply h.congr
    intro n
    have hi := hinv n
    have hi' : X n * T (n+1) = Ti - Xprev n * (u (n+1) * T (n+2)) := by
      rw [eq_sub_iff_add_eq]
      exact hi
    dsimp [E]
    rw [show (X n + c * Xprev n) * T (n+1) = X n * T (n+1) + c * Xprev n * T (n+1) by ring]
    rw [hi']
    ring
  have hE_lim : Tendsto E atTop (𝓝 (Ti / K)) := by
    have h := hET.div hT1 hK
    refine h.congr' ?_
    filter_upwards [hT1.eventually_ne hK] with n hn
    change E n * T (n+1) / T (n+1) = E n
    field_simp [hn]
  -- Final extraction.
  have h1c : 1 + c ≠ 0 := by
    intro h
    have hc1 : c = -1 := by linear_combination h
    have : ‖c‖ = 1 := by rw [hc1, norm_neg, norm_one]
    linarith
  let L : ℂ := Ti / (K * (1+c))
  have hL : L * (1+c) = Ti / K := by
    dsimp [L]
    field_simp [hK, h1c]
  have hdelta : Tendsto (fun n => X n - L) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero]
    refine tendsto_order.2 ⟨?_, ?_⟩
    · intro a' ha'
      exact Filter.Eventually.of_forall (fun n => lt_of_lt_of_le ha' (norm_nonneg (X n - L)))
    · intro b hb
      have hbpos : 0 < b := hb
      have heps : Tendsto (fun n => E n - Ti / K) atTop (𝓝 0) := by
        simpa using hE_lim.sub (tendsto_const_nhds (x := Ti / K))
      have hsb : 0 < s * b / 2 := by positivity
      have hev : ∀ᶠ n in atTop, ‖E n - Ti / K‖ ≤ s * b / 2 :=
        heps.norm.eventually (eventually_le_nhds (by simpa using hsb))
      obtain ⟨N, hN⟩ := eventually_atTop.1 hev
      have hstep : ∀ m, ‖X (N+m) - L‖ ≤ r^m * ‖X N - L‖ + b/2 := by
        intro m
        induction m with
        | zero => simp; linarith [hbpos]
        | succ m ih =>
          have hrec : X (N+m+1) - L = (E (N+m+1) - Ti/K) - c * (X (N+m) - L) := by
            have hE : E (N+m+1) = X (N+m+1) + c * X (N+m) := by
              dsimp [E]
              rw [hXprev_succ (N+m)]
            rw [hE]
            rw [show Ti / K = L * (1+c) from hL.symm]
            ring
          calc
            ‖X (N+m+1) - L‖ = ‖(E (N+m+1) - Ti/K) - c * (X (N+m) - L)‖ := by rw [hrec]
            _ ≤ ‖E (N+m+1) - Ti/K‖ + r * ‖X (N+m) - L‖ := by
                  calc
                    _ ≤ ‖E (N+m+1) - Ti/K‖ + ‖c * (X (N+m) - L)‖ := norm_sub_le _ _
                    _ = _ := by rw [norm_mul]
            _ ≤ s*b/2 + r * (r^m * ‖X N - L‖ + b/2) := by
                  have hN' := hN (N+m+1) (by omega)
                  nlinarith [ih, hN', hr_nonneg]
            _ = r^(m+1) * ‖X N - L‖ + b/2 := by
                  have hsr : s + r = 1 := by dsimp [s]; ring
                  rw [pow_succ]
                  linear_combination (b/2) * hsr
      have hrnorm : ‖r‖ < 1 := by
        rw [Real.norm_eq_abs, abs_of_nonneg hr_nonneg]
        exact hr_lt_one
      have hpow : Tendsto (fun m => r^m) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_norm_lt_one hrnorm
      have hb2 : 0 < b/2 := by linarith
      have hpow2 : ∀ᶠ m in atTop, r^m * ‖X N - L‖ < b/2 := by
        have hlim : Tendsto (fun m : ℕ => r^m * ‖X N - L‖) atTop (𝓝 0) := by
          simpa [mul_comm] using hpow.const_mul ‖X N - L‖
        exact hlim.eventually (eventually_lt_nhds hb2)
      obtain ⟨M0, hM0⟩ := eventually_atTop.1 hpow2
      refine eventually_atTop.2 ⟨N+M0, fun n hn => ?_⟩
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
      have hm : M0 ≤ m := by omega
      have hb1 := hstep m
      have hb2 := hM0 m hm
      linarith [hb1, hb2]
  have hX_lim : Tendsto X atTop (𝓝 L) := by
    have h := hdelta.add (tendsto_const_nhds (x := L))
    simpa using h
  simpa [L] using hX_lim

private theorem ch641_qPoch_eq (a q : ℂ) (n : ℕ) :
    qPoch a q n = Upstream.finiteQPoch a q n := by
  unfold qPoch
  exact (finiteQPoch_eq_prod_range a q n).symm

/-- Uniform upper bound for the shifted Euler products. -/
theorem ch641_W_upper (b q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖qPochhammerInfinity ((-b*q) * q^m) q‖ ≤ C := by
  have hlim : Tendsto (fun m : ℕ => qPochhammerInfinity ((-b*q) * q^m) q) atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hlim).exists_norm_le
  exact ⟨C, (norm_nonneg _).trans (hC _ ⟨0, rfl⟩), fun m => hC _ ⟨m, rfl⟩⟩

/-- Uniform lower bound for the shifted Euler products, using `hb`. -/
theorem ch641_W_lower (b q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, C ≤ ‖qPochhammerInfinity ((-b*q) * q^m) q‖ := by
  have hlim : Tendsto (fun m : ℕ => qPochhammerInfinity ((-b*q) * q^m) q) atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq
  have hinv : Tendsto (fun m : ℕ => (qPochhammerInfinity ((-b*q) * q^m) q)⁻¹) atTop (𝓝 1) := by
    simpa using hlim.inv₀ (one_ne_zero : (1:ℂ) ≠ 0)
  obtain ⟨C, hC⟩ := (Metric.isBounded_range_of_tendsto _ hinv).exists_norm_le
  have hWne : ∀ m : ℕ, qPochhammerInfinity ((-b*q) * q^m) q ≠ 0 := by
    intro m
    apply qPochhammerInfinity_ne_zero_of_finiteQPoch ((-b*q)*q^m) q hq
    intro k
    apply finiteQPoch_ne_zero_of_factors
    intro j
    rw [qPochhammerFactor]
    have hpow : ((-b*q)*q^m)*q^j = -b*q^(m+j+1) := by
      rw [show (-b*q)*q^m = -b*q^(m+1) by rw [pow_succ']; ring]
      rw [pow_add]; ring
    rw [hpow]
    simpa using hb (m+j)
  have hC0 : 0 < C := by
    have h := hC _ ⟨0, rfl⟩
    have hne : (qPochhammerInfinity ((-b*q) * q^0) q)⁻¹ ≠ 0 := inv_ne_zero (hWne 0)
    have : 0 < ‖(qPochhammerInfinity ((-b*q) * q^0) q)⁻¹‖ := norm_pos_iff.mpr hne
    linarith
  refine ⟨1/C, one_div_pos.mpr hC0, fun m => ?_⟩
  have hpos : 0 < ‖qPochhammerInfinity ((-b*q) * q^m) q‖ := norm_pos_iff.mpr (hWne m)
  have h := hC _ ⟨m, rfl⟩
  rw [norm_inv] at h
  rw [inv_le_iff_one_le_mul₀ hpos] at h
  rw [div_le_iff₀ hC0]
  rwa [mul_comm]

/-- The tail limit for Theorem 6.4.1: for `c = a*q` with `‖c‖ < 1`,
`P(c, b q^n, l q^(n+1); q) → (-c q; q)_∞`. -/
theorem ch641_tail_limit (a b l q : ℂ) (hq : ‖q‖ < 1)
    (hb : ∀ k : ℕ, 1 + b * q ^ (k + 1) ≠ 0) (hasmall : ‖a * q‖ < 1) :
    Tendsto (fun n : ℕ => ch6P (a*q) (b * q^n) (l * q^(n+1)) q) atTop
      (𝓝 (qPochhammerInfinity (-(a*q) * q) q)) := by
  let c : ℂ := a * q
  let W : ℕ → ℂ := fun n => qPochhammerInfinity ((-b*q) * q^n) q
  let Gterm : ℕ → ℕ → ℂ := fun n k => ch6Term c (b * q^n) (l * q^(n+1)) q k
  let G : ℕ → ℂ := fun n => ∑' k : ℕ, Gterm n k
  have hc : ‖c‖ < 1 := by simpa [c] using hasmall
  have hW : Tendsto W atTop (𝓝 1) :=
    tendsto_qPochhammerInfinity_parameter_qpow (-b*q) q hq
  obtain ⟨C1, hC10, hC1⟩ := ch641_W_upper b q hq
  obtain ⟨C2, hC20, hC2⟩ := ch641_W_lower b q hq hb
  obtain ⟨C3, hC30, hC3⟩ := RNotes.PartII.Chapter07.EulerExpansion.inv_bound q hq
  have hC1pos : 0 < C1 := lt_of_lt_of_le hC20 ((hC2 0).trans (hC1 0))
  have hGterm_form : ∀ n k, Gterm n k =
      (∏ j ∈ Finset.range k, (c + l * q^(n+1) * q^j)) *
        (q^(k*(k+1)/2) / qPoch q q k) / qPoch (-(b*q^(n+1))) q k := by
    intro n k
    unfold Gterm ch6Term
    rw [show -(b * q^n) * q = -(b * q^(n+1)) by rw [pow_succ']; ring]
    have hdiv : ∀ A B C D : ℂ, A * B / (C * D) = (A * (B / C)) / D := by
      intro A B C D
      by_cases hC : C = 0
      · subst C; simp
      · by_cases hD : D = 0
        · subst D; simp
        · field_simp [hC, hD]
    rw [hdiv]
  have hterm_lim : ∀ k : ℕ, Tendsto (fun n : ℕ => Gterm n k) atTop
      (𝓝 (RNotes.PartII.Chapter07.EulerExpansion.eTerm q (-c) k)) := by
    intro k
    have hq1 : Tendsto (fun n : ℕ => q^(n+1)) atTop (𝓝 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq
      have hcomp := (Filter.tendsto_add_atTop_iff_nat 1).mpr h
      simpa using hcomp
    have hP : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range k, (c + l * q^(n+1) * q^j))
        atTop (𝓝 (c^k)) := by
      have h : Tendsto (fun n : ℕ => ∏ j ∈ Finset.range k, (c + l * q^(n+1) * q^j))
          atTop (𝓝 (∏ _j ∈ Finset.range k, c)) := by
        refine tendsto_finsetProd (f := fun j (n : ℕ) => c + l * q^(n+1) * q^j)
          (a := fun _ => c) (Finset.range k) (fun j _ => ?_)
        have hj0 : Tendsto (fun n : ℕ => l * q^(n+1) * q^j) atTop (𝓝 0) := by
          simpa using (hq1.const_mul l).mul_const (q^j)
        simpa using (tendsto_const_nhds (x := c)).add hj0
      simpa [Finset.prod_const, Finset.card_range] using h
    have hD : Tendsto (fun n : ℕ => qPoch (-(b*q^(n+1))) q k) atTop (𝓝 1) := by
      have h := tendsto_finiteQPoch_parameter_qpow (-(b*q)) q hq k
      have hqPoch : (fun n : ℕ => qPoch (-(b*q^(n+1))) q k) =
          (fun n : ℕ => Upstream.finiteQPoch ((-b*q) * q^n) q k) := by
        funext n
        rw [ch641_qPoch_eq]
        have harg : -(b*q^(n+1)) = (-b*q)*q^n := by
          rw [pow_succ']; ring
        rw [harg]
      rw [hqPoch]
      simpa [neg_mul, mul_assoc] using h
    have hconst : Tendsto (fun _ : ℕ => q^(k*(k+1)/2) / qPoch q q k) atTop
        (𝓝 (q^(k*(k+1)/2) / qPoch q q k)) := tendsto_const_nhds
    have hmain := (hP.mul hconst).div hD (by norm_num : (1:ℂ) ≠ 0)
    have heq : (fun n : ℕ => Gterm n k) =
        (fun n : ℕ => (∏ j ∈ Finset.range k, (c + l * q^(n+1) * q^j)) *
          (q^(k*(k+1)/2) / qPoch q q k) / qPoch (-(b*q^(n+1))) q k) := by
      funext n
      exact hGterm_form n k
    rw [heq]
    have hlimval : (c^k * (q^(k*(k+1)/2) / qPoch q q k)) / 1 =
        RNotes.PartII.Chapter07.EulerExpansion.eTerm q (-c) k := by
      rw [div_one]
      unfold RNotes.PartII.Chapter07.EulerExpansion.eTerm
      have hsign : (-1:ℂ)^k * (-c)^k = c^k := by
        rw [show (-c)^k = (-1:ℂ)^k * c^k by rw [← mul_pow, neg_one_mul]]
        rw [show (-1:ℂ)^k * ((-1:ℂ)^k * c^k) = ((-1:ℂ)^k * (-1:ℂ)^k) * c^k by ring]
        rw [show (-1:ℂ)^k * (-1:ℂ)^k = 1 by
          rw [← pow_add, show k + k = 2 * k by ring, pow_mul]; simp]
        rw [one_mul]
      rw [ch641_qPoch_eq]
      have harg : (-1:ℂ)^k * q^(k*(k+1)/2) * (-c)^k = q^(k*(k+1)/2) * c^k := by
        have hcomm : (-1:ℂ)^k * q^(k*(k+1)/2) * (-c)^k =
            q^(k*(k+1)/2) * ((-1:ℂ)^k * (-c)^k) := by ring
        rw [hcomm, hsign]
      rw [harg]
      ring
    rw [hlimval] at hmain
    exact hmain
  have hbound : ∀ n k, ‖Gterm n k‖ ≤
      ((C1/C2) * C3) * ((‖c‖+‖l‖)^k * ‖q‖^(k*(k+1)/2)) := by
    intro n k
    have hPbound : ‖∏ j ∈ Finset.range k, (c + l * q^(n+1) * q^j)‖ ≤ (‖c‖+‖l‖)^k := by
      rw [norm_prod]
      calc
        ∏ j ∈ Finset.range k, ‖c + l * q^(n+1) * q^j‖
            ≤ ∏ j ∈ Finset.range k, (‖c‖+‖l‖) := by
              apply Finset.prod_le_prod
              · intro j hj; positivity
              · intro j hj
                calc
                  ‖c + l * q^(n+1) * q^j‖ ≤ ‖c‖ + ‖l * q^(n+1) * q^j‖ := norm_add_le _ _
                  _ ≤ ‖c‖ + ‖l‖ := by
                    have hqle1 : ‖q‖^(n+1) ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
                    have hqlej : ‖q‖^j ≤ 1 := pow_le_one₀ (norm_nonneg q) hq.le
                    have hnorm : ‖l * q^(n+1) * q^j‖ = ‖l‖ * ‖q‖^(n+1) * ‖q‖^j := by
                      rw [norm_mul, norm_mul, norm_pow, norm_pow]
                    rw [hnorm]
                    have hX : ‖l‖ * ‖q‖^(n+1) * ‖q‖^j ≤ ‖l‖ := by
                      have h1 : ‖q‖^(n+1) * ‖q‖^j ≤ 1 :=
                        mul_le_one₀ hqle1 (pow_nonneg (norm_nonneg q) _) hqlej
                      calc ‖l‖ * ‖q‖^(n+1) * ‖q‖^j = ‖l‖ * (‖q‖^(n+1) * ‖q‖^j) := by ring
                        _ ≤ ‖l‖ := mul_le_of_le_one_right (norm_nonneg l) h1
                    linarith
                  _ = _ := rfl
        _ = (‖c‖+‖l‖)^k := by rw [Finset.prod_const, Finset.card_range]
    have hqPoch_inv : ‖qPoch q q k‖⁻¹ ≤ C3 := by
      rw [← norm_inv, ch641_qPoch_eq]
      exact hC3 k
    have hD_lower : C2/C1 ≤ ‖qPoch (-(b*q^(n+1))) q k‖ := by
      rw [ch641_qPoch_eq]
      have harg1 : -(b*q^(n+1)) = (-b*q)*q^n := by
        rw [pow_succ']; ring
      have harg2 : (-b*q)*q^n*q^k = (-b*q)*q^(n+k) := by
        rw [pow_add]; ring
      have hpos2 : 0 < ‖qPochhammerInfinity ((-b*q)*q^(n+k)) q‖ :=
        lt_of_lt_of_le hC20 (hC2 (n+k))
      have htail : qPochhammerInfinity ((-b*q)*q^n*q^k) q ≠ 0 := by
        rw [harg2]; exact norm_pos_iff.mp hpos2
      have hdiv := qPochhammerInfinity_div_shift ((-b*q)*q^n) q hq k htail
      rw [harg2] at hdiv
      rw [harg1, ← hdiv, norm_div, div_le_div_iff₀ hC1pos hpos2]
      calc C2 * ‖qPochhammerInfinity ((-b*q)*q^(n+k)) q‖ ≤ C2 * C1 :=
            mul_le_mul_of_nonneg_left (hC1 (n+k)) hC20.le
        _ ≤ ‖qPochhammerInfinity ((-b*q)*q^n) q‖ * C1 :=
            mul_le_mul_of_nonneg_right (hC2 n) hC1pos.le
    have hDpos : 0 < ‖qPoch (-(b*q^(n+1))) q k‖ := by
      have h := hD_lower
      have : 0 < C2/C1 := div_pos hC20 hC1pos
      linarith
    have hD_inv : 1 / ‖qPoch (-(b*q^(n+1))) q k‖ ≤ C1/C2 := by
      rw [div_le_div_iff₀ hDpos hC20, one_mul, mul_comm C1]
      have h := hD_lower
      rwa [div_le_iff₀ hC1pos] at h
    rw [hGterm_form n k]
    rw [norm_div, norm_mul, norm_div, norm_pow]
    have h2 : ‖q‖^(k*(k+1)/2) / ‖qPoch q q k‖ ≤ ‖q‖^(k*(k+1)/2) * C3 := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hqPoch_inv (pow_nonneg (norm_nonneg q) _)
    calc
      ‖∏ j ∈ Finset.range k, (c + l * q^(n+1) * q^j)‖ *
          (‖q‖^(k*(k+1)/2) / ‖qPoch q q k‖) / ‖qPoch (-(b*q^(n+1))) q k‖
          = (‖∏ j ∈ Finset.range k, (c + l * q^(n+1) * q^j)‖ *
              (‖q‖^(k*(k+1)/2) / ‖qPoch q q k‖)) *
              (1 / ‖qPoch (-(b*q^(n+1))) q k‖) := by ring
      _ ≤ ((‖c‖+‖l‖)^k * (‖q‖^(k*(k+1)/2) * C3)) * (C1/C2) := by
        apply mul_le_mul
        · exact mul_le_mul hPbound h2 (by positivity) (by positivity)
        · exact hD_inv
        · positivity
        · positivity
      _ = ((C1/C2) * C3) * ((‖c‖+‖l‖)^k * ‖q‖^(k*(k+1)/2)) := by ring
  have hG : Tendsto G atTop (𝓝 (qPochhammerInfinity (-c*q) q)) := by
    have hsum : Summable (fun k : ℕ => ((C1/C2) * C3) *
        ((‖c‖+‖l‖)^k * ‖q‖^(k*(k+1)/2))) := by
      have htri := RNotes.PartII.Chapter07.EulerExpansion.summable_tri (‖c‖+‖l‖) q (by positivity) hq
      exact htri.mul_left _
    have hlim := tendsto_tsum_of_dominated_convergence hsum hterm_lim
      (Filter.Eventually.of_forall (fun n k => hbound n k))
    have hval : (∑' k : ℕ, RNotes.PartII.Chapter07.EulerExpansion.eTerm q (-c) k) =
        qPochhammerInfinity (-c*q) q := by
      simpa [RNotes.PartII.Chapter07.EulerExpansion.eSeries] using
        (RNotes.PartII.Chapter07.EulerExpansion.eSeries_eq q (-c) hq)
    rw [hval] at hlim
    exact hlim
  have hmain : Tendsto (fun n => W n * G n) atTop (𝓝 (qPochhammerInfinity (-c*q) q)) := by
    have h := hW.mul hG
    simpa using h
  have heq : (fun n : ℕ => W n * G n) =
      (fun n : ℕ => ch6P c (b * q^n) (l * q^(n+1)) q) := by
    funext n
    show qPochhammerInfinity ((-b*q) * q^n) q * G n =
      qPochInf (-(b * q^n) * q) q * ch6G c (b * q^n) (l * q^(n+1)) q
    rw [show (-b*q) * q^n = -(b * q^n) * q by ring]
    rfl
  rw [heq] at hmain
  simpa [c] using hmain

end
end RamanujanLostNotebook.PartI


