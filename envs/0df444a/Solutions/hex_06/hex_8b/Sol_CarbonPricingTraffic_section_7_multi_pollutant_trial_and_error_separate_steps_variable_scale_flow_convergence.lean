-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_flow_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:04:25.121672+00:00
-- url     : https://prove2.me/submissions/af02670f-017c-49ae-abc2-eaf9682db59f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_c2.hex_be.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale
import Theorems.hex_57.hex_2a.Thm_CarbonPricingTraffic_slowly_varying_tendsto_zero
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (hdiv : ¬ Summable α) :
    Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  obtain ⟨hfej, hsumb⟩ := section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale N τ
    μ hμ hsm g B w hw α hα hαC xs hxs ls hls xstar hxstar hB hcs lam h0 hstep
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  set C0 := ∑ j, ∑ ip, g j ip ^ 2 with hC0
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hC00 : 0 ≤ C0 := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Dw : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 / w j with hDw
  have hDw0 : ∀ k, 0 ≤ Dw k := fun k =>
    Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hDwle : ∀ k, Dw k ≤ Dw 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      have := hfej k
      have : 0 ≤ α k * μ * E k := mul_nonneg (mul_nonneg (hα k).le hμ.le) (hE0 k)
      change Dw (k + 1) ≤ Dw k - α k * μ * E k at *
      linarith
  set Wsum := ∑ j, w j with hWsum
  have hwle : ∀ j, w j ≤ Wsum := fun j =>
    Finset.single_le_sum (f := w) (fun j _ => (hw j).le) (Finset.mem_univ j)
  set Ws2 := ∑ j, w j ^ 2 with hWs2
  have hw2le : ∀ j, w j ^ 2 ≤ Ws2 := fun j =>
    Finset.single_le_sum (f := fun j => w j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ j)
  have hWs20 : 0 ≤ Ws2 := Finset.sum_nonneg fun j _ => sq_nonneg _
  set Dm := Wsum * Dw 0 with hDm
  have hDle : ∀ k, D k ≤ Dm := by
    intro k
    have h1 : D k ≤ Wsum * Dw k := by
      simp only [hD, hDw, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hwj := hw j
      have e : (lam k j - ls j) ^ 2 = w j * ((lam k j - ls j) ^ 2 / w j) := by
        field_simp
      calc (lam k j - ls j) ^ 2 = w j * ((lam k j - ls j) ^ 2 / w j) := e
        _ ≤ Wsum * ((lam k j - ls j) ^ 2 / w j) :=
          mul_le_mul_of_nonneg_right (hwle j) (div_nonneg (sq_nonneg _) hwj.le)
    have hWs0 : 0 ≤ Wsum := Finset.sum_nonneg fun j _ => (hw j).le
    exact h1.trans (mul_le_mul_of_nonneg_left (hDwle k) hWs0)
  -- price errors are bounded
  -- Cauchy–Schwarz for the price-to-flow map
  have hCS : ∀ d : J → ℝ, ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ (∑ j, d j ^ 2) * C0 := by
    intro d
    calc ∑ ip, (∑ j, d j * g j ip) ^ 2 ≤ ∑ ip, ((∑ j, d j ^ 2) * ∑ j, g j ip ^ 2) :=
          Finset.sum_le_sum fun ip _ => Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ j, d j ^ 2) * ∑ ip, ∑ j, g j ip ^ 2 := by rw [Finset.mul_sum]
      _ = (∑ j, d j ^ 2) * C0 := by rw [hC0, Finset.sum_comm]
  -- the flow errors are bounded
  set R2 := Dm * C0 / μ ^ 2 with hR2
  have hEb : ∀ k, E k ≤ R2 := by
    intro k
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam k) xstar (xs (lam k))
      hxstar (hxs _ (hnn k))).2
    have h2 := hCS (fun j => lam k j - ls j)
    rw [hR2, le_div_iff₀ (pow_pos hμ 2)]
    have : D k * C0 ≤ Dm * C0 := mul_le_mul_of_nonneg_right (hDle k) hC00
    change μ ^ 2 * E k ≤ _ at h
    linarith
  have hR20 : 0 ≤ R2 := (hE0 0).trans (hEb 0)
  -- excess emissions are bounded
  set β := ∑ j, (Gt j xstar - B j) ^ 2 with hβ
  have hβ0 : 0 ≤ β := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set W := 2 * (C0 * R2 + β) with hW
  have hW0 : 0 ≤ W := by rw [hW]; exact mul_nonneg zero_le_two (add_nonneg (mul_nonneg hC00 hR20) hβ0)
  have hexc : ∀ k, ∑ j, (Gt j (xs (lam k)) - B j) ^ 2 ≤ W := by
    intro k
    have hj : ∀ j, (Gt j (xs (lam k)) - B j) ^ 2 ≤
        2 * ((∑ ip, g j ip ^ 2) * E k) + 2 * (Gt j xstar - B j) ^ 2 := by
      intro j
      have hd : Gt j (xs (lam k)) - Gt j xstar = ∑ ip, g j ip * (xs (lam k) ip - xstar ip) := by
        simp only [hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
      have hcs : (Gt j (xs (lam k)) - Gt j xstar) ^ 2 ≤ (∑ ip, g j ip ^ 2) * E k := by
        rw [hd]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      nlinarith [sq_nonneg (Gt j (xs (lam k)) - Gt j xstar - (Gt j xstar - B j))]
    calc ∑ j, (Gt j (xs (lam k)) - B j) ^ 2
        ≤ ∑ j, (2 * ((∑ ip, g j ip ^ 2) * E k) + 2 * (Gt j xstar - B j) ^ 2) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = 2 * (C0 * E k) + 2 * β := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
      _ ≤ W := by
          have := mul_le_mul_of_nonneg_left (hEb k) hC00
          rw [hW]; linarith
  -- one price step is short
  set W' := Ws2 * W with hW'
  have hW'0 : 0 ≤ W' := mul_nonneg hWs20 hW0
  have hpstep : ∀ k, ∑ j, (lam (k + 1) j - lam k j) ^ 2 ≤ α k ^ 2 * W' := by
    intro k
    have hj : ∀ j, (lam (k + 1) j - lam k j) ^ 2 ≤
        α k ^ 2 * (Ws2 * (Gt j (xs (lam k)) - B j) ^ 2) := by
      intro j
      rw [hstep k j]
      have h := abs_max_sub_max_le_abs (lam k j + α k * w j * (Gt j (xs (lam k)) - B j))
        (lam k j) 0
      rw [max_comm (lam k j + _) 0, max_comm (lam k j) 0, max_eq_right (hnn k j)] at h
      have heq : lam k j + α k * w j * (Gt j (xs (lam k)) - B j) - lam k j =
          α k * w j * (Gt j (xs (lam k)) - B j) := by ring
      rw [heq] at h
      have h2 : (max 0 (lam k j + α k * w j * (Gt j (xs (lam k)) - B j)) - lam k j) ^ 2 ≤
          (α k * w j * (Gt j (xs (lam k)) - B j)) ^ 2 := by
        rw [← sq_abs, ← sq_abs (α k * w j * _)]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      refine h2.trans ?_
      have h3 : (α k * w j * (Gt j (xs (lam k)) - B j)) ^ 2 =
          α k ^ 2 * (w j ^ 2 * (Gt j (xs (lam k)) - B j) ^ 2) := by ring
      rw [h3]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hw2le j) (sq_nonneg _)) (sq_nonneg _)
    calc ∑ j, (lam (k + 1) j - lam k j) ^ 2
        ≤ ∑ j, α k ^ 2 * (Ws2 * (Gt j (xs (lam k)) - B j) ^ 2) :=
          Finset.sum_le_sum fun j _ => hj j
      _ = α k ^ 2 * (Ws2 * ∑ j, (Gt j (xs (lam k)) - B j) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ α k ^ 2 * W' :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hexc k) hWs20) (sq_nonneg _)
  -- one flow step is short
  have hfstep : ∀ k, μ ^ 2 * ∑ ip, (xs (lam (k + 1)) ip - xs (lam k) ip) ^ 2 ≤
      α k ^ 2 * (W' * C0) := by
    intro k
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g (lam k) (lam (k + 1))
      (xs (lam k)) (xs (lam (k + 1))) (hxs _ (hnn k)) (hxs _ (hnn (k + 1)))).2
    have h2 := hCS (fun j => lam (k + 1) j - lam k j)
    have h3 := mul_le_mul_of_nonneg_right (hpstep k) hC00
    have e : α k ^ 2 * W' * C0 = α k ^ 2 * (W' * C0) := by ring
    linarith
  -- the flow error changes by O(α_k)
  set Q := 4 * W' * C0 * R2 with hQ
  have hQ0 : 0 ≤ Q := by
    rw [hQ]; exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hW'0) hC00) hR20
  have hEstep : ∀ k, |E (k + 1) - E k| ≤ (Real.sqrt Q / μ + 1) * α k := by
    intro k
    set u : N.Flow := fun ip => xs (lam (k + 1)) ip - xstar ip
    set v : N.Flow := fun ip => xs (lam k) ip - xstar ip
    have hdiff : E (k + 1) - E k = ∑ ip, (u ip - v ip) * (u ip + v ip) := by
      simp only [hE, u, v, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ip _ => by ring
    have huv : ∑ ip, (u ip - v ip) ^ 2 = ∑ ip, (xs (lam (k + 1)) ip - xs (lam k) ip) ^ 2 :=
      Finset.sum_congr rfl fun ip _ => by simp only [u, v]; ring
    have hplus : ∑ ip, (u ip + v ip) ^ 2 ≤ 4 * R2 := by
      have : ∑ ip, (u ip + v ip) ^ 2 ≤ ∑ ip, (2 * u ip ^ 2 + 2 * v ip ^ 2) :=
        Finset.sum_le_sum fun ip _ => by nlinarith [sq_nonneg (u ip - v ip)]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at this
      have h1 := hEb (k + 1)
      have h2 := hEb k
      change ∑ ip, u ip ^ 2 ≤ R2 at h1
      change ∑ ip, v ip ^ 2 ≤ R2 at h2
      linarith
    have hsq : (E (k + 1) - E k) ^ 2 ≤
        (∑ ip, (u ip - v ip) ^ 2) * ∑ ip, (u ip + v ip) ^ 2 := by
      rw [hdiff]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    have hkey : (μ * (E (k + 1) - E k)) ^ 2 ≤ (α k * Real.sqrt Q) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ0]
      have hf := hfstep k
      rw [← huv] at hf
      have hp0 : 0 ≤ ∑ ip, (u ip + v ip) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
      calc μ ^ 2 * (E (k + 1) - E k) ^ 2
          ≤ μ ^ 2 * ((∑ ip, (u ip - v ip) ^ 2) * ∑ ip, (u ip + v ip) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (sq_nonneg _)
        _ = (μ ^ 2 * ∑ ip, (u ip - v ip) ^ 2) * ∑ ip, (u ip + v ip) ^ 2 := by ring
        _ ≤ (α k ^ 2 * (W' * C0)) * (4 * R2) := mul_le_mul hf hplus hp0 (mul_nonneg (sq_nonneg _) (mul_nonneg hW'0 hC00))
        _ = α k ^ 2 * Q := by rw [hQ]; ring
    have habs : |μ * (E (k + 1) - E k)| ≤ α k * Real.sqrt Q := by
      exact abs_le_of_sq_le_sq' hkey (mul_nonneg (hα k).le (Real.sqrt_nonneg _)) |>
        fun h => abs_le.mpr h
    rw [abs_mul, abs_of_pos hμ] at habs
    have : |E (k + 1) - E k| ≤ α k * Real.sqrt Q / μ := by
      rw [le_div_iff₀ hμ]; linarith
    have e : α k * Real.sqrt Q / μ = Real.sqrt Q / μ * α k := by ring
    rw [e] at this
    exact this.trans (mul_le_mul_of_nonneg_right (by linarith) (hα k).le)
  have hliminf : ∀ ε > 0, ∀ n₀ : ℕ, ∃ k ≥ n₀, E k < ε := by
    intro ε hε n₀
    by_contra hcon
    push Not at hcon
    apply hdiv
    refine summable_of_sum_range_le (c := ∑ k ∈ Finset.range n₀, α k +
      Dw 0 / μ / ε) (fun k => (hα k).le) fun n => ?_
    have hmono : ∑ k ∈ Finset.range n, α k ≤ ∑ k ∈ Finset.range (n₀ + n), α k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
        fun k _ _ => (hα k).le
    have hsplit := Finset.sum_range_add_sum_Ico α (show n₀ ≤ n₀ + n by omega)
    have hIco : ε * ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k ≤
        ∑ k ∈ Finset.range (n₀ + n), α k * E k := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.Ico n₀ (n₀ + n), ε * α k
          ≤ ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k * E k :=
            Finset.sum_le_sum fun k hk => by
              have := mul_le_mul_of_nonneg_left (hcon k (Finset.mem_Ico.mp hk).1) (hα k).le
              linarith
        _ ≤ ∑ k ∈ Finset.range (n₀ + n), α k * E k :=
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk => Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2)
              fun k _ _ => mul_nonneg (hα k).le (hE0 k)
    have hb := hsumb (n₀ + n)
    have hq : ∑ k ∈ Finset.Ico n₀ (n₀ + n), α k ≤ Dw 0 / μ / ε := by
      rw [le_div_iff₀ hε, le_div_iff₀ hμ]
      nlinarith
    linarith
  have hK : 0 < Real.sqrt Q / μ + 1 := by
    have := div_nonneg (Real.sqrt_nonneg Q) hμ.le
    linarith
  have hsE : ∀ n, ∑ k ∈ Finset.range n, α k * E k ≤ Dw 0 / μ := by
    intro n
    rw [le_div_iff₀ hμ]
    have := hsumb n
    linarith
  exact slowly_varying_tendsto_zero E α (Real.sqrt Q / μ + 1) (Dw 0 / μ) hE0
    (fun k => (hα k).le) hK hEstep hsE hliminf
