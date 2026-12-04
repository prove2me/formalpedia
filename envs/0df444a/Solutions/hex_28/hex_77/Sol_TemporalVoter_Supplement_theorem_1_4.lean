-- Prove2me | solution 1 for TemporalVoter.Supplement.theorem_1_4
-- status  : ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T10:30:45.300056+00:00
-- url     : https://prove2.me/submissions/35622ad1-07e4-4fb2-95d8-a51b0628d35a

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Theorems.hex_52.hex_13.Thm_TemporalVoter_Supplement_theorem_4_7

open scoped Classical ENNReal
open TemporalVoter TemporalVoter.Supplement

private theorem log_le_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ Real.sqrt x := by
  have hy : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hy (by norm_num : (0 : ℝ) < 2))
  rw [Real.log_div hy.ne' (by norm_num : (2 : ℝ) ≠ 0), Real.log_sqrt hx.le] at h₁
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  linarith

private theorem eventual_degree_bound (d : ℕ) (hd : 0 < d) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ x : ℕ, a ≤ x → (d : ℝ) ≤ Real.sqrt x / Real.log x := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  refine ⟨max 2 ((4 * d) ^ 4), le_max_left .., ?_⟩
  intro x hx
  have hx₂ : (2 : ℝ) ≤ x := by exact_mod_cast (show 2 ≤ x by omega)
  have hxR : 0 < (x : ℝ) := by linarith
  have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  let r := Real.sqrt (Real.sqrt (x : ℝ))
  have hr : 0 < r := Real.sqrt_pos.2 (Real.sqrt_pos.2 hxR)
  have hr_sq : r ^ 2 = Real.sqrt (x : ℝ) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hlog_r : Real.log r = Real.log (x : ℝ) / 4 := by
    rw [show r = Real.sqrt (Real.sqrt (x : ℝ)) from rfl, Real.log_sqrt (Real.sqrt_nonneg _),
      Real.log_sqrt hxR.le]
    ring
  have hlog_le : Real.log (x : ℝ) ≤ 4 * r := by
    linarith [Real.log_le_sub_one_of_pos hr]
  have hpow : ((4 * (d : ℝ)) ^ 2) ^ 2 ≤ x := by
    rw [← pow_mul]
    exact_mod_cast (le_max_right 2 ((4 * d) ^ 4)).trans hx
  have hs : (4 * (d : ℝ)) ^ 2 ≤ Real.sqrt (x : ℝ) := by
    simpa only [Real.sqrt_sq (show 0 ≤ (4 * (d : ℝ)) ^ 2 by positivity)] using Real.sqrt_le_sqrt hpow
  have hds : 4 * (d : ℝ) ≤ r := by
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 4 * (d : ℝ))] using Real.sqrt_le_sqrt hs
  apply (le_div_iff₀ hlog).2
  calc
    (d : ℝ) * Real.log (x : ℝ) ≤ d * (4 * r) := mul_le_mul_of_nonneg_left hlog_le hdR.le
    _ = (4 * (d : ℝ)) * r := by ring
    _ ≤ r * r := mul_le_mul_of_nonneg_right hds hr.le
    _ = Real.sqrt (x : ℝ) := by rw [← pow_two, hr_sq]

theorem solution : ∃ c : ℝ, 0 < c ∧
    ∀ d : ℕ, Odd d →
      ∃ (φ : ℕ → ℝ) (Δ : ℕ → ℕ),
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
          C₁ / n ≤ φ n ∧ φ n ≤ C₂ / n) ∧
        (∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
          C₁ * n ≤ (Δ n : ℝ) ∧ (Δ n : ℝ) ≤ C₂ * n) ∧
        ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ T : TemporalGraph (Fin n),
          (∀ v, T.d v = d) ∧
          windowAvgCond T (Δ n) (φ n) ∧
          ∃ σ₀ : Fin n → Fin 2, (1 / 2 : ℝ≥0∞) ≤ voterLaw T 2 σ₀
            {ω | ∀ t : ℕ, (t : ℝ) ≤ c * n * Δ n / (d * φ n) → ¬ IsConsensus (ω t)} := by
  obtain ⟨c, hc, h⟩ := theorem_4_7
  refine ⟨c / 2, by positivity, ?_⟩
  intro d hd
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd.pos
  obtain ⟨a, ha, hlarge⟩ := eventual_degree_bound d hd.pos
  let degree (x : ℕ) := if a ≤ x then d else 1
  have hdegree (x : ℕ) (hx : a ≤ x) : degree x = d := if_pos hx
  have hodd (x : ℕ) : Odd (degree x) := by
    by_cases hx : a ≤ x <;> simp [degree, hx, hd]
  have hbound (x : ℕ) (hx : 2 ≤ x) : (degree x : ℝ) ≤ Real.sqrt x / Real.log x := by
    by_cases hax : a ≤ x
    · rw [hdegree x hax]
      exact hlarge x hax
    · have hx₂ : (2 : ℝ) ≤ x := by exact_mod_cast hx
      have hxR : 0 < (x : ℝ) := by linarith
      have hlog : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
      simp only [degree, if_neg hax, Nat.cast_one]
      exact (le_div_iff₀ hlog).2 (by simpa using log_le_sqrt hxR)
  obtain ⟨p, L, ⟨C₁, C₂, hC₁, hC₂, Np, hp⟩,
    ⟨D₁, D₂, hD₁, hD₂, NL, hL⟩, hgraphs⟩ := h degree hodd hbound
  let Good (x n : ℕ) := ∃ T : TemporalGraph (Fin n),
    (∀ v, T.d v = degree x) ∧ windowAvgCond T (L x) (p x) ∧
    ∃ σ₀ : Fin n → Fin 2, (1 / 2 : ℝ≥0∞) ≤ voterLaw T 2 σ₀
      {ω | ∀ t : ℕ, (t : ℝ) ≤ c * x * L x / (degree x * p x) → ¬ IsConsensus (ω t)}
  let Witness (n : ℕ) := ∃ x, x ≤ n ∧ n ≤ 2 * x ∧ Good x n
  let pick (n : ℕ) := if hn : Witness n then Nat.find hn else n
  have hchosen (n : ℕ) (hn : Witness n) :
      pick n ≤ n ∧ n ≤ 2 * pick n ∧ Good (pick n) n := by
    simpa only [pick, dif_pos hn] using Nat.find_spec hn
  have hsize (n : ℕ) : pick n ≤ n ∧ n ≤ 2 * pick n := by
    by_cases hn : Witness n
    · obtain ⟨h₁, h₂, _⟩ := hchosen n hn
      exact ⟨h₁, h₂⟩
    · simp only [pick, dif_neg hn]
      omega
  have hsizeR (n : ℕ) : (n : ℝ) / 2 ≤ pick n ∧ (pick n : ℝ) ≤ n := by
    obtain ⟨h₁, h₂⟩ := hsize n
    have h₁R : (pick n : ℝ) ≤ n := by exact_mod_cast h₁
    have h₂R : (n : ℝ) ≤ 2 * pick n := by exact_mod_cast h₂
    exact ⟨by linarith, h₁R⟩
  let cutoff := max a (max Np NL)
  have hcut (n : ℕ) (hn : 2 * cutoff ≤ n) :
      a ≤ pick n ∧ Np ≤ pick n ∧ NL ≤ pick n := by
    have := (hsize n).2
    have ha' : a ≤ cutoff := le_max_left ..
    have hp' : Np ≤ cutoff := le_trans (le_max_left Np NL) (le_max_right ..)
    have hL' : NL ≤ cutoff := le_trans (le_max_right Np NL) (le_max_right ..)
    omega
  have hpos (n : ℕ) (hn : 2 * cutoff ≤ n) : 0 < (pick n : ℝ) ∧ 0 < (n : ℝ) := by
    have hp' : 0 < pick n := by have := (hcut n hn).1; omega
    have hn' := hp'.trans_le (hsize n).1
    exact ⟨by exact_mod_cast hp', by exact_mod_cast hn'⟩
  have hplimits (n : ℕ) (hn : 2 * cutoff ≤ n) :
      C₁ * d / (pick n : ℝ) ≤ p (pick n) ∧ p (pick n) ≤ C₂ * d / (pick n : ℝ) := by
    obtain ⟨h₁, h₂, _⟩ := hcut n hn
    simpa only [hdegree _ h₁] using hp (pick n) h₂
  have hLlimits (n : ℕ) (hn : 2 * cutoff ≤ n) :
      D₁ * pick n / (d : ℝ) ≤ (L (pick n) : ℝ) ∧ (L (pick n) : ℝ) ≤ D₂ * pick n / (d : ℝ) := by
    obtain ⟨h₁, _, h₃⟩ := hcut n hn
    simpa only [hdegree _ h₁] using hL (pick n) h₃
  refine ⟨p ∘ pick, L ∘ pick, ?_, ?_, ?_⟩
  · refine ⟨C₁ * d, 2 * C₂ * d, by positivity, by positivity, 2 * cutoff, ?_⟩
    intro n hn
    obtain ⟨h₁, h₂⟩ := hsizeR n
    obtain ⟨h₁pos, h₂pos⟩ := hpos n hn
    obtain ⟨hl, hu⟩ := hplimits n hn
    constructor
    · exact (div_le_div_of_nonneg_left (by positivity) h₁pos h₂).trans hl
    · calc
        p (pick n) ≤ C₂ * d / (pick n : ℝ) := hu
        _ ≤ C₂ * d / ((n : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) h₁
        _ = 2 * C₂ * d / n := by field_simp
  · refine ⟨D₁ / (2 * d), D₂ / d, by positivity, by positivity, 2 * cutoff, ?_⟩
    intro n hn
    obtain ⟨h₁, h₂⟩ := hsizeR n
    obtain ⟨hl, hu⟩ := hLlimits n hn
    constructor
    · calc
        D₁ / (2 * d) * n = D₁ * ((n : ℝ) / 2) / d := by field_simp
        _ ≤ D₁ * pick n / (d : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hD₁.le) hdR.le
        _ ≤ (L (pick n) : ℝ) := hl
    · calc
        (L (pick n) : ℝ) ≤ D₂ * pick n / (d : ℝ) := hu
        _ ≤ D₂ * n / (d : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₂ hD₂.le) hdR.le
        _ = D₂ / d * n := by ring
  · intro N
    obtain ⟨x, hx, n, T, ⟨hreg, hxn, hnx⟩, havg, σ, hsurvive⟩ :=
      hgraphs (max N (2 * cutoff))
    have hw : Witness n := ⟨x, hxn, hnx, T, hreg, havg, σ, hsurvive⟩
    have hn : 2 * cutoff ≤ n := by omega
    obtain ⟨_, _, T', hreg', havg', σ', hsurvive'⟩ := hchosen n hw
    have hd' := hdegree (pick n) (hcut n hn).1
    rw [hd'] at hreg' hsurvive'
    have hp' : 0 < p (pick n) := (div_pos (mul_pos hC₁ hdR) (hpos n hn).1).trans_le
      (hplimits n hn).1
    refine ⟨n, by omega, T', hreg', havg', σ', hsurvive'.trans (MeasureTheory.measure_mono ?_)⟩
    intro ω hω t ht
    apply hω t
    refine ht.trans ?_
    change (c / 2) * n * L (pick n) / (d * p (pick n)) ≤
      c * pick n * L (pick n) / (d * p (pick n))
    apply div_le_div_of_nonneg_right _ (mul_pos hdR hp').le
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      (c / 2) * n = c * ((n : ℝ) / 2) := by ring
      _ ≤ c * pick n := mul_le_mul_of_nonneg_left (hsizeR n).1 hc.le
