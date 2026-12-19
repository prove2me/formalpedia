-- Prove2me | solution 1 for AutobidInapprox.seq_opt_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:00:47.224371+00:00
-- url     : https://prove2.me/submissions/88003447-ad3b-41ad-81b5-f3e2104bd95b

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained
import Theorems.hex_5b.hex_ac.Thm_AutobidInapprox_seq_concat
import Theorems.hex_5b.hex_3f.Thm_AutobidInapprox_seq_revenue_le_M_welfare
import Theorems.hex_69.hex_91.Thm_AutobidInapprox_seq_welfare_le_opt

noncomputable section
open Classical Filter Topology
open AutobidInapprox

namespace SOL

/-- Fekete's lemma in the superadditive, weighted form. -/
theorem fekete (f : ℕ → ℝ) (B : ℝ) (hB : ∀ n, 1 ≤ n → f n ≤ B)
    (hsup : ∀ m n : ℕ, 1 ≤ m → 1 ≤ n → (m : ℝ) * f m + n * f n ≤ ((m + n : ℕ) : ℝ) * f (m + n)) :
    ∃ L, (∀ n, 1 ≤ n → f n ≤ L) ∧ Tendsto f atTop (𝓝 L) := by
  set u : ℕ → ℝ := fun n => -((n : ℝ) * f n) with hu
  have hsub : Subadditive u := by
    intro m n
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp [hu]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [hu]
    have := hsup m n hm hn
    simp only [hu]
    linarith
  have hdiv : ∀ n, 1 ≤ n → u n / n = -f n := by
    intro n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    simp only [hu]; field_simp
  have hbdd : BddBelow (Set.range fun n => u n / n) := by
    refine ⟨-|B|, ?_⟩
    rintro _ ⟨n, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · show -|B| ≤ u n / n
      rw [hdiv n hn]
      have := hB n hn
      have := le_abs_self B
      linarith
  refine ⟨-hsub.lim, fun n hn => ?_, ?_⟩
  · have := hsub.lim_le_div hbdd (show n ≠ 0 by omega)
    rw [hdiv n hn] at this
    linarith
  · have ht := (hsub.tendsto_lim hbdd).neg
    refine ht.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hdiv n hn, neg_neg]

end SOL

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (β : ℝ) (hβ : 0 ≤ β) :
    (∃ L : ℝ, (∀ T : ℕ, 1 ≤ T → ∀ m x, I.IsSecondPriceSeq T β m x → I.seqRevenue T m x ≤ L) ∧
      Tendsto (fun T : ℕ => sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x})
        atTop (𝓝 L)) ∧
    (∃ L : ℝ, (∀ T : ℕ, 1 ≤ T → ∀ m x, I.IsSecondPriceSeq T β m x → I.seqWelfare T x ≤ L) ∧
      Tendsto (fun T : ℕ => sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        atTop (𝓝 L)) := by
  have hM0 : 0 ≤ I.M := by linarith [hV.2.1]
  have hwel : ∀ T, 1 ≤ T → ∀ m x, I.IsSecondPriceSeq T β m x → I.seqWelfare T x ≤ I.optAllocWelfare :=
    fun T hT m x h => seq_welfare_le_opt I T hT m x h.2.1
  have hrev : ∀ T, 1 ≤ T → ∀ m x, I.IsSecondPriceSeq T β m x →
      I.seqRevenue T m x ≤ I.M * I.optAllocWelfare := fun T hT m x h =>
    (seq_revenue_le_M_welfare I T m x hV.1 h.2.1).trans
      (mul_le_mul_of_nonneg_left (hwel T hT m x h) hM0)
  constructor
  · set f : ℕ → ℝ := fun T => sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x}
      with hf
    have hopt : ∀ T, 1 ≤ T → ∃ m x, I.IsSecondPriceSeq T β m x ∧ f T = I.seqRevenue T m x ∧
        ∀ m' x', I.IsSecondPriceSeq T β m' x' → I.seqRevenue T m' x' ≤ f T := by
      intro T hT
      obtain ⟨m, x, h, hmax⟩ := (seq_optima_attained I hV hNR T hT β hβ).1
      have hG : IsGreatest {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x}
          (I.seqRevenue T m x) :=
        ⟨⟨m, x, h, rfl⟩, by rintro _ ⟨m', x', h', rfl⟩; exact hmax m' x' h'⟩
      have hfe : f T = I.seqRevenue T m x := hG.csSup_eq
      exact ⟨m, x, h, hfe, fun m' x' h' => hfe ▸ hmax m' x' h'⟩
    obtain ⟨L, hL, hlim⟩ := SOL.fekete f (I.M * I.optAllocWelfare)
      (fun T hT => by
        obtain ⟨m, x, h, hfe, _⟩ := hopt T hT
        rw [hfe]; exact hrev T hT m x h)
      (fun a b ha hb => by
        obtain ⟨m₁, x₁, h₁, hf₁, _⟩ := hopt a ha
        obtain ⟨m₂, x₂, h₂, hf₂, _⟩ := hopt b hb
        obtain ⟨hc, hcr, _⟩ := seq_concat I a b β m₁ m₂ x₁ x₂ h₁ h₂
        obtain ⟨_, _, _, _, hmax⟩ := hopt (a + b) (by omega)
        have hle := hmax _ _ hc
        rw [hcr] at hle
        have hpos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + b by omega)
        rw [hf₁, hf₂]
        have := mul_le_mul_of_nonneg_left hle hpos.le
        rw [mul_div_cancel₀ _ hpos.ne'] at this
        exact this)
    refine ⟨L, fun T hT m x h => ?_, hlim⟩
    obtain ⟨_, _, _, _, hmax⟩ := hopt T hT
    exact (hmax m x h).trans (hL T hT)
  · set f : ℕ → ℝ := fun T => sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x}
      with hf
    have hopt : ∀ T, 1 ≤ T → ∃ m x, I.IsSecondPriceSeq T β m x ∧ f T = I.seqWelfare T x ∧
        ∀ m' x', I.IsSecondPriceSeq T β m' x' → I.seqWelfare T x' ≤ f T := by
      intro T hT
      obtain ⟨m, x, h, hmax⟩ := (seq_optima_attained I hV hNR T hT β hβ).2.2.1
      have hG : IsGreatest {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x}
          (I.seqWelfare T x) :=
        ⟨⟨m, x, h, rfl⟩, by rintro _ ⟨m', x', h', rfl⟩; exact hmax m' x' h'⟩
      have hfe : f T = I.seqWelfare T x := hG.csSup_eq
      exact ⟨m, x, h, hfe, fun m' x' h' => hfe ▸ hmax m' x' h'⟩
    obtain ⟨L, hL, hlim⟩ := SOL.fekete f I.optAllocWelfare
      (fun T hT => by
        obtain ⟨m, x, h, hfe, _⟩ := hopt T hT
        rw [hfe]; exact hwel T hT m x h)
      (fun a b ha hb => by
        obtain ⟨m₁, x₁, h₁, hf₁, _⟩ := hopt a ha
        obtain ⟨m₂, x₂, h₂, hf₂, _⟩ := hopt b hb
        obtain ⟨hc, _, hcw⟩ := seq_concat I a b β m₁ m₂ x₁ x₂ h₁ h₂
        obtain ⟨_, _, _, _, hmax⟩ := hopt (a + b) (by omega)
        have hle := hmax _ _ hc
        rw [hcw] at hle
        have hpos : (0 : ℝ) < ((a + b : ℕ) : ℝ) := by exact_mod_cast (show 0 < a + b by omega)
        rw [hf₁, hf₂]
        have := mul_le_mul_of_nonneg_left hle hpos.le
        rw [mul_div_cancel₀ _ hpos.ne'] at this
        exact this)
    refine ⟨L, fun T hT m x h => ?_, hlim⟩
    obtain ⟨_, _, _, _, hmax⟩ := hopt T hT
    exact (hmax m x h).trans (hL T hT)
