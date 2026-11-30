-- Prove2me | solution 1 for MarketInterference.FluidBias.Supplement.theorem_11_counterexample
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:14:18.889549+00:00
-- url     : https://prove2.me/submissions/073f3b8f-0a2c-4ac5-8750-8e810cde78ab

import Mathlib


open Filter

/-- The allowed zero treatment effect refutes the strict nonzero RCT-bias limit in (26).
The scalar LP is exactly (1) for one demand type, one supply type and value 1, with no arc cap. -/
theorem solution :
    let lam : ℕ → ℝ := fun n => (n : ℝ) + 2
    let pi : ℕ → ℝ := fun _ => 1
    let beta : ℕ → ℝ := fun _ => 0
    let value : ℝ → ℝ → ℝ := fun d s => sSup {x : ℝ | 0 ≤ x ∧ x ≤ d ∧ x ≤ s}
    let delta : ℕ → ℝ := fun n => value (lam n + beta n) (pi n) - value (lam n) (pi n)
    let rct : ℕ → ℝ := fun n => (1 / (lam n + (1/2) * beta n)) * beta n
    let sp : ℕ → ℝ := fun n => 0 * beta n
    (∀ n, 0 < lam n ∧ 0 < pi n ∧ 0 ≤ beta n ∧
      (∃! x : ℝ, (0 ≤ x ∧ x ≤ lam n ∧ x ≤ pi n) ∧
        ∀ y : ℝ, 0 ≤ y → y ≤ lam n → y ≤ pi n → y ≤ x) ∧
      (∃! ab : ℝ × ℝ, (0 ≤ ab.1 ∧ 0 ≤ ab.2 ∧ 1 ≤ ab.1 + ab.2) ∧
        ∀ cd : ℝ × ℝ, 0 ≤ cd.1 → 0 ≤ cd.2 → 1 ≤ cd.1 + cd.2 →
          ab.1 * lam n + ab.2 * pi n ≤ cd.1 * lam n + cd.2 * pi n) ∧
      value (lam n) (pi n) = 1 ∧ delta n = 0 ∧ rct n = 0 ∧ sp n = 0) ∧
    Tendsto (fun n => lam n / pi n) atTop atTop ∧
    Tendsto (fun n => |sp n - delta n|) atTop (nhds 0) ∧
    Tendsto (fun n => |rct n - delta n|) atTop (nhds 0) ∧
    ¬ ∃ b : ℝ, b ≠ 0 ∧ Tendsto (fun n => |rct n - delta n|) atTop (nhds b) := by
      intro lam pi beta value delta rct sp
      have hval : ∀ n, value (lam n) (pi n) = 1 := by
        intro n
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
        apply IsGreatest.csSup_eq
        refine ⟨⟨by norm_num, by simp only [lam]; linarith, by simp [pi]⟩, ?_⟩
        rintro x ⟨_, _, h3⟩
        simpa [pi] using h3
      have hdelta : ∀ n, delta n = 0 := by
        intro n
        simp only [delta, beta, add_zero]
        ring
      have hrct : ∀ n, rct n = 0 := by intro n; simp [rct, beta]
      have hsp : ∀ n, sp n = 0 := by intro n; simp [sp, beta]
      have hzero : (fun n => |rct n - delta n|) = fun _ => (0:ℝ) := by
        funext n; simp [hrct n, hdelta n]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro n
        have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
        refine ⟨by simp only [lam]; linarith, by simp [pi], by simp [beta], ?_, ?_,
          hval n, hdelta n, hrct n, hsp n⟩
        · refine ⟨1, ⟨⟨by norm_num, by simp only [lam]; linarith, by simp [pi]⟩, ?_⟩, ?_⟩
          · intro y _ _ h3; simpa [pi] using h3
          · rintro x ⟨⟨h1, h2, h3⟩, h4⟩
            have := h4 1 (by norm_num) (by simp only [lam]; linarith) (by simp [pi])
            simp only [pi] at h3
            linarith
        · refine ⟨(0, 1), ⟨⟨le_refl _, by norm_num, by norm_num⟩, ?_⟩, ?_⟩
          · rintro ⟨c, d⟩ hc hd hcd
            simp only [lam, pi] at *
            nlinarith
          · rintro ⟨a, b⟩ ⟨⟨ha, hb, hab⟩, h⟩
            have := h (0, 1) (le_refl _) (by norm_num) (by norm_num)
            simp only [lam, pi] at *
            have ha0 : a = 0 := by nlinarith
            subst ha0
            have : b = 1 := by linarith
            subst this
            rfl
      · simp only [lam, pi, div_one]
        exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      · have : (fun n => |sp n - delta n|) = fun _ => (0:ℝ) := by
          funext n; simp [hsp n, hdelta n]
        rw [this]; exact tendsto_const_nhds
      · rw [hzero]; exact tendsto_const_nhds
      · rintro ⟨b, hb, ht⟩
        rw [hzero] at ht
        exact hb (tendsto_nhds_unique ht tendsto_const_nhds)
