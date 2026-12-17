-- Prove2me | solution 1 for MmsApsXos.theorem_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:30:43.997882+00:00
-- url     : https://prove2.me/submissions/8624fc5b-4d64-4819-a306-174a04042456

import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
open MmsApsXos Real
private lemma tangent {a x y : ℝ} (ha : 0 ≤ a) (hx : 0 < x) (hy : 0 < y) :
    (x - a * log x) - (y - a * log y) ≤ (1 - a / x) * (x - y) := by
  have h := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at h
  have := mul_le_mul_of_nonneg_left h ha
  field_simp at this ⊢
  nlinarith

private lemma barrier {α ε r b : ℝ} {n k : ℕ} (hn : 0 < n) (ha : α < 1)
    (hs : 0 ≤ ε + α) (hr : ε + α ≤ r) (hr0 : 0 < r) (hb : r ≤ b)
    (ht : (k:ℝ) * ((1-α)/(2*n)) ≤ (b-(ε+α)*log b) - (r-(ε+α)*log r)) :
    r ≤ gammaE α n b ε k := by
  let L := fun x => x - (ε+α)*log x
  let c := (1-α)/(2*n)
  have hc : 0 < c := by positivity [c,sub_pos.mpr ha]
  have hi (j : ℕ) (hj : j+1 ≤ k) :
      r ≤ gammaE α n b ε (j+1) ∧
      L b - L (gammaE α n b ε (j+1)) ≤ (j:ℝ)*c := by
    induction j with
    | zero => simpa [gammaE] using hb
    | succ j ih =>
      obtain ⟨hx,hL⟩ := ih (by omega)
      let x := gammaE α n b ε (j+1)
      have hx0 : 0 < x := hr0.trans_le hx
      have ht' : ((j:ℝ)+2)*c ≤ L b-L r := by
        have hj' : (j:ℝ)+1+1 ≤ (k:ℝ) := by exact_mod_cast hj
        have hxk : (j:ℝ)+2 ≤ (k:ℝ) := by linarith
        exact (mul_le_mul_of_nonneg_right hxk hc.le).trans ht
      have hxgt : ε+α < x := by
        by_contra! h
        have he : x = r := le_antisymm (h.trans hr) hx
        change L b - L x ≤ _ at hL
        rw [he] at hL
        linarith
      let y := (1 - (1-α)/(2*(x-ε-α)*n))*x
      have hstep : (1-(ε+α)/x)*(x-y) = c := by
        dsimp [y,c]
        have hne : x-ε-α ≠ 0 := by linarith
        field_simp
        ring
      have hfac : 0 < 1-(ε+α)/x := sub_pos.mpr ((div_lt_one hx0).mpr hxgt)
      have hyr : r ≤ y := by
        by_contra! hy
        have htan := tangent hs hx0 hr0
        have hlt := mul_lt_mul_of_pos_left (show x-r < x-y by linarith) hfac
        change L b - L x ≤ _ at hL
        change L x - L r ≤ _ at htan
        linarith
      have htan := tangent hs hx0 (hr0.trans_le hyr)
      change L x - L y ≤ _ at htan
      change L b - L x ≤ _ at hL
      change r ≤ y ∧ L b - L y ≤ ((j+1:ℕ):ℝ)*c
      refine ⟨hyr,?_⟩
      push_cast
      linarith
  cases k with
  | zero => exact hb
  | succ k => exact (hi k le_rfl).1

private lemma gap {α ρ t : ℝ} (ha : 0 ≤ α) (ha1 : α < 1)
    (ht : α < t) (htr : t < ρ)
    (heq : 2*(1-ρ+α*log ρ) = 1-α) :
    t < 1 ∧ (1-α)/2 < 1 - (t-α*log t) := by
  have ht0 : 0 < t := ha.trans_lt ht
  have hr0 := ht0.trans htr
  have hρ1 : ρ ≤ 1 := by
    by_contra! h
    have htan := tangent ha (by norm_num : (0:ℝ)<1) hr0
    simp at htan
    nlinarith [mul_neg_of_pos_of_neg (sub_pos.mpr ha1) (sub_neg.mpr h)]
  refine ⟨htr.trans_le hρ1,?_⟩
  have ht' := sub_pos.mpr ((div_lt_one ht0).mpr ht)
  have htan := tangent ha ht0 hr0
  nlinarith [mul_neg_of_pos_of_neg ht' (sub_neg.mpr htr)]


theorem solution :
    (∀ (α ρ : ℝ), 0 < α → α ≤ 3 / 11 → α ≤ ρ → ρ < 1 → ∀ n k : ℕ, 1 ≤ k → k ≤ n →
      1 + ((k : ℝ) - ρ * k) / n + 2 * ((k : ℝ) - ρ * k) / (ρ * k * (ρ * k + 1)) + 2 / (k : ℝ) ≤
        2 * (1 - ρ + α * Real.log ρ) / (1 - α) →
      ρ ≤ gammaA1 α n n) ∧
    (∀ (α ρ : ℝ), 1 / 4 ≤ α → α < 3 / 11 → 2 * (1 - ρ + α * Real.log ρ) = 1 - α →
      ∀ δ : ℝ, 0 < δ → δ < ρ - α → ∃ nδ : ℕ, ∀ n : ℕ, nδ ≤ n → α + δ ≤ gammaA1 α n n) := by
  constructor
  · intro α ρ ha ha' har hr n k hk hkn h
    have hn : 0 < n := by omega
    have hr' : 0 < ρ := ha.trans_le har
    have hd : 0 ≤ (k:ℝ) - ρ*k := by nlinarith [mul_nonneg (sub_nonneg.mpr hr.le) (Nat.cast_nonneg (α := ℝ) k)]
    have h1 : 0 ≤ ((k:ℝ)-ρ*k)/n := by positivity
    have h2 : 0 ≤ 2*((k:ℝ)-ρ*k)/(ρ*k*(ρ*k+1)) := by positivity
    have h3 : 0 ≤ 2/(k:ℝ) := by positivity
    have h4 : 1 ≤ 2*(1-ρ+α*log ρ)/(1-α) := by linarith
    have h5 := (le_div_iff₀ (show 0<1-α by linarith)).mp h4
    apply barrier hn (by linarith) (by linarith) (by linarith) hr' hr.le
    simp only [zero_add, log_one, mul_zero, sub_zero]
    rw [show (n:ℝ)*((1-α)/(2*n)) = (1-α)/2 by field_simp]
    linarith
  · intro α ρ ha ha' heq δ hδ hδρ
    have hα : 0 ≤ α := by linarith
    obtain ⟨ht,hb⟩ := gap hα (by linarith) (by linarith : α<α+δ) (by linarith : α+δ<ρ) heq
    refine ⟨1,fun n hn => ?_⟩
    apply barrier hn (by linarith) (by linarith) (by linarith) (by linarith) ht.le
    simp only [zero_add, log_one, mul_zero, sub_zero]
    rw [show (n:ℝ)*((1-α)/(2*n)) = (1-α)/2 by field_simp]
    exact hb.le
