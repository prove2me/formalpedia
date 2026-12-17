-- Prove2me | solution 1 for MmsApsXos.theorem_A_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:44:44.589419+00:00
-- url     : https://prove2.me/submissions/4c239b5c-c83c-47f6-889a-3cb8aa1bc8fd

import Definitions.hex_e7.hex_83.Def_MmsApsXos_Processes
import Theorems.hex_5a.hex_5b.Thm_MmsApsXos_corollary_A_2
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


private lemma startVal {m : ℕ} {v : Finset (Fin m) → ℝ} {w : Finset (Fin m) → ℝ}
    {p : ℝ} (h : IsNormalAPSPartition Finset.univ v p w) : alg2Beta v w Finset.univ = 1 := by
  simp only [alg2Beta, Finset.inter_univ]
  rw [← h.1.1.2.2.1]
  apply Finset.sum_congr rfl
  intro S _
  rcases (h.1.1.1 S).eq_or_lt with hs|hs
  · simp [← hs]
  · simp [(h.2.2.1 S hs).1]

theorem solution (α : ℝ) (hα : 1 / 4 ≤ α) (hα' : α < 3 / 11) (n : ℕ) (hn : 11 ≤ n)
    {m : ℕ} (v : Finset (Fin m) → ℝ) (hv : DSICHardRev.IsXOS v) (lam : Finset (Fin m) → ℝ)
    (hlam : IsNormalAPSPartition Finset.univ v (1 / (n : ℝ)) lam)
    (hsmall : SmallItems Finset.univ v α) (k : ℕ) (hk : k + 1 ≤ n) (Ms : ℕ → Finset (Fin m))
    (hrun : IsAlg2Run v lam α k Ms) :
    α ≤ alg2Beta v lam (Ms k) := by
  have ha0 : 0<α := by linarith
  have hlog : -(4/3 : ℝ)<log (3/11) := by
    have h := one_sub_inv_le_log_of_pos (by norm_num : 0<(12/11:ℝ))
    norm_num at h
    rw [show (3/11:ℝ) = (12/11)/(2*2) by norm_num,log_div (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9]
  have low (j : ℕ) (hj : j≤n) : 3/11 ≤ gammaE α n 1 0 j := by
    apply barrier (by omega) (by linarith) (by linarith) (by linarith) (by norm_num) (by norm_num)
    simp only [zero_add,log_one,mul_zero,sub_zero]
    have hz : 0 ≤ (1-α)/(2*(n:ℝ)) := by positivity [show 0<1-α by linarith]
    have hle := mul_le_mul_of_nonneg_right (by exact_mod_cast hj : (j:ℝ)≤n) hz
    have hn0 : (n:ℝ) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
    rw [show (n:ℝ)*((1-α)/(2*n)) = (1-α)/2 by field_simp] at hle
    nlinarith [mul_nonneg ha0.le (sub_nonneg.mpr hlog.le)]
  have hi (j : ℕ) (hj : j≤k) : gammaE α n 1 0 (j+1) ≤ alg2Beta v lam (Ms j) := by
    induction j with
    | zero => simp [gammaE,hrun.1,startVal hlam]
    | succ j ih =>
      let x := gammaE α n 1 0 (j+1)
      have hx : α < x := hα'.trans_le (low _ (by omega))
      have hh := ih (by omega)
      have hpart : IsAlg2Run v lam α (j+1) Ms := ⟨hrun.1,fun i hi => hrun.2 i (by omega)⟩
      have hs := (corollary_A_2 (by omega : 1≤n) α ha0 (by linarith) v hv lam hlam hsmall
        (j+1) (by omega) (by omega) Ms hpart x hx (by simpa using hh)).1 hα'.le
      let f := 1-(1-α)/(2*(x-α)*n)
      have heq : gammaE α n 1 0 (j+2) = f*x := by simp [gammaE,f,x]
      have hy := low (j+2) (by omega)
      rw [heq] at hy ⊢
      have hf : 0 ≤ f := by by_contra! h; nlinarith [mul_neg_of_neg_of_pos h (ha0.trans hx)]
      exact (mul_le_mul_of_nonneg_left hh hf).trans (by simpa [f] using hs)
  exact (hα'.le.trans (low _ hk)).trans (hi k le_rfl)
