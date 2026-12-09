-- Prove2me | solution 1 for HKOT23.FiniteDecoder.word_program_parameter_envelopes
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-09T10:41:58.760809+00:00
-- url     : https://prove2.me/submissions/9c2d935a-c87e-4386-8dde-20dfdc28c385

import Mathlib

set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 1000000

theorem solution (C D : ℝ) (hC : 0 < C) (hD : 0 ≤ D) (k : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ C ≤ A ∧
      ∀ (b h L f v g : ℕ) (τ : ℝ) (hτ : 0 < τ) (hτ' : τ ≤ 1),
        let d := (2:ℝ)^b
        let m := (2:ℝ)^h
        let x := d/τ
        let t := 1+Real.log x
        m ≤ C*x → (L:ℝ) ≤ C*((b:ℝ)+1)^k*(1+Real.log (1/τ)) →
        (g:ℝ) ≤ C*((b:ℝ)+1)^k → (f:ℝ)+(v:ℝ) ≤ D*t →
        let Z := A*t^(k+1)
        let X := A*x^(k+1)
        1 ≤ Z ∧ Z ≤ X ∧ (b:ℝ) ≤ Z ∧ (h:ℝ) ≤ Z ∧ (L:ℝ) ≤ Z ∧ (f:ℝ) ≤ Z ∧
          (v:ℝ) ≤ Z ∧ d ≤ X ∧ m ≤ X ∧ (g:ℝ) ≤ X := by
  let C₀ := max C 1
  let B := 2+1/Real.log 2
  let H := 1+(Real.log C₀+1)/Real.log 2
  let L₀ := C₀*B^k
  let A := 1+C₀+B+H+L₀+D
  have HC₀ : 1 ≤ C₀ := le_max_right _ _
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have C₀pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one HC₀
  have Bpos : 0 < B := by dsimp [B]; positivity
  have Hpos : 0 < H := by
    have := Real.log_nonneg HC₀
    dsimp [H]
    positivity
  have Lpos : 0 < L₀ := by dsimp [L₀]; positivity
  have HCA : C₀ ≤ A := by dsimp [A]; linarith
  have HBA : B ≤ A := by dsimp [A]; linarith
  have HHA : H ≤ A := by dsimp [A]; linarith
  have HLA : L₀ ≤ A := by dsimp [A]; linarith
  have HDA : D ≤ A := by dsimp [A]; linarith
  have Aone : 1 ≤ A := HC₀.trans HCA
  refine ⟨A,Aone,(le_max_left _ _).trans HCA,?_⟩
  intro b h L f v g τ hτ hτ' d m x t hm hL hg hfv Z X
  have hd : 1 ≤ d := by dsimp [d]; exact one_le_pow₀ (by norm_num)
  have hdx : d ≤ x := by
    exact (le_div_iff₀ hτ).mpr (mul_le_of_le_one_right (by positivity) hτ')
  have hx : 1 ≤ x := hd.trans hdx
  have ht1 : 1 ≤ t := by dsimp [t]; linarith [Real.log_nonneg hx]
  have htx : t ≤ x := by dsimp [t]; linarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]
  have hstep : ∀ a : ℝ, 1 ≤ a → a ≤ a^(k+1) := by
    intro a ha
    simpa only [pow_one] using (pow_le_pow_right₀ ha (show 1 ≤ k+1 by omega))
  have enlarges (z : ℝ) (ha : z ≤ A) : z*t ≤ Z :=
    (mul_le_mul_of_nonneg_right ha (by linarith : 0 ≤ t)).trans
      (mul_le_mul_of_nonneg_left (hstep t ht1) (by linarith))
  have zUpper : Z ≤ X := by dsimp [Z,X]; gcongr
  have bLog : (b:ℝ) ≤ Real.log x / Real.log 2 := by
    apply (le_div_iff₀ (Real.log_pos (by norm_num))).mpr
    have H := Real.log_le_log (show 0 < d by linarith) hdx
    rw [show Real.log d = b*Real.log 2 by simp [d,Real.log_pow]] at H
    exact H
  have hb : (b:ℝ)+1 ≤ B*t := by
    have hn : 0 ≤ Real.log x := Real.log_nonneg hx
    dsimp [B,t]
    have H := mul_nonneg hn (show 0 ≤ (2:ℝ) by norm_num)
    rw [add_mul,one_div,mul_add,mul_add]
    rw [div_eq_mul_inv] at bLog
    linarith [inv_nonneg.mpr hlog2.le]
  have mLog : (h:ℝ)*Real.log 2 ≤ Real.log C₀ + Real.log x := by
    have Hm : m ≤ C₀*x := hm.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith))
    have Hlog := Real.log_le_log (show 0 < m by dsimp [m]; positivity) Hm
    rw [show Real.log m = h*Real.log 2 by simp [m,Real.log_pow],
      Real.log_mul (by positivity) (by linarith : x ≠ 0)] at Hlog
    exact Hlog
  have hh : (h:ℝ) ≤ H*t := by
    have Hc : 0 ≤ Real.log C₀ := Real.log_nonneg HC₀
    have Hl : 0 ≤ Real.log x := Real.log_nonneg hx
    have Hbase : Real.log C₀+Real.log x ≤ (Real.log C₀+1)*t := by
      dsimp [t]; nlinarith [mul_nonneg Hc Hl]
    have HH := (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num : (1:ℝ)<2))).mpr
      (mLog.trans Hbase)
    rw [mul_div_cancel_right₀ _ hlog2.ne'] at HH
    change (h:ℝ) ≤ (1+(Real.log C₀+1)/Real.log 2)*t
    rw [add_mul,one_mul]
    have E : (Real.log C₀+1)*t/Real.log 2 = ((Real.log C₀+1)/Real.log 2)*t := by ring
    rw [E] at HH
    linarith
  have hT : 1+Real.log (1/τ) ≤ t := by
    have H : 1/τ ≤ x := by dsimp [x]; exact div_le_div_of_nonneg_right hd hτ.le
    have Hl := Real.log_le_log (by positivity : 0 < 1/τ) H
    dsimp [t]; linarith
  have hL₁ : (L:ℝ) ≤ Z := by
    calc
      _ ≤ C₀*(B*t)^k*t := by
        apply hL.trans
        gcongr
        · exact add_nonneg zero_le_one (Real.log_nonneg ((one_le_div hτ).mpr hτ'))
        · exact le_max_left _ _
      _ = L₀*t^(k+1) := by rw [mul_pow,pow_succ]; dsimp [L₀]; ring
      _ ≤ Z := by dsimp [Z]; gcongr
  have hg₁ : (g:ℝ) ≤ Z := by
    calc
      _ ≤ C₀*(B*t)^k*t := by
        refine hg.trans ?_
        calc
          _ ≤ C₀*(B*t)^k := by gcongr; exact le_max_left _ _
          _ ≤ _ := le_mul_of_one_le_right (by positivity) ht1
      _ = L₀*t^(k+1) := by rw [mul_pow,pow_succ]; dsimp [L₀]; ring
      _ ≤ Z := by dsimp [Z]; gcongr
  have hxUpper : x ≤ X :=
    (hstep x hx).trans (le_mul_of_one_le_left (by positivity) Aone)
  have hxC : C*x ≤ X := by
    calc
      _ ≤ A*x := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans HCA) (by linarith)
      _ ≤ X := mul_le_mul_of_nonneg_left (hstep x hx) (by linarith)
  refine ⟨?_,zUpper,?_,hh.trans (enlarges H HHA),hL₁,?_,?_,hdx.trans hxUpper,hm.trans hxC,hg₁.trans zUpper⟩
  · exact ht1.trans ((hstep t ht1).trans (le_mul_of_one_le_left (by positivity) Aone))
  · exact (show (b:ℝ) ≤ (b:ℝ)+1 by linarith).trans (hb.trans (enlarges B HBA))
  · exact (show (f:ℝ) ≤ (f:ℝ)+(v:ℝ) from le_add_of_nonneg_right (Nat.cast_nonneg _)).trans (hfv.trans (enlarges D HDA))
  · exact (show (v:ℝ) ≤ (f:ℝ)+(v:ℝ) from le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (hfv.trans (enlarges D HDA))
