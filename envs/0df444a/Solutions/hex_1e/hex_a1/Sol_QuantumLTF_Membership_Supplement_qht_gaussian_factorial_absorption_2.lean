-- Prove2me | solution 2 for QuantumLTF.Membership.Supplement.qht_gaussian_factorial_absorption
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-07T09:21:17.847942+00:00
-- url     : https://prove2.me/submissions/5b2dbedb-9e4c-4c43-b485-8589eaaefdb1

import Mathlib
set_option autoImplicit false
set_option maxHeartbeats 850000

theorem solution (c : ℝ) (hc : 0 < c) :
    ∃ M₀ : ℝ, 1 ≤ M₀ ∧ ∀ M : ℝ, M₀ ≤ M → ∀ k : ℕ, (k:ℝ) ≤ M^(4/9:ℝ) →
      Real.sqrt (k.factorial:ℝ)*Real.exp (-c*M) ≤ Real.exp (-c*M/2) := by
  let M₀ := max 1 ((3/c)^(9/2:ℝ))
  refine ⟨M₀,le_max_left _ _,?_⟩
  intro M hM k hk
  have hM₁ : 1 ≤ M := (le_max_left _ _).trans hM
  have hMp : 0 < M := zero_lt_one.trans_le hM₁
  have hMc : 3/c ≤ M^(2/9:ℝ) := by
    have H := Real.rpow_le_rpow (by positivity : 0 ≤ (3/c)^(9/2:ℝ))
      ((le_max_right _ _).trans hM) (by norm_num : (0:ℝ) ≤ 2/9)
    rwa [← Real.rpow_mul (by positivity : 0 ≤ 3/c),show (9/2:ℝ)*(2/9)=1 by norm_num,
      Real.rpow_one] at H
  have hb : 3*M^(7/9:ℝ) ≤ c*M := by
    have H := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).1 hMc) (Real.rpow_nonneg hMp.le (7/9))
    calc
      _ ≤ M^(2/9:ℝ)*c*M^(7/9:ℝ) := by simpa [mul_assoc,mul_comm,mul_left_comm] using H
      _ = _ := by
        rw [mul_comm (M^(2/9:ℝ)) c,mul_assoc,← Real.rpow_add hMp,
          show (2/9:ℝ)+(7/9:ℝ)=1 by norm_num,Real.rpow_one]
  have hfac : (k.factorial:ℝ) ≤ Real.exp (c*M) := by
    by_cases h : k = 0
    · simp [h,Real.one_le_exp_iff,mul_nonneg hc.le hMp.le]
    · have hkp : 0 < (k:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
      have hkM' : (k:ℝ) ≤ M := hk.trans (by
        nth_rw 2 [← Real.rpow_one M]
        exact Real.rpow_le_rpow_of_exponent_le hM₁ (by norm_num))
      have hlog : Real.log (k:ℝ) ≤ 3*M^(1/3:ℝ) := by
        calc
          _ ≤ Real.log M := Real.log_le_log hkp hkM'
          _ ≤ M^(1/3:ℝ)/(1/3:ℝ) := Real.log_le_rpow_div hMp.le (by norm_num)
          _ = _ := by ring
      have hkl : (k:ℝ)*Real.log (k:ℝ) ≤ c*M := by
        calc
          _ ≤ M^(4/9:ℝ)*(3*M^(1/3:ℝ)) := by gcongr
          _ = 3*M^(7/9:ℝ) := by
            calc
              _ = 3*(M^(4/9:ℝ)*M^(1/3:ℝ)) := by ring
              _ = _ := by
                rw [← Real.rpow_add hMp,show (4/9:ℝ)+1/3=7/9 by norm_num]
          _ ≤ _ := hb
      calc
        _ ≤ (k:ℝ)^k := by exact_mod_cast Nat.factorial_le_pow k
        _ = Real.exp ((k:ℝ)*Real.log (k:ℝ)) := by rw [Real.exp_nat_mul,Real.exp_log hkp]
        _ ≤ _ := Real.exp_le_exp.mpr hkl
  have he : Real.sqrt (k.factorial:ℝ) ≤ Real.exp (c*M/2) := by
    apply (Real.sqrt_le_iff).2
    refine ⟨Real.exp_nonneg _,?_⟩
    rw [pow_two,← Real.exp_add,show c*M/2+c*M/2 = c*M by ring]
    exact hfac
  calc
    _ ≤ Real.exp (c*M/2)*Real.exp (-c*M) := mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
    _ = _ := by rw [← Real.exp_add]; congr 1; ring
