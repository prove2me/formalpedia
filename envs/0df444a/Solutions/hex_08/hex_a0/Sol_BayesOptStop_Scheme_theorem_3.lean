-- Prove2me | solution 1 for BayesOptStop.Scheme.theorem_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-03T10:33:44.835815+00:00
-- url     : https://prove2.me/submissions/ac2991c6-28a5-4254-ba2d-506f5cee0883
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_c7.hex_a9.Def_PredAdvice_logStar
import Definitions.hex_c8.hex_16.Def_BayesOptStop_Scheme_Machine
import Definitions.hex_62.hex_08.Def_BayesOptStop_Scheme_Algorithms
import Theorems.hex_42.hex_72.Thm_BayesOptStop_Scheme_lemma_5
import Theorems.hex_51.hex_ef.Thm_BayesOptStop_Scheme_lemma_6
import Theorems.hex_c1.hex_4e.Thm_BayesOptStop_Scheme_alg2_implementation_correl
import Theorems.hex_48.hex_6d.Thm_BayesOptStop_Scheme_alg2_implementation_noniid
import Theorems.hex_f5.hex_91.Thm_BayesOptStop_Scheme_alg2_implementation_iid

open MeasureTheory

namespace BayesOptStop.Scheme.Dev.T3

/-- Some iterate of `log₂` among the first `k + 1` brings any `x ≤ k + 1` down to `≤ 1`. -/
lemma iter_le (k : ℕ) : ∀ x : ℝ, x ≤ k + 1 → ∃ j ≤ k, (Real.logb 2)^[j] x ≤ 1 := by
  induction k with
  | zero => intro x hx; exact ⟨0, le_rfl, by simpa using hx⟩
  | succ k ih =>
    intro x hx
    by_cases h1 : x ≤ 1
    · exact ⟨0, Nat.zero_le _, by simpa using h1⟩
    push Not at h1
    have hk : Real.logb 2 x ≤ k + 1 := by
      have h2 : Real.logb 2 x ≤ k + 1 ↔ x ≤ (2:ℝ) ^ (((k:ℝ)) + 1) :=
        Real.logb_le_iff_le_rpow one_lt_two (by linarith)
      rw [h2]
      have h3 : ((k:ℝ) + 1) = ((k+1 : ℕ) : ℝ) := by push_cast; ring
      rw [h3, Real.rpow_natCast]
      have h4 : ((k + 2 : ℕ) : ℝ) ≤ (2:ℝ) ^ (k+1) := by
        have : k + 2 ≤ 2 ^ (k+1) := Nat.lt_two_pow_self
        exact_mod_cast this
      refine le_trans ?_ h4
      push_cast at hx ⊢; linarith
    obtain ⟨j, hj, h⟩ := ih _ hk
    exact ⟨j + 1, by omega, by rwa [Function.iterate_succ_apply]⟩

lemma logStarReal_le (x : ℝ) (k : ℕ) (hx : x ≤ k + 1) : logStarReal x ≤ k := by
  obtain ⟨j, hj, h⟩ := iter_le k x hx
  exact le_trans (Nat.sInf_le h) hj

lemma logStarReal_le_self (n : ℕ) (hn : 1 ≤ n) : (logStarReal n : ℝ) ≤ n := by
  have := logStarReal_le (n : ℝ) (n - 1) (by rw [Nat.cast_sub hn]; push_cast; linarith)
  exact_mod_cast le_trans this (Nat.sub_le _ _)

lemma logStarReal_le_log (n : ℕ) (hn : 1 ≤ n) : (logStarReal n : ℝ) ≤ 3 * Real.log n := by
  rcases hn.eq_or_lt with h | h
  · subst h
    have := logStarReal_le ((1:ℕ):ℝ) 0 (by simp)
    have : logStarReal ((1:ℕ):ℝ) = 0 := by omega
    rw [this]; simp
  have hn2 : (2:ℝ) ≤ n := by exact_mod_cast h
  set y := Real.logb 2 n with hy
  have hy1 : 1 ≤ y := by
    rw [hy, Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    simpa using hn2
  have hc : 1 ≤ ⌈y⌉₊ := Nat.one_le_ceil_iff.2 (by linarith)
  obtain ⟨j, hj, h'⟩ := iter_le (⌈y⌉₊ - 1) y (by
    rw [Nat.cast_sub hc]; push_cast; linarith [Nat.le_ceil y])
  have h1 : logStarReal n ≤ j + 1 := Nat.sInf_le (by
    show (Real.logb 2)^[j+1] (n:ℝ) ≤ 1
    rw [Function.iterate_succ_apply]; exact h')
  have h2 : logStarReal n ≤ ⌈y⌉₊ := by omega
  have h3 : (logStarReal n : ℝ) ≤ 2 * y := by
    have : (logStarReal n : ℝ) ≤ ⌈y⌉₊ := by exact_mod_cast h2
    have := Nat.ceil_lt_add_one (show 0 ≤ y by linarith)
    linarith
  have hl2 : (0.69:ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hlog : 0 ≤ Real.log n := Real.log_nonneg (by linarith)
  have hy' : y * Real.log 2 = Real.log n := by
    rw [hy, Real.logb, div_mul_cancel₀]; positivity
  nlinarith

/-- The elementary comparison of exponents. -/
lemma exponent_bound (B N s L J lnW : ℝ) (hB : 0 ≤ B) (hN : 0 ≤ N) (hs : 1 ≤ s) (hL : 0 ≤ L)
    (hLN : L ≤ 3 * N) (hLs : L * Real.log s ≤ L * N + s ^ 2 * Real.log s)
    (hJ0 : 0 ≤ J) (hJ : J ≤ B * (2 + L + s)) (hW : lnW ≤ 1 + 2 * N + Real.log s) (hW0 : 0 ≤ lnW) :
    J ^ 2 * Real.log 2 + (J + 1) * lnW ≤
      (100 * (2 * B + 1) ^ 2) * (1 + (s + L) * N + s ^ 2 * Real.log s) := by
  have hls : 0 ≤ Real.log s := Real.log_nonneg hs
  set X := (s + L) * N with hX
  set Y := s ^ 2 * Real.log s with hY
  have hX0 : 0 ≤ X := mul_nonneg (by linarith) hN
  have hY0 : 0 ≤ Y := mul_nonneg (sq_nonneg _) hls
  set B' := 2 * B + 1 with hB'
  have hB'1 : 1 ≤ B' := by linarith
  have hJ1 : J + 1 ≤ B' * (L + s) * 2 := by
    have h1 : B * (2 + L + s) ≤ B * (3 * (L + s)) := mul_le_mul_of_nonneg_left (by linarith) hB
    have h2 : B' * (L + s) * 2 = 4 * (B * (L + s)) + 2 * (L + s) := by rw [hB']; ring
    have h3 : 0 ≤ B * (L + s) := mul_nonneg hB (by linarith)
    nlinarith
  have hl2 : Real.log 2 ≤ 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl20 : 0 ≤ Real.log 2 := Real.log_nonneg one_le_two
  have hs2 : s ^ 2 * Real.log 2 ≤ Y + 4 := by
    rcases le_or_gt 2 s with h | h
    · have : Real.log 2 ≤ Real.log s := Real.log_le_log two_pos h
      have := mul_le_mul_of_nonneg_left this (sq_nonneg s)
      linarith
    · have : s ^ 2 ≤ 4 := by nlinarith
      have := mul_le_mul this hl2 hl20 (by norm_num : (0:ℝ) ≤ 4)
      linarith
  have hL2 : L ^ 2 * Real.log 2 ≤ 3 * X := by
    have h1 : L ^ 2 * Real.log 2 ≤ L ^ 2 := by
      have := mul_le_mul_of_nonneg_left hl2 (sq_nonneg L); linarith
    have h2 : L ^ 2 ≤ L * (3 * N) := by rw [sq]; exact mul_le_mul_of_nonneg_left hLN hL
    have h3 : L * N ≤ X := mul_le_mul_of_nonneg_right (by linarith) hN
    linarith
  have hsq : J ^ 2 * Real.log 2 ≤ 8 * B' ^ 2 * (3 * X + Y + 4) := by
    have h1 : J ≤ B' * (L + s) * 2 := by linarith
    have h2 : J ^ 2 ≤ (B' * (L + s) * 2) ^ 2 := pow_le_pow_left₀ hJ0 h1 2
    have h3 : (L + s) ^ 2 ≤ 2 * (L ^ 2 + s ^ 2) := by nlinarith [sq_nonneg (L - s)]
    have h4 : J ^ 2 ≤ 8 * B' ^ 2 * (L ^ 2 + s ^ 2) := by
      have := mul_le_mul_of_nonneg_left h3 (show 0 ≤ 4 * B' ^ 2 by positivity)
      nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 hl20
    have h6 : (L ^ 2 + s ^ 2) * Real.log 2 ≤ 3 * X + Y + 4 := by rw [add_mul]; linarith
    have := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 8 * B' ^ 2 by positivity)
    nlinarith
  have hs3 : s ≤ Y + 3 := by
    rcases le_or_gt 3 s with h | h
    · have h1 : 1 ≤ Real.log s := by
        rw [Real.le_log_iff_exp_le (by linarith)]
        have := Real.exp_one_lt_d9; linarith
      have h2 : s ≤ s ^ 2 * 1 := by nlinarith
      have h3 := mul_le_mul_of_nonneg_left h1 (sq_nonneg s)
      linarith
    · linarith
  have hsl : s * Real.log s ≤ Y := mul_le_mul_of_nonneg_right (by nlinarith) hls
  have hLX : L ≤ 3 * X := by
    have : 3 * N ≤ 3 * X := by
      have : N ≤ X := by
        have := mul_le_mul_of_nonneg_right (show 1 ≤ s + L by linarith) hN
        linarith
      linarith
    linarith
  have hLN' : L * N ≤ X := mul_le_mul_of_nonneg_right (by linarith) hN
  have hprod : (L + s) * (1 + 2 * N + Real.log s) ≤ 6 * X + 3 * Y + 3 := by
    have e : (L + s) * (1 + 2 * N + Real.log s) =
        L + s + 2 * X + (L * Real.log s + s * Real.log s) := by rw [hX]; ring
    rw [e]; linarith
  have hlin : (J + 1) * lnW ≤ 2 * B' * (6 * X + 3 * Y + 3) := by
    have h1 : (J + 1) * lnW ≤ (B' * (L + s) * 2) * (1 + 2 * N + Real.log s) :=
      mul_le_mul hJ1 hW hW0 (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num))
    have h2 := mul_le_mul_of_nonneg_left hprod (show 0 ≤ 2 * B' by linarith)
    nlinarith
  have hB2 : B' ≤ B' ^ 2 := by nlinarith
  have h7 : 2 * B' * (6 * X + 3 * Y + 3) ≤ 2 * B' ^ 2 * (6 * X + 3 * Y + 3) :=
    mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hB'2 : 0 ≤ B' ^ 2 := sq_nonneg _
  have h8 := mul_nonneg hB'2 hX0
  have h9 := mul_nonneg hB'2 hY0
  nlinarith

/-- From `log Z ≤ A (1 + log Y)` to the polynomial form of the time bound. -/
lemma poly_bound (C1 A C Y Z : ℝ) (hC1 : 0 < C1) (hA : 0 ≤ A) (hY : 1 ≤ Y) (hZ : 0 < Z)
    (h : Real.log Z ≤ A * (1 + Real.log Y)) (hC : C1 * Real.exp (A * C1) ≤ C) (hC' : A * C1 ≤ C) :
    C1 * Z ^ C1 ≤ C * Y ^ C := by
  have hY0 : 0 < Y := by linarith
  have h1 : Z ^ C1 ≤ Real.exp (A * C1) * Y ^ (A * C1) := by
    rw [Real.rpow_def_of_pos hZ, Real.rpow_def_of_pos hY0, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have := mul_le_mul_of_nonneg_right h hC1.le
    nlinarith
  have h2 : Y ^ (A * C1) ≤ Y ^ C := Real.rpow_le_rpow_of_exponent_le hY hC'
  have hC0 : 0 ≤ C := le_trans (mul_nonneg hA hC1.le) hC'
  calc C1 * Z ^ C1 ≤ C1 * (Real.exp (A * C1) * Y ^ C) := by
        refine mul_le_mul_of_nonneg_left (h1.trans ?_) hC1.le
        exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
    _ = C1 * Real.exp (A * C1) * Y ^ C := by ring
    _ ≤ C * Y ^ C := mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hY0.le _)

/-- The whole time comparison. `M` is `1/α₀`, `L` the exponent shift of the target. -/
lemma time_bound (C1 B A C : ℝ) (hC1 : 0 < C1) (hB : 0 ≤ B) (hA : A = 100 * (2 * B + 1) ^ 2)
    (hC : C1 * Real.exp (A * C1) ≤ C) (hC' : A * C1 ≤ C)
    (K m n J : ℕ) (hK : 0 < K) (hm : 0 < m) (hn : 0 < n) (ε M L : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hM : 1 ≤ M) (hMn : Real.log M ≤ 1 + Real.log n) (hL : 0 ≤ L) (hLN : L ≤ 3 * Real.log n)
    (hLn : L ≤ n) (hJ : (J:ℝ) ≤ B * (2 + L + 1 / ε)) :
    C1 * ((K : ℝ) * m * (2 : ℝ) ^ (J ^ 2) * ((n : ℝ) / ((1 / M) * ε)) ^ (J + 1)) ^ C1 ≤
      C * ((K : ℝ) * m * (n : ℝ) ^ (1 / ε + L) * (1 / ε) ^ (1 / ε ^ 2)) ^ C := by
  set s := 1 / ε with hs
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ hε]; linarith
  have hs0 : 0 < s := by linarith
  have hs2 : 1 / ε ^ 2 = s ^ 2 := by rw [hs, div_pow, one_pow]
  rw [hs2]
  have hK1 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hM0 : 0 < M := by linarith
  have hKm : (1:ℝ) ≤ (K:ℝ) * m := one_le_mul_of_one_le_of_one_le hK1 hm1
  have hKm0 : (0:ℝ) < (K:ℝ) * m := by linarith
  have hN : 0 ≤ Real.log n := Real.log_nonneg hn1
  set W := (n : ℝ) / ((1 / M) * ε) with hW
  have hWe : W = n * M * s := by rw [hW, hs]; field_simp
  have hW1 : 1 ≤ W := by
    rw [hWe]
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn1 hM) hs1
  have hW0 : 0 < W := by linarith
  have hlogW : Real.log W = Real.log n + Real.log M + Real.log s := by
    rw [hWe, Real.log_mul (by positivity) hs0.ne', Real.log_mul hn0.ne' hM0.ne']
  have hY1 : 1 ≤ (K : ℝ) * m * (n : ℝ) ^ (s + L) * s ^ (s ^ 2) := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hKm ?_) ?_
    · exact Real.one_le_rpow hn1 (by linarith)
    · exact Real.one_le_rpow hs1 (sq_nonneg _)
  have hlogY : Real.log ((K : ℝ) * m * (n : ℝ) ^ (s + L) * s ^ (s ^ 2)) =
      Real.log ((K:ℝ) * m) + (s + L) * Real.log n + s ^ 2 * Real.log s := by
    have a : (0:ℝ) < (n : ℝ) ^ (s + L) := Real.rpow_pos_of_pos hn0 _
    have b : (0:ℝ) < s ^ (s ^ 2) := Real.rpow_pos_of_pos hs0 _
    rw [Real.log_mul (mul_pos hKm0 a).ne' b.ne', Real.log_mul hKm0.ne' a.ne',
      Real.log_rpow hn0, Real.log_rpow hs0]
  have hA1 : 1 ≤ A := by
    rw [hA]
    have : 1 ≤ (2 * B + 1) ^ 2 := one_le_pow₀ (by linarith)
    linarith
  refine poly_bound C1 A C _ _ hC1 (by linarith) hY1 (by positivity) ?_ hC hC'
  rw [hlogY]
  have h2 : (0:ℝ) < (2:ℝ) ^ (J^2) := by positivity
  have h3 : (0:ℝ) < W ^ (J+1) := pow_pos hW0 _
  rw [Real.log_mul (mul_pos hKm0 h2).ne' h3.ne', Real.log_mul hKm0.ne' h2.ne',
    Real.log_pow, Real.log_pow]
  push_cast
  have hLs : L * Real.log s ≤ L * Real.log n + s ^ 2 * Real.log s := by
    have hls : 0 ≤ Real.log s := Real.log_nonneg hs1
    rcases le_or_gt s n with h | h
    · have : Real.log s ≤ Real.log n := Real.log_le_log hs0 h
      have := mul_le_mul_of_nonneg_left this hL
      have := mul_nonneg (sq_nonneg s) hls
      linarith
    · have h1 : L ≤ s ^ 2 := by
        have : s ≤ s ^ 2 := by nlinarith
        linarith
      have := mul_le_mul_of_nonneg_right h1 hls
      have := mul_nonneg hL hN
      linarith
  have key := exponent_bound B (Real.log n) s L J (Real.log W) hB hN hs1 hL hLN hLs
    (Nat.cast_nonneg _) hJ (by rw [hlogW]; linarith) (Real.log_nonneg hW1)
  rw [← hA] at key
  have hlKm : Real.log ((K:ℝ) * m) ≤ A * Real.log ((K:ℝ) * m) :=
    le_mul_of_one_le_left (Real.log_nonneg hKm) hA1
  nlinarith

lemma ON_nonneg {K m n : ℕ} (I : Instance K m n) (hI : I.Valid) : 0 ≤ I.ON := by
  unfold Instance.ON
  refine Real.iSup_nonneg fun τ => Finset.sum_nonneg fun ω _ => mul_nonneg ?_ (hI.1 _)
  exact Finset.sum_nonneg fun h _ => mul_nonneg (hI.2.1 h) (hI.2.2.2.1 h ω)

lemma reward_bound {K m n : ℕ} (I : Instance K m n) (hI : I.Valid) (hS : I.Standing)
    (ε α r : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) (J : ℕ)
    (hJ : 1 - ε / 2 ≤ alphaSeq α J) (A : Policy m n) (hA : I.PolicyValid A)
    (hc : I.Competitive A α I.pathMax) (E : ℕ → Estimator m n)
    (hE : ∀ ℓ, I.EstimatorGuarantee (E ℓ) (I.Zseq α ℓ) (ε / 4))
    (hr : I.reward (I.alg2 A α E J) ≤ r) : (1 - ε) * I.ON ≤ r := by
  have h := lemma_5 I hI hS (ε/4) α (by linarith) (by linarith) hα0 hα1 A hA hc E hE J
  refine le_trans ?_ (le_trans h.2 (le_trans h.1 hr))
  refine mul_le_mul_of_nonneg_right ?_ (ON_nonneg I hI)
  have h1 : 1 - ε / 2 ≤ (1 - ε / 4) ^ 2 := by nlinarith
  have h2 : 1 - ε ≤ (1 - ε / 2) * (1 - ε / 2) := by nlinarith
  exact h2.trans (mul_le_mul hJ h1 (by linarith) (le_trans (by linarith) hJ))

lemma least_J (C0 : ℝ)
    (h6 : ∀ ε α₀ : ℝ, 0 < ε → ε ≤ 1 → 0 < α₀ → α₀ ≤ 1 →
      ∃ J : ℕ, (J : ℝ) ≤ C0 * ((logStarReal (1 / α₀) : ℝ) + 1 / ε) ∧ 1 - ε / 2 ≤ alphaSeq α₀ J)
    (ε α : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ J, IsLeast {j : ℕ | 1 - ε / 2 ≤ alphaSeq α j} J ∧
      (J : ℝ) ≤ C0 * ((logStarReal (1 / α) : ℝ) + 1 / ε) := by
  classical
  obtain ⟨J, hJ, h⟩ := h6 ε α hε hε1 hα0 hα1
  have hex : ∃ j, 1 - ε / 2 ≤ alphaSeq α j := ⟨J, h⟩
  refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun j hj => Nat.find_min' hex hj⟩, ?_⟩
  exact le_trans (by exact_mod_cast Nat.find_min' hex h) hJ

end BayesOptStop.Scheme.Dev.T3

namespace BayesOptStop.Scheme

open BayesOptStop.Scheme.Dev.T3 in
theorem chk_theorem_3 :
    ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∃ P : Program, Admissible P ∧
        ∀ (K m n : ℕ), 0 < K → 0 < m → 0 < n →
        ∀ I : Instance K m n, I.Valid → I.Standing →
        ∀ o : Oracle, I.OracleAdmissible o →
          (1 - ε) * I.ON ≤ I.programReward P o (I.correlInput ε) ∧
            ∀ (ω : Fin n → Fin m) (u : ℕ → ℝ), TapeInSupport u →
              HaltsWithin P (I.obsList ω) o (I.correlInput ε) u
                (C * ((K : ℝ) * m * (n : ℝ) ^ (1 / ε + (PredAdvice.logStar n : ℝ)) *
                  (1 / ε) ^ (1 / ε ^ 2)) ^ C)) ∧
      (∃ P : Program, Admissible P ∧ OracleFree P ∧
        ∀ (K m n : ℕ), 0 < K → 0 < m → 0 < n →
        ∀ D : NonIIDData K m n, D.Valid → D.toInstance.Standing →
          (1 - ε) * D.toInstance.ON ≤ D.toInstance.programReward P Oracle.zero (D.input ε) ∧
            ∀ (ω : Fin n → Fin m) (u : ℕ → ℝ), TapeInSupport u →
              HaltsWithin P (D.toInstance.obsList ω) Oracle.zero (D.input ε) u
                (C * ((K : ℝ) * m *
                  (n : ℝ) ^ (1 / ε + (PredAdvice.logStar (min n (2 * K)) : ℝ)) *
                  (1 / ε) ^ (1 / ε ^ 2)) ^ C)) ∧
      (∃ P : Program, Admissible P ∧ OracleFree P ∧
        ∀ (K m n : ℕ), 0 < K → 0 < m → 0 < n →
        ∀ D : IIDData K m, D.Valid → (D.toInstance n).Standing →
          (1 - ε) * (D.toInstance n).ON ≤
              (D.toInstance n).programReward P Oracle.zero (D.input n ε) ∧
            ∀ (ω : Fin n → Fin m) (u : ℕ → ℝ), TapeInSupport u →
              HaltsWithin P ((D.toInstance n).obsList ω) Oracle.zero (D.input n ε) u
                (C * ((K : ℝ) * m * (n : ℝ) ^ (1 / ε) * (1 / ε) ^ (1 / ε ^ 2)) ^ C)) := by
  obtain ⟨C0, hC0, h6⟩ := lemma_6
  obtain ⟨C1, hC1, H1⟩ := alg2_implementation_correl
  obtain ⟨C2, hC2, H2⟩ := alg2_implementation_noniid
  obtain ⟨C3, hC3, H3⟩ := alg2_implementation_iid
  set B := 3 * C0 with hB
  have hB0 : 0 ≤ B := by linarith
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 100 * (2 * B + 1) ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity
  obtain ⟨C, hCa, hCb⟩ : ∃ C : ℝ,
      (∀ c ∈ [C1, C2, C3], c * Real.exp (A * c) ≤ C) ∧ (∀ c ∈ [C1, C2, C3], A * c ≤ C) := by
    have pos : ∀ c ∈ [C1, C2, C3], 0 < c := by
      intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> assumption
    let f : ℝ → ℝ := fun c => c * Real.exp (A * c) + A * c
    refine ⟨f C1 + f C2 + f C3, ?_⟩
    have hf : ∀ c ∈ [C1, C2, C3], c * Real.exp (A * c) ≤ f c ∧ A * c ≤ f c ∧ 0 ≤ f c := by
      intro c hc
      have h1 : 0 ≤ c * Real.exp (A * c) := mul_nonneg (pos c hc).le (Real.exp_pos _).le
      have h2 : 0 ≤ A * c := mul_nonneg hA0 (pos c hc).le
      exact ⟨le_add_of_nonneg_right h2, le_add_of_nonneg_left h1, add_nonneg h1 h2⟩
    have hle : ∀ c ∈ [C1, C2, C3], f c ≤ f C1 + f C2 + f C3 := by
      intro c hc
      have a := (hf C1 (by simp)).2.2
      have b := (hf C2 (by simp)).2.2
      have d := (hf C3 (by simp)).2.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl <;> linarith
    exact ⟨fun c hc => (hf c hc).1.trans (hle c hc), fun c hc => (hf c hc).2.1.trans (hle c hc)⟩
  have hCpos : 0 < C := lt_of_lt_of_le (mul_pos hC1 (Real.exp_pos _)) (hCa C1 (by simp))
  have hC0B : ∀ x : ℝ, 0 ≤ x → C0 * x ≤ B * x := fun x hx =>
    mul_le_mul_of_nonneg_right (by linarith) hx
  refine ⟨C, hCpos, fun ε hε hε1 => ?_⟩
  have hs : 0 ≤ 1 / ε := by positivity
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨P, hP, H⟩ := H1 ε hε hε1
    refine ⟨P, hP, fun K m n hK hm hn I hI hS o ho => ?_⟩
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hα0 : (0:ℝ) < 1 / (n:ℝ) := by positivity
    have hα1 : 1 / (n:ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hn1
    obtain ⟨J, hJl, hJ⟩ := least_J C0 h6 ε _ hε hε1 hα0 hα1
    rw [one_div_one_div] at hJ
    obtain ⟨⟨Ap, hv, hc, E, hE, hr⟩, ht⟩ := H K m n hK hm hn I hI hS o ho J hJl
    refine ⟨reward_bound I hI hS ε _ _ hε hε1 hα0 hα1 J hJl.1 Ap hv hc E hE hr, fun ω u hu => ?_⟩
    obtain ⟨k, hk, hh⟩ := ht ω u hu
    refine ⟨k, hk.trans ?_, hh⟩
    have e : (PredAdvice.logStar n : ℝ) = (logStarReal n : ℝ) := rfl
    rw [e]
    have hL : (0:ℝ) ≤ logStarReal n := Nat.cast_nonneg _
    refine time_bound C1 B A C hC1 hB0 hA (hCa C1 (by simp)) (hCb C1 (by simp)) K m n J hK hm hn
      ε n (logStarReal n) hε hε1 hn1 (by linarith) hL (logStarReal_le_log n hn)
      (logStarReal_le_self n hn) ?_
    exact hJ.trans (le_trans (hC0B _ (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hB0))
  · obtain ⟨P, hP, hPo, H⟩ := H2 ε hε hε1
    refine ⟨P, hP, hPo, fun K m n hK hm hn D hD hS => ?_⟩
    set M := min n (2 * K) with hM
    have hM0 : 1 ≤ M := by omega
    have hMn : M ≤ n := min_le_left _ _
    have hM1 : (1:ℝ) ≤ M := by exact_mod_cast hM0
    have hα0 : (0:ℝ) < 1 / (M:ℝ) := by positivity
    have hα1 : 1 / (M:ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hM1
    have hI : D.toInstance.Valid := by
      refine ⟨hD.1, hD.2.1, hD.2.2.1, fun h ω => by
        show 0 ≤ ∏ s, D.pmf h s (ω s)
        exact Finset.prod_nonneg fun s _ => hD.2.2.2.1 h s _,
        fun h => ?_⟩
      show ∑ ω : Fin n → Fin m, ∏ s, D.pmf h s (ω s) = 1
      rw [← Fintype.prod_sum]
      exact Finset.prod_eq_one fun s _ => hD.2.2.2.2 h s
    obtain ⟨J, hJl, hJ⟩ := least_J C0 h6 ε _ hε hε1 hα0 hα1
    rw [one_div_one_div] at hJ
    obtain ⟨⟨Ap, hv, hc, E, hE, hr⟩, ht⟩ := H K m n hK hm hn D hD hS J hJl
    refine ⟨reward_bound D.toInstance hI hS ε _ _ hε hε1 hα0 hα1 J hJl.1 Ap hv hc E hE hr,
      fun ω u hu => ?_⟩
    obtain ⟨k, hk, hh⟩ := ht ω u hu
    refine ⟨k, hk.trans ?_, hh⟩
    have e : (PredAdvice.logStar M : ℝ) = (logStarReal M : ℝ) := rfl
    rw [e]
    have hL : (0:ℝ) ≤ logStarReal M := Nat.cast_nonneg _
    have hlogM : Real.log M ≤ Real.log n :=
      Real.log_le_log (by positivity) (by exact_mod_cast hMn)
    refine time_bound C2 B A C hC2 hB0 hA (hCa C2 (by simp)) (hCb C2 (by simp)) K m n J hK hm hn
      ε M (logStarReal M) hε hε1 hM1 (by linarith) hL
      ((logStarReal_le_log M hM0).trans (by linarith))
      ((logStarReal_le_self M hM0).trans (by exact_mod_cast hMn)) ?_
    exact hJ.trans (le_trans (hC0B _ (by linarith))
      (mul_le_mul_of_nonneg_left (by linarith) hB0))
  · obtain ⟨P, hP, hPo, H⟩ := H3 ε hε hε1
    refine ⟨P, hP, hPo, fun K m n hK hm hn D hD hS => ?_⟩
    have hα0 : (0:ℝ) < Real.exp (-1) := Real.exp_pos _
    have hα1 : Real.exp (-1) ≤ 1 := by
      have : Real.exp (-1) ≤ Real.exp 0 := Real.exp_le_exp.2 (by norm_num)
      simpa using this
    have hI : (D.toInstance n).Valid := by
      refine ⟨hD.1, hD.2.1, hD.2.2.1, fun h ω => by
        show 0 ≤ ∏ s, D.pmf h (ω s)
        exact Finset.prod_nonneg fun s _ => hD.2.2.2.1 h _,
        fun h => ?_⟩
      show ∑ ω : Fin n → Fin m, ∏ s, D.pmf h (ω s) = 1
      rw [← Fintype.prod_sum (fun (_ : Fin n) q => D.pmf h q)]
      exact Finset.prod_eq_one fun s _ => hD.2.2.2.2 h
    obtain ⟨J, hJl, hJ⟩ := least_J C0 h6 ε _ hε hε1 hα0 hα1
    obtain ⟨⟨Ap, hv, hc, E, hE, hr⟩, ht⟩ := H K m n hK hm hn D hD hS J hJl
    refine ⟨reward_bound (D.toInstance n) hI hS ε _ _ hε hε1 hα0 hα1 J hJl.1 Ap hv hc E hE hr,
      fun ω u hu => ?_⟩
    obtain ⟨k, hk, hh⟩ := ht ω u hu
    refine ⟨k, hk.trans ?_, hh⟩
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
    have e1 : 1 / Real.exp (-1) = Real.exp 1 := by
      rw [Real.exp_neg, one_div, inv_inv]
    have hls : logStarReal (1 / Real.exp (-1)) ≤ 2 := by
      refine logStarReal_le _ 2 ?_
      rw [e1]
      have := Real.exp_one_lt_d9
      push_cast; linarith
    have hbase : ((n : ℝ) / (Real.exp (-1) * ε)) = (n : ℝ) / ((1 / Real.exp 1) * ε) := by
      rw [Real.exp_neg, one_div]
    have hexp : (n:ℝ) ^ (1 / ε) = (n:ℝ) ^ (1 / ε + 0) := by rw [add_zero]
    rw [hbase, hexp]
    have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    refine time_bound C3 B A C hC3 hB0 hA (hCa C3 (by simp)) (hCb C3 (by simp)) K m n J hK hm hn
      ε (Real.exp 1) 0 hε hε1 he1
      (by rw [Real.log_exp]; linarith [Real.log_nonneg hn1]) le_rfl
      (by linarith [Real.log_nonneg hn1]) (Nat.cast_nonneg _) ?_
    have h2 : (logStarReal (1 / Real.exp (-1)) : ℝ) ≤ 2 := by exact_mod_cast hls
    exact hJ.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add h2 le_rfl) hC0.le)
      (le_trans (hC0B _ (by linarith)) (le_of_eq (by ring))))

end BayesOptStop.Scheme

theorem solution : type_of% @BayesOptStop.Scheme.chk_theorem_3 := @BayesOptStop.Scheme.chk_theorem_3
