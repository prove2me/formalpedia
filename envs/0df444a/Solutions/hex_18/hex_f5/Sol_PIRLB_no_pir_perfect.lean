-- Prove2me | solution 1 for PIRLB.no_pir_perfect
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-11-30T20:03:08.256607+00:00
-- url     : https://prove2.me/submissions/e6e54ab5-61f0-487e-a969-1b23d0658d83
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_c4.hex_b4.Thm_PIRLB_compress_perfect
import Theorems.hex_ac.hex_78.Thm_PIRLB_dual_pir_bound
open Filter Topology

open PIRLB

theorem solution : ∃ N : ℕ, ∀ n ≥ N, ∀ (k s t q : ℕ) (ε : ℝ) (P : Scheme n k s),
    27 * s ≤ k → (k : ℝ) ≤ 0.19 * n → 1000 * Real.logb 2 n ≤ k → 2 * t ≤ n →
    (2 : ℝ) ^ (4 - (s : ℤ)) ≤ ε →
    Subsingleton P.ΩC → P.DownloadBits t → P.ClientQueries q → P.Correct ε →
    ¬ P.Private 0 q := by
  obtain ⟨N₀, hN₀⟩ := dual_pir_bound
  refine ⟨max N₀ 1, ?_⟩
  intro n hn k s t q ε P hsk hkn hlog ht hε hdet hdown hq hcor hpriv
  have hn₀ : N₀ ≤ n := le_trans (le_max_left _ _) hn
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  obtain ⟨T, hT⟩ := compress_perfect (by omega) P t q ε hdet hdown hq hcor hpriv
  have hub := hN₀ n hn₀ t k s ht hlog hkn T
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-(s : ℤ)) := by positivity
  have hlow : (2 : ℝ) ^ ((4 : ℝ) - 2 * s) ≤ ε * (2 : ℝ) ^ (-(s : ℤ)) := by
    have e : (2 : ℝ) ^ ((4 : ℝ) - 2 * s) = (2 : ℝ) ^ (4 - (s : ℤ)) * (2 : ℝ) ^ (-(s : ℤ)) := by
      rw [← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), ← Real.rpow_intCast]
      congr 1
      push_cast
      ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hε hpos.le
  have hlt : (2 : ℝ) ^ ((s : ℝ) - 0.15 * k) < (2 : ℝ) ^ ((4 : ℝ) - 2 * s) := by
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num)
    have : (27 * s : ℝ) ≤ k := by exact_mod_cast hsk
    nlinarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)]
  linarith
