-- Prove2me | solution 1 for StationaryBipMatching.alg1_bound
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:35:49.557135+00:00
-- url     : https://prove2.me/submissions/91cdba33-918a-4d9c-b22a-18f09a79c5c6
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_da.hex_80.Thm_StationaryBipMatching_online_type_gain_bound
import Theorems.hex_a8.hex_60.Thm_StationaryBipMatching_online_gain_dominates_independent

open StationaryBipMatching

theorem solution {m k : ℕ} (M : Market m k) (x : LPSol m k) (hx : M.IsTLPonOptimal x) :
    M.gain (M.alg1Policy x) ≥ (((1 - 1 / Real.exp 1) * M.lpGain x : ℝ) : EReal) := by
  let c := 1 - 1 / Real.exp 1
  have hc : 0 ≤ c := sub_nonneg.mpr ((div_le_one (Real.exp_pos _)).mpr (Real.one_le_exp (by norm_num)))
  have hnn (j) : 0 ≤ M.lpGainSet x {j} := by
    simp only [Market.lpGainSet,Finset.sum_singleton]
    exact Finset.sum_nonneg fun i _ => mul_nonneg (M.reward_nonneg i j) (hx.1.1.2.2.1 i j)
  have hs : c * M.lpGain x = ∑ j, c * M.lpGainSet x {j} := by
    simp only [Market.lpGainSet,Market.lpGain,Finset.sum_singleton,← Finset.mul_sum]
    rw [Finset.sum_comm]
  have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ => online_type_gain_bound M x hx j)
  apply le_trans _ (online_gain_dominates_independent M x hx)
  change ((c * M.lpGain x : ℝ) : EReal) ≤ _
  trans (ENNReal.ofReal (c * M.lpGain x) : EReal)
  · rw [EReal.coe_ennreal_ofReal]
    exact_mod_cast le_max_left _ _
  · apply EReal.coe_ennreal_strictMono.monotone
    rw [hs,ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg hc (hnn i))]
    exact h
