-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sup_impulse_terminal_reward_sum_over_stages
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:47.420408+00:00
-- url     : https://prove2.me/submissions/da844e61-d614-4797-b2a1-9fa97307bb52

import Definitions.hex_62.hex_23.Def_Kyprianou_Ch08_ImpulseStageRewards
import Theorems.hex_91.hex_32.Thm_Kyprianou_Ch08_StageB_sup_impulse_eligible_grid_bounded
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic.Linarith

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (w : Ω)
    (q θ x a d : ℝ) (hd : 0 < d)
    (hb : ∀ t : ℝ≥0, BddAbove {z : ℝ | ∃ s : ℝ≥0, s ≤ t ∧ z = X s w}) :
    (∑' n, impulseStageReward X q θ x a d n w) =
      ENNReal.ofReal (supImpulsePayoff X q θ x a d w) := by
  classical
  let T (n : ℕ) := tauPlus X (x + (n : ℝ) * d) w
  let τ := supImpulseRuin X x a d w
  have hmono : Monotone T := by
    intro n m hnm
    unfold T tauPlus
    apply sInf_le_sInf
    rintro _ ⟨s,hs,rfl,hm⟩
    have he : (n:ℝ) ≤ (m:ℝ) := Nat.cast_le.mpr hnm
    exact ⟨s,hs,rfl,by linarith [mul_le_mul_of_nonneg_right he hd.le]⟩
  by_cases hTop : τ = ⊤
  · have hPay : supImpulsePayoff X q θ x a d w = 0 := by
      unfold supImpulsePayoff
      rw [show supImpulseRuin X x a d w = ⊤ from hTop]
    simp [impulseStageReward, hPay]
  obtain ⟨t,ht⟩ := WithTop.ne_top_iff_exists.mp hTop
  obtain ⟨B,hB⟩ := sup_impulse_eligible_grid_bounded X w x d t (hb (t+1))
  have hex : ∃ n : ℕ, τ < T (n+1) := by
    obtain ⟨n,hn⟩ := exists_nat_gt (B / d)
    refine ⟨n,lt_of_not_ge fun hn' => ?_⟩
    have hbound : (((n+1 : ℕ) : ℝ) * d) ≤ B := hB
      ⟨n+1,rfl,Or.inr (hn'.trans_eq ht.symm)⟩
    have hbad := (div_lt_iff₀ hd).mp hn
    push_cast at hbound
    linarith
  let n := Nat.find hex
  have hTn : τ < T (n+1) := Nat.find_spec hex
  have hPaid : n = 0 ∨ T n ≤ τ := by
    cases hn : n with
    | zero => exact Or.inl rfl
    | succ m =>
      refine Or.inr (le_of_not_gt ?_)
      exact Nat.find_min hex (by omega)
  have hRest (m : ℕ) (hm : m ≠ n) : impulseStageReward X q θ x a d m w = 0 := by
    unfold impulseStageReward
    change (if (m = 0 ∨ T m ≤ τ) ∧ τ < T (m + 1) then _ else _) = _
    apply if_neg
    rintro ⟨hpm,htm⟩
    rcases lt_or_gt_of_ne hm with hml | hnm
    · rcases hPaid with hn0 | hn'
      · omega
      · exact htm.not_ge ((hmono (by omega)).trans hn')
    · rcases hpm with hm0 | hm'
      · omega
      · exact hTn.not_ge ((hmono (by omega)).trans hm')
  rw [tsum_eq_single n hRest]
  exact if_pos ⟨hPaid,hTn⟩
