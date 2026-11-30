-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.discountedNonnegativeSeriesExponentialBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:39:03.510772+00:00
-- url     : https://prove2.me/submissions/6d272638-74e6-4e0d-8022-91dd85a61baf

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
open Filter Set
open scoped ENNReal Topology BigOperators
set_option autoImplicit false

theorem solution (b : Nat → Real) (hb : ∀ n, 0 ≤ b n ∧ b n ≤ 1) :
    ((∑' n, ENNReal.ofReal (b n)) < ⊤ →
      ∃ c : Real, 0 < c ∧ ∀ q : Real, 0 < q → q < 1 →
        c ≤ Real.exp (-(∑' n : Nat, q^(n+1)*b n))) ∧
    (∀ c : Real, 0 < c →
      (∀ q : Real, 0 < q → q < 1 →
        c ≤ Real.exp (-(∑' n : Nat, q^(n+1)*b n))) →
      (∑' n, ENNReal.ofReal (b n)) ≤ ENNReal.ofReal (-Real.log c)) := by
  have hDisc (q : Real) (hq : 0<q) (hq1 : q<1) :
      Summable (fun n : Nat => q^(n+1)*b n) := by
    have hG := (summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq.le hq1)
    exact Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hq.le _) (hb n).1)
      (fun n => by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hb n).2
          (pow_nonneg hq.le (n+1))) hG
  constructor
  · intro hfin
    have hs : Summable b := by
      simpa only [ENNReal.toReal_ofReal (hb _).1] using
        (ENNReal.summable_toReal hfin.ne : Summable (fun n => (ENNReal.ofReal (b n)).toReal))
    refine ⟨Real.exp (-(∑' n, b n)), Real.exp_pos _, ?_⟩
    intro q hq hq1
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact (hDisc q hq hq1).tsum_le_tsum
      (fun n => by
        have hh := pow_le_one₀ hq.le hq1.le (n := n+1)
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (hb n).1) hs
  · intro c hc hC
    have hP (N : Nat) : (∑ n ∈ Finset.range N, b n) ≤ -Real.log c := by
      let f (q : Real) := ∑ n ∈ Finset.range N, q^(n+1)*b n
      have hcont : Continuous f := by fun_prop
      have hlim : Tendsto f (𝓝[<] (1:Real))
          (𝓝 (∑ n ∈ Finset.range N, b n)) := by
        have hl : Tendsto f (𝓝[<] (1:Real)) (𝓝 (f 1)) :=
          (hcont.continuousAt (x := (1:Real))).tendsto.mono_left nhdsWithin_le_nhds
        simpa [f] using hl
      have : NeBot (𝓝[<] (1:Real)) := nhdsWithin_Iio_neBot le_rfl
      apply le_of_tendsto hlim
      filter_upwards [(eventually_gt_nhds (show (0:Real)<1 by norm_num)).filter_mono
        nhdsWithin_le_nhds, self_mem_nhdsWithin] with q hq hq1
      have hh := Real.log_le_log hc (hC q hq hq1)
      rw [Real.log_exp] at hh
      have hs := (hDisc q hq hq1).sum_le_tsum (Finset.range N)
        (fun n _ => mul_nonneg (pow_nonneg hq.le _) (hb n).1)
      dsimp [f]
      linarith
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro N
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => (hb n).1)]
    exact ENNReal.ofReal_le_ofReal (hP N)
