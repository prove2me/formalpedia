-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.complexMeshRewardRatioLimitV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:28:25.836155+00:00
-- url     : https://prove2.me/submissions/a25aaa39-adcc-4457-9846-fe362c5d2537

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic
open Filter Set
open scoped Topology
set_option autoImplicit false

/-- A convergent complex geometric terminal mesh has the ratio of killed exponents. -/
theorem solution (a b m : Complex) (hb : 0 < b.re)
    (U V : Real → Nat → Complex)
    (hU : ∀ h : Real, 0 < h → ∀ n : Nat, U h n = Complex.exp (-(h:Complex)*b)^n)
    (hV : ∀ h : Real, 0 < h → ∀ n : Nat, V h n =
      Complex.exp (-(h:Complex)*a)*Complex.exp (-(h:Complex)*b)^n)
    (hlim : Tendsto (fun h => ∑' n : Nat, (U h n-V h n))
      (nhdsWithin 0 (Ioi 0)) (nhds m)) : b*m = a := by
  have hb0 : b ≠ 0 := by intro h; rw [h] at hb; simp at hb
  have hnorm (h : Real) (hh : 0 < h) : ‖Complex.exp (-(h:Complex)*b)‖ < 1 := by
    rw [Complex.norm_exp,Real.exp_lt_one_iff]
    have he : (-(h:Complex)*b).re = -h*b.re := by simp [Complex.mul_re]
    rw [he]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hh) hb
  have hs (c : Complex) :
      Tendsto (fun h : Real => (1-Complex.exp (-(h:Complex)*c))/(h:Complex))
        (nhdsWithin 0 (Ioi 0)) (nhds c) := by
    have hsmall : ∀ᶠ h : Real in nhdsWithin 0 (Ioi 0), ‖-(h:Complex)*c‖ ≤ 1 := by
      have hc : Continuous (fun h : Real => ‖-(h:Complex)*c‖) := by fun_prop
      have ht : Tendsto (fun h : Real => ‖-(h:Complex)*c‖)
          (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
        simpa using (hc.continuousAt (x:=0)).continuousWithinAt.tendsto (s:=Ioi (0:Real))
      exact (ht.eventually (gt_mem_nhds (show (0:Real) < 1 by norm_num))).mono (fun _ h => le_of_lt h)
    have hbound : ∀ᶠ h : Real in nhdsWithin 0 (Ioi 0),
        ‖(1-Complex.exp (-(h:Complex)*c))/(h:Complex)-c‖ ≤ h*‖c‖^2 := by
      filter_upwards [self_mem_nhdsWithin,hsmall] with h hh hs
      have hp : 0 < h := hh
      have h0 : (h:Complex) ≠ 0 := by exact_mod_cast hp.ne'
      have he : (1-Complex.exp (-(h:Complex)*c))/(h:Complex)-c =
          -(Complex.exp (-(h:Complex)*c)-1- (-(h:Complex)*c))/(h:Complex) := by field_simp; ring
      rw [he,norm_div,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp]
      apply (div_le_iff₀ hp).mpr
      have hh := Complex.norm_exp_sub_one_sub_id_le hs
      rw [norm_mul,norm_neg,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hh
      rw [show h*‖c‖^2*h = (h*‖c‖)^2 by ring]
      exact hh
    have hlim : Tendsto (fun h : Real => h*‖c‖^2) (nhdsWithin 0 (Ioi 0)) (nhds 0) := by
      have h : Tendsto (fun h : Real => h) (nhdsWithin 0 (Ioi 0)) (nhds 0) := nhdsWithin_le_nhds
      simpa using h.mul tendsto_const_nhds
    exact tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound hlim)
  have hrat : Tendsto (fun h : Real => (1-Complex.exp (-(h:Complex)*a))/
        (1-Complex.exp (-(h:Complex)*b))) (nhdsWithin 0 (Ioi 0)) (nhds (a/b)) := by
    refine ((hs a).div (hs b) hb0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have h0 : (h:Complex) ≠ 0 := by exact_mod_cast (ne_of_gt (show 0 < h from hh))
    have hd : 1-Complex.exp (-(h:Complex)*b) ≠ 0 := by
      intro hz
      have h := hnorm h hh
      rw [← sub_eq_zero.mp hz,norm_one] at h
      exact (lt_irrefl _ h)
    change ((1-Complex.exp (-(h:Complex)*a))/(h:Complex))/((1-Complex.exp (-(h:Complex)*b))/(h:Complex)) = _
    field_simp
  have hsum (h : Real) (hh : 0 < h) :
      (∑' n : Nat, (U h n-V h n)) =
        (1-Complex.exp (-(h:Complex)*a))/(1-Complex.exp (-(h:Complex)*b)) := by
    have he : (fun n : Nat => U h n-V h n) =
        fun n : Nat => (1-Complex.exp (-(h:Complex)*a))*Complex.exp (-(h:Complex)*b)^n := by
      funext n
      rw [hU h hh n,hV h hh n]
      ring
    rw [he,tsum_mul_left,tsum_geometric_of_norm_lt_one (hnorm h hh),div_eq_mul_inv]
  have hm := tendsto_nhds_unique ((tendsto_congr' (show (fun h : Real => ∑' n : Nat, (U h n-V h n)) =ᶠ[nhdsWithin 0 (Ioi 0)]
    (fun h => (1-Complex.exp (-(h:Complex)*a))/(1-Complex.exp (-(h:Complex)*b))) from
      eventually_nhdsWithin_of_forall hsum)).mp hlim) hrat
  rw [hm,mul_div_cancel₀ _ hb0]
