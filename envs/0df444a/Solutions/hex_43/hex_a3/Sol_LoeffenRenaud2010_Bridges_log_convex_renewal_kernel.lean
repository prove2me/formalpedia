-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.log_convex_renewal_kernel
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T08:48:44.971393+00:00
-- url     : https://prove2.me/submissions/461ffdf4-2dce-49ad-bc95-86c3f31c7e7c

import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith

open Set
set_option autoImplicit false

theorem solution (f : ℝ → ℝ) (q c : ℝ) (hq : 0 ≤ q) (hc : 0 < c)
    (hf : LoeffenRenaud2010.LogConvex f) :
    LoeffenRenaud2010.LogConvex (fun x => (q + f x) / c) := by
  rcases hf with hz | ⟨hp,hf⟩
  · rcases hq.eq_or_lt with hq | hq
    · exact Or.inl (fun x hx => by change (q + f x)/c = 0; rw [← hq, hz x hx, add_zero, zero_div])
    · right
      refine ⟨fun x hx => by change 0 < (q + f x)/c; rw [hz x hx,add_zero]; exact div_pos hq hc, ?_⟩
      exact (convexOn_const (Real.log (q/c)) (convex_Ioi (0 : ℝ))).congr
        (fun x hx => by change _ = Real.log ((q + f x)/c); rw [hz x hx,add_zero])
  · let G (t : ℝ) := Real.log (q + Real.exp t)
    have hGpos (t : ℝ) : 0 < q + Real.exp t := add_pos_of_nonneg_of_pos hq (Real.exp_pos t)
    have hGd (t : ℝ) : HasDerivAt G (Real.exp t / (q + Real.exp t)) t := by
      exact ((Real.hasDerivAt_exp t).const_add q).log (hGpos t).ne'
    have hGmono : Monotone G := by
      intro a b hab
      exact Real.strictMonoOn_log.monotoneOn (hGpos a) (hGpos b)
        (add_le_add_right (Real.exp_le_exp.mpr hab) q)
    have hv : ConvexOn ℝ univ G := by
      apply Monotone.convexOn_univ_of_deriv (fun t => (hGd t).differentiableAt)
      intro a b hab
      rw [(hGd a).deriv, (hGd b).deriv]
      apply (div_le_div_iff₀ (hGpos a) (hGpos b)).2
      have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hab) hq
      nlinarith
    right
    refine ⟨fun x hx => div_pos (add_pos_of_nonneg_of_pos hq (hp x hx)) hc, ?_⟩
    have hh : ConvexOn ℝ (Ioi 0) (G ∘ (fun x => Real.log (f x))) := by
      refine ⟨hf.1, ?_⟩
      intro x hx y hy a b ha hb hab
      exact (hGmono (hf.2 hx hy ha hb hab)).trans
        (hv.2 (mem_univ _) (mem_univ _) ha hb hab)
    apply (hh.add_const (-Real.log c)).congr
    intro x hx
    change Real.log (q + Real.exp (Real.log (f x))) + -Real.log c = Real.log ((q + f x)/c)
    rw [Real.exp_log (hp x hx)]
    rw [Real.log_div (add_pos_of_nonneg_of_pos hq (hp x hx)).ne' hc.ne', sub_eq_add_neg]
