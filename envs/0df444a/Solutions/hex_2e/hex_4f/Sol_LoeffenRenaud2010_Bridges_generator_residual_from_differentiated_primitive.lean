-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.generator_residual_from_differentiated_primitive
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:53:58.724317+00:00
-- url     : https://prove2.me/submissions/39191cb6-7dee-4caf-bbb9-6ef2c92eabde

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic.Linarith

open Set Filter
open scoped Topology
set_option autoImplicit false

theorem solution (I W JI JW : ℝ → ℝ) (σ c q x : ℝ)
    (hx : 0 < x)
    (hI : ∀ y > 0, HasDerivAt I (W y) y)
    (hW : DifferentiableAt ℝ W x)
    (hRes : ∀ y > 0, σ^2/2*deriv W y+c*W y+JI y-q*I y=1)
    (hJR : HasDerivWithinAt JI (JW x) (Ioi x) x)
    (hJ : σ ≠ 0 → HasDerivAt JI (JW x) x) :
    σ^2/2*iteratedDeriv 2 W x+c*deriv W x+JW x-q*W x=0 := by
  by_cases hσ : σ = 0
  · let F := fun y => c*W y+JI y-q*I y
    have H : HasDerivWithinAt F (c*deriv W x+JW x-q*W x) (Ioi x) x :=
      (((hW.hasDerivAt.const_mul c).hasDerivWithinAt).add hJR).sub
        (((hI x hx).const_mul q).hasDerivWithinAt)
    have hF (y : ℝ) (hy : 0 < y) : F y = 1 := by
      simpa only [F,hσ,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,zero_mul,zero_add] using hRes y hy
    have hc : HasDerivWithinAt F 0 (Ioi x) x := by
      apply (hasDerivWithinAt_const x (Ioi x) (1 : ℝ)).congr
      · exact fun y hy => hF y (hx.trans hy)
      · exact hF x hx
    have he := (H.derivWithin (uniqueDiffWithinAt_Ioi x)).symm.trans
      (hc.derivWithin (uniqueDiffWithinAt_Ioi x))
    simpa only [hσ,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_div,zero_mul,zero_add] using he
  · let a := σ^2/2
    have ha : a ≠ 0 := (div_pos (sq_pos_of_ne_zero hσ) (by norm_num)).ne'
    let F := fun y => (1+q*I y-c*W y-JI y)/a
    have hD (y : ℝ) (hy : 0 < y) : deriv W y = F y := by
      apply (eq_div_iff ha).2
      have hh := hRes y hy
      change a*deriv W y+c*W y+JI y-q*I y=1 at hh
      linarith
    have H : HasDerivAt F ((q*W x-c*deriv W x-JW x)/a) x :=
      ((((hI x hx).const_mul q).const_add (1 : ℝ)).sub (hW.hasDerivAt.const_mul c)
        |>.sub (hJ hσ)).div_const a
    have HF : HasDerivAt (deriv W) ((q*W x-c*deriv W x-JW x)/a) x := by
      apply H.congr_of_eventuallyEq
      filter_upwards [Ioi_mem_nhds hx] with y hy
      exact hD y hy
    rw [show (2 : ℕ) = 1+1 from rfl,iteratedDeriv_succ,iteratedDeriv_one,HF.deriv]
    change a*((q*W x-c*deriv W x-JW x)/a)+c*deriv W x+JW x-q*W x=0
    field_simp [ha] <;> ring
