-- Prove2me | solution 1 for RelSmoothFOM.PrimalGrad.monotonicity
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T00:56:33.598699+00:00
-- url     : https://prove2.me/submissions/1b00dee0-3f89-458f-821f-69153d30fd58

import Mathlib
import Definitions.hex_98.hex_62.Def_RelSmoothFOM_PrimalGrad_Setting
import Theorems.hex_ed.hex_da.Thm_RelSmoothFOM_PrimalGrad_theorem_3_1

open Filter Topology
open RelSmoothFOM.PrimalGrad

namespace P2MMonotonicity

-- The one-dimensional segment argument follows the accepted public proof
-- of RelSmoothFOM.PrimalGrad.theorem_3_1, submission
-- 34032d8e-808a-4eca-b75a-19d3ee69d070 (Apache-2.0).
lemma gradient_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (g : E → ℝ) (hg : ConvexOn ℝ Q g)
    {a b : E} (ha : a ∈ Q) (hb : b ∈ Q)
    (hd : DifferentiableAt ℝ g a) :
    g a + fderiv ℝ g a (b - a) ≤ g b := by
  have h1 : HasDerivAt (fun τ : ℝ => a + τ • (b - a)) (b - a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (b - a)).const_add a
  have h2 : HasFDerivAt g (fderiv ℝ g a) (a + (0 : ℝ) • (b - a)) := by
    simpa using hd.hasFDerivAt
  have hderiv := h2.comp_hasDerivAt (0 : ℝ) h1
  have tend := hderiv.tendsto_slope_zero_right
  have hle : fderiv ℝ g a (b - a) ≤ g b - g a := by
    refine le_of_tendsto tend ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with τ hτ
    have hc := hg.2 ha hb (by linarith [hτ.2] : 0 ≤ 1 - τ) hτ.1.le (by ring)
    have he : (1 - τ) • a + τ • b = a + τ • (b - a) := by module
    rw [he] at hc
    simp only [Function.comp, zero_add, zero_smul, add_zero, smul_eq_mul] at hc ⊢
    rw [inv_mul_le_iff₀ hτ.1]
    nlinarith
  linarith

end P2MMonotonicity

theorem solution
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (Q : Set E) (hQ : Convex ℝ Q)
    (f h : E → ℝ) (hfd : ∀ x ∈ Q, DifferentiableAt ℝ f x) (hfc : ConvexOn ℝ Q f)
    (hhd : ∀ x ∈ Q, DifferentiableAt ℝ h x) (hhc : ConvexOn ℝ Q h)
    (L : ℝ) (hL : 0 < L) (hsm : IsRelSmooth Q f h L)
    (x : ℕ → E) (hrun : IsPrimalGradientRun Q f h L x) :
    ∀ i : ℕ, f (x (i + 1)) ≤ f (x i) := by
  have hsc : IsRelStronglyConvex Q f h 0 := by
    intro a ha b hb
    have haQ : a ∈ Q := intrinsicInterior_subset ha
    have hbQ : b ∈ Q := intrinsicInterior_subset hb
    simpa only [zero_mul, add_zero] using
      P2MMonotonicity.gradient_lower_bound Q f hfc haQ hbQ (hfd a haQ)
  exact (RelSmoothFOM.PrimalGrad.theorem_3_1 Q hQ f h hfd hfc hhd hhc
    L 0 hL (le_refl 0) hL hsm hsc x hrun).1
