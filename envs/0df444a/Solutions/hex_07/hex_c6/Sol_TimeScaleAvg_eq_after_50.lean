-- Prove2me | solution 1 for TimeScaleAvg.eq_after_50
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:20:09.389259+00:00
-- url     : https://prove2.me/submissions/be4017a1-a3da-4bc9-b89f-6a2d074bed6a

import Definitions.hex_e6.hex_40.Def_TimeScaleAvg_AssumptionA
import Definitions.hex_58.hex_38.Def_TimeScaleAvg_IsImplicitHessianSolution
import Definitions.hex_34.hex_b2.Def_TimeScaleAvg_yTrajDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring


open Filter Topology MeasureTheory
namespace TimeScaleAvg

/-- The display after (50) (Attouch, Boţ & Nguyen, arXiv:2208.08260v3, p.8). For a solution `x` of
(31) with `x₁ = ẋ(s₀)` and `y = x + (s/(α-1)) ẋ`, at every `s ≥ s₀`,
`ẋ(s) = ((α-1)/s^α) ∫_{s₀}^{s} u^{α-1} ẏ(u) du + (s₀^α/s^α) x₁`.

**Formalization Note.** `ẏ` is `yTrajDeriv f α x xdot`, the right-hand side of (32), which
`TimeScaleAvg.eq_32_33` shows to be the derivative of `y`. It is continuous on `[s₀, +∞[` under (A),
so the integral has its real value. -/
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} (hf : AssumptionA f) {α s₀ : ℝ} (hs₀ : 0 < s₀) (hα : 1 < α)
    {x xdot xddot : ℝ → H} (hx : IsImplicitHessianSolution f α s₀ x xdot xddot) :
    ∀ s ∈ Set.Ici s₀,
      xdot s = ((α - 1) / s ^ α) • (∫ u in s₀..s, u ^ (α - 1) • yTrajDeriv f α x xdot u) +
        (s₀ ^ α / s ^ α) • xdot s₀ := by
  classical
  intro s hs
  let I := Set.Icc s₀ s
  let F (u : ℝ) := u ^ α • xdot u
  let W (u : ℝ) := (α-1) • (u ^ (α-1) • yTrajDeriv f α x xdot u)
  have hαne : α-1 ≠ 0 := by linarith
  have hp (p : ℝ) : ContinuousOn (fun u : ℝ => u ^ p) I := by
    apply continuousOn_id.rpow_const
    intro u hu
    exact Or.inl (ne_of_gt (hs₀.trans_le hu.1))
  have hxc : ContinuousOn x I := fun u hu =>
    (hx u hu.1).1.continuousWithinAt.mono (fun _ hz => hz.1)
  have hdc : ContinuousOn xdot I := fun u hu =>
    (hx u hu.1).2.1.continuousWithinAt.mono (fun _ hz => hz.1)
  have hy : ContinuousOn (yTraj α x xdot) I := by
    exact hxc.add ((continuousOn_id.div_const _).smul hdc)
  have hybdd : Bornology.IsBounded (yTraj α x xdot '' I) :=
    (isCompact_Icc.image_of_continuousOn hy).isBounded
  obtain ⟨L,hL⟩ := hf.lipschitzOn_gradient _ hybdd
  have hgrad : ContinuousOn (fun u => gradient f (yTraj α x xdot u)) I :=
    hL.continuousOn.comp hy (fun u hu => ⟨u,hu,rfl⟩)
  have hW : ContinuousOn W I := by
    unfold W yTrajDeriv
    exact continuousOn_const.smul ((hp _).smul (((continuousOn_id.div_const _).smul hgrad).neg))
  have hF : ContinuousOn F I := (hp _).smul hdc
  have hderiv (u : ℝ) (hu : u ∈ Set.Ioo s₀ s) :
      HasDerivWithinAt F (W u) (Set.Ioi u) u := by
    have hu0 : 0 < u := hs₀.trans hu.1
    have hpow : u ^ α = u ^ (α-1) * u := by
      calc
        u ^ α = u ^ (α-1+1 : ℝ) := by congr 1 <;> ring
        _ = u ^ (α-1) * u ^ (1 : ℝ) := Real.rpow_add hu0 _ _
        _ = _ := by rw [Real.rpow_one]
    have h₁ : u ^ α * (α/u) = α * u ^ (α-1) := by
      rw [hpow]
      field_simp [hu0.ne'] <;> ring
    have h₂ : (α-1) * (u ^ (α-1) * (u/(α-1))) = u ^ α := by
      rw [hpow]
      field_simp [hαne] <;> ring
    have ht : HasDerivWithinAt xdot (xddot u) (Set.Ioi u) u :=
      (hx u hu.1.le).2.1.mono (fun v hv => hu.1.le.trans (show u < v from hv).le)
    have hd := (Real.hasDerivAt_rpow_const (x := u) (p := α) (Or.inl hu0.ne')).hasDerivWithinAt.smul ht
    have he : u ^ α • xddot u + (α * u ^ (α-1)) • xdot u = W u := by
      rw [← h₁, ← smul_smul, ← smul_add]
      have hEq := (hx u hu.1.le).2.2
      rw [eq_neg_iff_add_eq_zero.mpr hEq]
      simp only [W,yTrajDeriv,yTraj,smul_neg,smul_smul,h₂]
    exact he ▸ hd
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs hF hderiv
    (hW.intervalIntegrable_of_Icc hs)
  change (∫ u in s₀..s, (α-1) • (u ^ (α-1) • yTrajDeriv f α x xdot u))
    = s ^ α • xdot s - s₀ ^ α • xdot s₀ at hFTC
  rw [intervalIntegral.integral_smul] at hFTC
  have hg := eq_sub_iff_add_eq.mp hFTC
  have hspos : 0 < s ^ α := Real.rpow_pos_of_pos (hs₀.trans_le hs) _
  calc
    xdot s = (s ^ α)⁻¹ • (s ^ α • xdot s) := by rw [smul_smul, inv_mul_cancel₀ hspos.ne', one_smul]
    _ = _ := by
      rw [← hg,smul_add,smul_smul,smul_smul]
      simp only [div_eq_mul_inv, mul_comm]


end TimeScaleAvg
