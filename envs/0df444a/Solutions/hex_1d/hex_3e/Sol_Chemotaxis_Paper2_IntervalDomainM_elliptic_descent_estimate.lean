-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.elliptic_descent_estimate
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:17:27.814481+00:00
-- url     : https://prove2.me/submissions/b472ea36-6975-49d7-91bf-df3d9c06f87a

import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Theorems.hex_48.hex_de.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_multiplier_ibp_identity_eta

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
lemma Theta_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Theta_beta beta := by
  exact (Theta_beta_pos_of_nonneg hbeta).le
lemma Psi_beta_eq_beta_mul_Theta_beta {beta : ℝ} (hbeta : 0 < beta) :
    Psi_beta beta = beta * Theta_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  unfold Psi_beta Theta_beta
  rw [Real.div_rpow hbeta.le hden_pos.le]
  rw [show 1 + beta = beta + 1 by ring]
  rw [Real.rpow_add_one hbeta.ne' beta]
  have hden_nonneg : 0 ≤ beta + 1 := by linarith
  rw [Real.rpow_neg hden_nonneg]
  field_simp [ne_of_gt (Real.rpow_pos_of_pos (by linarith : 0 < beta + 1) (beta + 1))]
/-- Direct scalar form of Paper2 Lemma 2.5, without going through the
theorem-shaped `Prop` wrapper. -/
theorem Lemma_2_5_direct
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    beta * v / (1 + v) ^ (1 + beta) ≤ Psi_beta beta := by
  have hden_pos : 0 < 1 + beta := by linarith
  have hvden_pos : 0 < 1 + v := by linarith
  have hweights : 1 / (1 + beta) + beta / (1 + beta) = 1 := by
    field_simp [ne_of_gt hden_pos]
  have hgm :=
    Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ 1 / (1 + beta) by positivity)
      (show 0 ≤ beta / (1 + beta) by positivity)
      (mul_nonneg hbeta.le hv.le)
      (show 0 ≤ (1 : ℝ) by norm_num)
      hweights
      (p₁ := beta * v) (p₂ := 1)
  have hgm' :
      (beta * v) ^ (1 / (1 + beta)) ≤ beta * (1 + v) / (1 + beta) := by
    calc
      (beta * v) ^ (1 / (1 + beta))
          ≤ beta / (beta + 1) + (beta + 1)⁻¹ * (beta * v) := by
            simpa [Real.one_rpow, one_div, add_comm] using hgm
      _ = beta * (1 + v) / (1 + beta) := by
            field_simp [ne_of_gt hden_pos]
            ring
  have hpow :=
    Real.rpow_le_rpow
      (Real.rpow_nonneg (mul_nonneg hbeta.le hv.le) _)
      hgm' (show 0 ≤ 1 + beta by linarith)
  have hleft_eq :
      ((beta * v) ^ (1 / (1 + beta))) ^ (1 + beta) = beta * v := by
    rw [← Real.rpow_mul (mul_nonneg hbeta.le hv.le)]
    have hprod : 1 / (1 + beta) * (1 + beta) = 1 := by
      field_simp [ne_of_gt hden_pos]
    rw [hprod, Real.rpow_one]
  have hrhs_eq :
      (beta * (1 + v) / (1 + beta)) ^ (1 + beta) =
        Psi_beta beta * (1 + v) ^ (1 + beta) := by
    have hbase : beta * (1 + v) / (1 + beta) = (beta / (1 + beta)) * (1 + v) := by
      ring
    rw [hbase]
    rw [Real.mul_rpow (div_nonneg hbeta.le hden_pos.le) hvden_pos.le]
    rfl
  have hmain : beta * v ≤ Psi_beta beta * (1 + v) ^ (1 + beta) := by
    rw [hleft_eq, hrhs_eq] at hpow
    exact hpow
  have hden_rpow_pos : 0 < (1 + v) ^ (1 + beta) :=
    Real.rpow_pos_of_pos hvden_pos _
  exact (div_le_iff₀ hden_rpow_pos).mpr hmain
/-- Normalized `Theta_beta` form of Paper2 Lemma 2.5.  This is the same sharp
bound after dividing the Lemma 2.5 expression by the positive parameter
`beta`. -/
theorem Lemma_2_5_normalized_Theta_bound
    {beta v : ℝ} (hbeta : 0 < beta) (hv : 0 < v) :
    v / (1 + v) ^ (1 + beta) ≤ Theta_beta beta := by
  have h :=
    Chemotaxis.Paper2.Lemma_2_5_direct (beta := beta) (v := v) hbeta hv
  rw [Psi_beta_eq_beta_mul_Theta_beta hbeta] at h
  have hmul :
      beta * (v / (1 + v) ^ (1 + beta)) ≤
        beta * Theta_beta beta := by
    simpa [mul_div_assoc] using h
  exact le_of_mul_le_mul_left hmul hbeta
end
end Chemotaxis.Paper2
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.IntervalFullKernelRegularity
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem elliptic_multiplier_ibp_identity
    {p : CM2Params} {T t r : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    let U := intervalDomainLift (u t)
    let V := intervalDomainLift (v t)
    let Signed := ∫ x in (0 : ℝ)..1,
      U x ^ (r - 1) * deriv U x * deriv V x * (1 + V x) ^ (-p.β)
    p.β * descentVGradient r (p.β + 1) u v t =
      r * Signed +
        p.μ * (∫ x in (0 : ℝ)..1,
          U x ^ r * V x * (1 + V x) ^ (-p.β)) -
        p.ν * (∫ x in (0 : ℝ)..1,
          U x ^ (r + p.γ) * (1 + V x) ^ (-p.β)) := by
  exact elliptic_multiplier_ibp_identity_eta hsol ht0 htT
theorem descentVGradient_intervalIntegrable
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ r *
        |deriv (intervalDomainLift (v t)) x| ^ 2 *
        (1 + intervalDomainLift (v t) x) ^ (-eta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU := solution_lift_continuousOn_Icc hsol ht
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((hU.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
    (hdV.abs.pow 2)).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx]))))
theorem descentMixed_intervalIntegrable
    {p : CM2Params} {T t r beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ (r - 1) *
        |deriv (intervalDomainLift (u t)) x| *
        |deriv (intervalDomainLift (v t)) x| *
        (1 + intervalDomainLift (v t) x) ^ (-beta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hU := hU2.continuousOn
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdU := (deriv_lift_contDiffOn_one_Icc hU2
    (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
    (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((((hU.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hdU.abs).mul hdV.abs).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx])))))
theorem theta_sub_one_bound
    {eta V : ℝ} (heta : 1 ≤ eta) (hV : 0 ≤ V) :
    V * (1 + V) ^ (-eta) ≤ Theta_beta (eta - 1) := by
  have hbase : 0 < 1 + V := by linarith
  rw [Real.rpow_neg hbase.le]
  change V / (1 + V) ^ eta ≤ Theta_beta (eta - 1)
  have hb : 0 ≤ eta - 1 := by linarith
  rcases lt_or_eq_of_le hb with hbpos | hbzero
  · by_cases hV0 : V = 0
    · subst V
      simp [Theta_beta_nonneg hb]
    · have hVpos : 0 < V := lt_of_le_of_ne hV (Ne.symm hV0)
      simpa [show 1 + (eta - 1) = eta by ring] using
        Lemma_2_5_normalized_Theta_bound hbpos hVpos
  · have heta : eta = 1 := by linarith
    rw [heta, show (1 : ℝ) - 1 = 0 by ring, Theta_beta_zero, Real.rpow_one]
    exact (div_le_one hbase).2 (by linarith)
theorem theta_beta_sub_one_bound
    {p : CM2Params} (hbeta : 1 ≤ p.β) {V : ℝ} (hV : 0 ≤ V) :
    V * (1 + V) ^ (-p.β) ≤ Theta_beta (p.β - 1) :=
  theta_sub_one_bound hbeta hV
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem solution
    {p : CM2Params} {T t r : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hbeta : 1 ≤ p.β) (hr : 0 < r) :
    descentVGradient r (2 * p.β) u v t ≤
      (r / p.β) * descentMixed r p.β u v t +
        (p.μ * Theta_beta (p.β - 1) / p.β) *
          (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ r) := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hβpos : 0 < p.β := lt_of_lt_of_le zero_lt_one hbeta
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  have hIleJ : descentVGradient r (2 * p.β) u v t ≤
      descentVGradient r (p.β + 1) u v t := by
    unfold descentVGradient
    apply intervalIntegral.integral_mono_on (by norm_num)
      (descentVGradient_intervalIntegrable hsol ht0 htT)
      (descentVGradient_intervalIntegrable hsol ht0 htT)
    intro x hx
    have hbase : 1 ≤ 1 + V x := by linarith [hVnonneg x hx]
    have hexp : -(2 * p.β) ≤ -(p.β + 1) := by linarith
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hbase hexp)
      (mul_nonneg (Real.rpow_nonneg (hUpos x hx).le r) (sq_nonneg _))
  let Signed := ∫ x in (0 : ℝ)..1,
    U x ^ (r - 1) * deriv U x * deriv V x * (1 + V x) ^ (-p.β)
  let A := ∫ x in (0 : ℝ)..1,
    U x ^ r * V x * (1 + V x) ^ (-p.β)
  let B := ∫ x in (0 : ℝ)..1,
    U x ^ (r + p.γ) * (1 + V x) ^ (-p.β)
  have hid := elliptic_multiplier_ibp_identity
    (p := p) (T := T) (t := t) (r := r) (u := u) (v := v) hsol ht0 htT
  change p.β * descentVGradient r (p.β + 1) u v t =
    r * Signed + p.μ * A - p.ν * B at hid
  have hBnonneg : 0 ≤ B := by
    dsimp [B]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      mul_nonneg (Real.rpow_nonneg (hUpos x hx).le (r + p.γ))
        (Real.rpow_nonneg (by linarith [hVnonneg x hx]) _))
  have hSigned : Signed ≤ descentMixed r p.β u v t := by
    dsimp [Signed, descentMixed]
    have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
    have hV2 := (hsol.regularity.2.2.2.2.1 t ht).2.1
    have hdU := (deriv_lift_contDiffOn_one_Icc hU2
      (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
      (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
    have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
    have hSignedInt : IntervalIntegrable (fun x =>
        U x ^ (r - 1) * deriv U x * deriv V x * (1 + V x) ^ (-p.β))
        volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      have hbase : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.add hV2.continuousOn
      exact ((((hU2.continuousOn.rpow_const
          (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hdU).mul hdV).mul
        (hbase.rpow_const (fun x hx => Or.inl
          (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx])))))
    apply intervalIntegral.integral_mono_on (by norm_num)
      hSignedInt
      (descentMixed_intervalIntegrable hsol ht0 htT)
    intro x hx
    have hw : 0 ≤ U x ^ (r - 1) * (1 + V x) ^ (-p.β) :=
      mul_nonneg (Real.rpow_nonneg (hUpos x hx).le _)
        (Real.rpow_nonneg (by linarith [hVnonneg x hx]) _)
    have hprod : deriv U x * deriv V x ≤
        |deriv U x| * |deriv V x| := by
      rw [← abs_mul]
      exact le_abs_self _
    nlinarith [mul_le_mul_of_nonneg_left hprod hw]
  have hA : A ≤ Theta_beta (p.β - 1) *
      (∫ x in (0 : ℝ)..1, U x ^ r) := by
    dsimp [A]
    have hUint : IntervalIntegrable (fun x => U x ^ r) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (solution_lift_continuousOn_Icc hsol ht).rpow_const
        (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
    have hleft : IntervalIntegrable
        (fun x => U x ^ r * V x * (1 + V x) ^ (-p.β)) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      have hVcont := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
      have hbase : ContinuousOn (fun x => 1 + V x) (Set.Icc (0 : ℝ) 1) :=
        continuousOn_const.add hVcont
      have hbasepow : ContinuousOn (fun x => (1 + V x) ^ (-p.β))
          (Set.Icc (0 : ℝ) 1) :=
        hbase.rpow_const (fun x hx => Or.inl
          (ne_of_gt (show 0 < 1 + V x by linarith [hVnonneg x hx])))
      exact (((solution_lift_continuousOn_Icc hsol ht).rpow_const
        (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hVcont).mul hbasepow
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, Theta_beta (p.β - 1) * U x ^ r :=
        intervalIntegral.integral_mono_on (by norm_num) hleft
          (hUint.const_mul _) (fun x hx => by
            have hpow : 0 ≤ U x ^ r := Real.rpow_nonneg (hUpos x hx).le _
            have hv := theta_beta_sub_one_bound hbeta (hVnonneg x hx)
            calc
              U x ^ r * V x * (1 + V x) ^ (-p.β) =
                  U x ^ r * (V x * (1 + V x) ^ (-p.β)) := by ring
              _ ≤ U x ^ r * Theta_beta (p.β - 1) :=
                mul_le_mul_of_nonneg_left hv hpow
              _ = Theta_beta (p.β - 1) * U x ^ r := by ring)
      _ = _ := by rw [intervalIntegral.integral_const_mul]
  have hJ : descentVGradient r (p.β + 1) u v t ≤
      (r / p.β) * descentMixed r p.β u v t +
        (p.μ * Theta_beta (p.β - 1) / p.β) *
          (∫ x in (0 : ℝ)..1, U x ^ r) := by
    apply le_of_mul_le_mul_right ?_ hβpos
    calc
      descentVGradient r (p.β + 1) u v t * p.β =
          p.β * descentVGradient r (p.β + 1) u v t := by ring
      _ = r * Signed + p.μ * A - p.ν * B := hid
      _ ≤ r * descentMixed r p.β u v t +
          p.μ * (Theta_beta (p.β - 1) *
            (∫ x in (0 : ℝ)..1, U x ^ r)) := by
        have hr0 := hr.le
        have hmu := p.hμ.le
        have hnuB : 0 ≤ p.ν * B := mul_nonneg p.hν.le hBnonneg
        nlinarith [mul_le_mul_of_nonneg_left hSigned hr0,
          mul_le_mul_of_nonneg_left hA hmu]
      _ = ((r / p.β) * descentMixed r p.β u v t +
          (p.μ * Theta_beta (p.β - 1) / p.β) *
            (∫ x in (0 : ℝ)..1, U x ^ r)) * p.β := by
        field_simp [ne_of_gt hβpos]
  simpa [U] using hIleJ.trans hJ
