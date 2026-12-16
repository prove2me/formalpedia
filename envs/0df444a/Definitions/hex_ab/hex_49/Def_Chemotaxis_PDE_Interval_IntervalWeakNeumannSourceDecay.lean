-- Prove2me | Definitions.hex_ab.hex_49.Def_Chemotaxis_PDE_Interval_IntervalWeakNeumannSourceDecay
-- name    : Chemotaxis_PDE_Interval_IntervalWeakNeumannSourceDecay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:14:49.760157+00:00
-- url     : https://prove2.me/theorems/ab49dad5-86fe-520d-8b3d-69f77d757b09
-- title:
--   Weak Neumann Second Derivatives and Cosine Coefficient Decay
-- statement:
--   A weak Neumann second derivative datum for $f$ on $[0,1]$ consists of an integrable function $q$ with a finite $L^1$ bound and the cosine integration by parts identities
--   $$
--   \int_0^1 q(x)\cos(k\pi x)\,dx=-(k\pi)^2\int_0^1 f(x)\cos(k\pi x)\,dx\qquad(k\in\mathbb N_0).
--   $$
--   A $C^2$ representative on the closed interval whose first derivative tends to zero from the interior at both endpoints supplies this datum with $q=f''$. This construction applies to $g=\nu u^\gamma$ when $g$ has the same regularity and endpoint data. A further construction obtains these data for the power source from a strictly positive profile represented by its cosine series with eigenvalue-weighted summable coefficients. As auxiliary facts, the cosine moments of $q$ admit a common nonnegative bound, and each normalized coefficient $\widehat f_k$ with $k\ne0$ is twice the corresponding unscaled cosine moment. The resulting decay estimate is
--   $$
--   \exists C\ge0\quad\forall k\in\mathbb N_0\quad k\ge1\ \Longrightarrow\ |\widehat f_k|\le\frac{C}{(k\pi)^2}.
--   $$
--
--   The datum isolates the integrability and weak Neumann identities needed to obtain quadratic decay of the nonzero source modes.
-- source:
--   Chemotaxis/PDE/Interval/IntervalWeakNeumannSourceDecay.lean, lines 40-341, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_85.hex_a5.Def_Chemotaxis_PDE_Interval_IntervalDuhamelClosedC2
import Definitions.hex_f3.hex_06.Def_Chemotaxis_PDE_Interval_IntervalEllipticCharacterization
import Mathlib.Analysis.Asymptotics.Defs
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
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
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

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open MeasureTheory intervalIntegral
open scoped Topology NNReal
namespace Chemotaxis.PDE.IntervalMildSourceDecayEstimates
open Chemotaxis.HeatKernelGradientEstimates
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.IntervalDuhamelClosedC2
open Chemotaxis.CosineSpectrum (cosineMode)
open Chemotaxis.IntervalDomain (intervalDomainLift intervalDomainPoint)
open Asymptotics
noncomputable section
/-- A lightweight weak `H²_N` certificate on `[0,1]`.

The field `weak_cosine_laplacian` is the Neumann cosine weak-IBP identity.  The
`second_abs_integral_bound` field is the `L¹` control implied by an `L²` weak
second derivative on the finite interval. -/
structure IntervalWeakH2Neumann (f : ℝ → ℝ) where
  secondDeriv : ℝ → ℝ
  second_intervalIntegrable : IntervalIntegrable secondDeriv volume (0 : ℝ) 1
  second_abs_integral_bound :
    ∃ B : ℝ, 0 ≤ B ∧ ∫ x in (0 : ℝ)..1, |secondDeriv x| ≤ B
  weak_cosine_laplacian : ∀ k : ℕ,
    (∫ x in (0 : ℝ)..1,
        Real.cos ((k : ℝ) * Real.pi * x) * secondDeriv x) =
      -((k : ℝ) * Real.pi) ^ 2 *
        ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) * f x
/-- Build the weak `H²_N` certificate from a closed-interval `C²` representative
with homogeneous Neumann endpoint data.

This packages the existing cosine eigenfunction integration-by-parts theorem:
the weak second derivative is the classical `deriv (deriv g)`, its `L¹` bound is
the absolute integral itself, and the weak cosine Laplacian identity is
`intervalCosineLaplacianCoeff_eq_of_contDiffOn`. -/
noncomputable def intervalWeakH2Neumann_of_contDiffOn
    {g : ℝ → ℝ}
    (hgC2 : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1))
    (htend0 : Filter.Tendsto (deriv g) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (htend1 : Filter.Tendsto (deriv g) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hbc0 : deriv g 0 = 0) (hbc1 : deriv g 1 = 0) :
    IntervalWeakH2Neumann g where
  secondDeriv := deriv (deriv g)
  second_intervalIntegrable :=
    intervalIntegrable_deriv_deriv_of_contDiffOn_two hgC2
  second_abs_integral_bound := by
    refine ⟨∫ x in (0 : ℝ)..1, |deriv (deriv g) x|, ?_, le_rfl⟩
    exact intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
      (fun x _hx => abs_nonneg _)
  weak_cosine_laplacian := by
    intro k
    exact intervalCosineLaplacianCoeff_eq_of_contDiffOn k hgC2 htend0 htend1 hbc0 hbc1
/-- Construct `IntervalWeakH2Neumann` for the power source
`g x = ν * u x ^ γ` once the Sobolev chain-rule step has supplied closed-interval
`C²` regularity and Neumann endpoint data for this source. -/
noncomputable def powerSource_intervalWeakH2Neumann
    {ν γ : ℝ} {u : ℝ → ℝ}
    (hgC2 : ContDiffOn ℝ 2 (fun x : ℝ => ν * u x ^ γ) (Set.Icc (0 : ℝ) 1))
    (htend0 : Filter.Tendsto (deriv (fun x : ℝ => ν * u x ^ γ))
      (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0))
    (htend1 : Filter.Tendsto (deriv (fun x : ℝ => ν * u x ^ γ))
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0))
    (hbc0 : deriv (fun x : ℝ => ν * u x ^ γ) 0 = 0)
    (hbc1 : deriv (fun x : ℝ => ν * u x ^ γ) 1 = 0) :
    IntervalWeakH2Neumann (fun x : ℝ => ν * u x ^ γ) :=
  intervalWeakH2Neumann_of_contDiffOn hgC2 htend0 htend1 hbc0 hbc1
 theorem weak_laplacianCoeff_abs_le
    {f : ℝ → ℝ} (hf : IntervalWeakH2Neumann f) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k : ℕ,
      |∫ x in (0 : ℝ)..1,
          Real.cos ((k : ℝ) * Real.pi * x) * hf.secondDeriv x| ≤ B := by
  rcases hf.second_abs_integral_bound with ⟨B, hB_nonneg, hB⟩
  refine ⟨B, hB_nonneg, ?_⟩
  intro k
  have hcos_cont :
      ContinuousOn (fun x : ℝ => Real.cos ((k : ℝ) * Real.pi * x))
        (Set.uIcc (0 : ℝ) 1) := by
    fun_prop
  have hmul_int :
      IntervalIntegrable
        (fun x : ℝ => Real.cos ((k : ℝ) * Real.pi * x) * hf.secondDeriv x)
        volume (0 : ℝ) 1 :=
    hf.second_intervalIntegrable.continuousOn_mul hcos_cont
  have hmul_abs_int :
      IntervalIntegrable
        (fun x : ℝ => |Real.cos ((k : ℝ) * Real.pi * x) * hf.secondDeriv x|)
        volume (0 : ℝ) 1 := by
    simpa [Real.norm_eq_abs] using hmul_int.norm
  have hsecond_abs_int :
      IntervalIntegrable (fun x : ℝ => |hf.secondDeriv x|) volume (0 : ℝ) 1 := by
    simpa [Real.norm_eq_abs] using hf.second_intervalIntegrable.norm
  calc
    |∫ x in (0 : ℝ)..1,
        Real.cos ((k : ℝ) * Real.pi * x) * hf.secondDeriv x|
        ≤ ∫ x in (0 : ℝ)..1,
            |Real.cos ((k : ℝ) * Real.pi * x) * hf.secondDeriv x| :=
          intervalIntegral.abs_integral_le_integral_abs (by norm_num : (0 : ℝ) ≤ 1)
    _ ≤ ∫ x in (0 : ℝ)..1, |hf.secondDeriv x| := by
      refine intervalIntegral.integral_mono_on
        (by norm_num : (0 : ℝ) ≤ 1) hmul_abs_int hsecond_abs_int ?_
      intro x _hx
      rw [abs_mul]
      calc
        |Real.cos ((k : ℝ) * Real.pi * x)| * |hf.secondDeriv x|
            ≤ 1 * |hf.secondDeriv x| :=
              mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _)
                (abs_nonneg _)
        _ = |hf.secondDeriv x| := one_mul _
    _ ≤ B := hB
 theorem cosineCoeffs_eq_two_raw_integral
    {f : ℝ → ℝ} {k : ℕ} (hk : k ≠ 0) :
    cosineCoeffs f k =
      2 * ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) * f x := by
  simp only [cosineCoeffs, unitIntervalNeumannCosineCoeff, if_neg hk]
  rw [unitIntervalCosineRawCoeff]
  have hcast :
      (fun x : ℝ =>
          (Real.cos ((k : ℝ) * Real.pi * x) : ℂ) * ((f x : ℝ) : ℂ)) =
        fun x : ℝ =>
          ((Real.cos ((k : ℝ) * Real.pi * x) * f x : ℝ) : ℂ) := by
    funext x
    push_cast
    ring
  rw [hcast, intervalIntegral.integral_ofReal, Complex.ofReal_re]
/-- Weak `H²_N` coefficient decay for normalized unit-interval Neumann cosine
coefficients. -/
theorem intervalWeakH2Neumann_cosineCoeff_quadratic_decay
    {f : ℝ → ℝ} (hf : IntervalWeakH2Neumann f) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : ℕ, 1 ≤ k →
      |cosineCoeffs f k| ≤ C / ((k : ℝ) * Real.pi) ^ 2 := by
  rcases weak_laplacianCoeff_abs_le hf with ⟨B, hB_nonneg, hBcoeff⟩
  refine ⟨2 * B, by positivity, ?_⟩
  intro k hk
  have hk_ne : k ≠ 0 := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hlam_pos : 0 < ((k : ℝ) * Real.pi) ^ 2 := by positivity
  set raw : ℝ :=
    ∫ x in (0 : ℝ)..1, Real.cos ((k : ℝ) * Real.pi * x) * f x
  set lap : ℝ :=
    ∫ x in (0 : ℝ)..1,
      Real.cos ((k : ℝ) * Real.pi * x) * hf.secondDeriv x
  have hweak : lap = -((k : ℝ) * Real.pi) ^ 2 * raw := by
    simpa [lap, raw] using hf.weak_cosine_laplacian k
  have hraw : raw = -(1 / ((k : ℝ) * Real.pi) ^ 2) * lap := by
    rw [hweak]
    field_simp [ne_of_gt hlam_pos]
  have hlap_bound : |lap| ≤ B := by
    simpa [lap] using hBcoeff k
  have hraw_bound : |raw| ≤ B / ((k : ℝ) * Real.pi) ^ 2 := by
    rw [hraw, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < 1 / ((k : ℝ) * Real.pi) ^ 2)]
    calc
      1 / ((k : ℝ) * Real.pi) ^ 2 * |lap|
          ≤ 1 / ((k : ℝ) * Real.pi) ^ 2 * B :=
            mul_le_mul_of_nonneg_left hlap_bound (by positivity)
      _ = B / ((k : ℝ) * Real.pi) ^ 2 := by ring
  have hcoeff :
      cosineCoeffs f k = 2 * raw := by
    simpa [raw] using cosineCoeffs_eq_two_raw_integral (f := f) hk_ne
  rw [hcoeff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |raw| ≤ 2 * (B / ((k : ℝ) * Real.pi) ^ 2) :=
      mul_le_mul_of_nonneg_left hraw_bound (by norm_num)
    _ = 2 * B / ((k : ℝ) * Real.pi) ^ 2 := by ring
/-- Construct `IntervalWeakH2Neumann` for a source `g = ν * u ^ γ` from
eigenvalue-summable cosine coefficients of the profile `u` and strict
positivity.  Route: `cosineCoeffSeries_contDiff_two` → `ContDiffOn ℝ 2` of `u`
→ chain rule (`rpow_const_of_ne` for positivity) → `ContDiffOn ℝ 2` of `g`
→ Neumann limits from the cosine series derivatives at endpoints
→ `intervalWeakH2Neumann_of_contDiffOn`. -/
noncomputable def intervalWeakH2Neumann_of_eigenvalue_summable
    {ν γ : ℝ} (hν : 0 < ν) (hγ : 0 < γ)
    {b : ℕ → ℝ}
    (hb : Summable (fun n => unitIntervalCosineEigenvalue n * |b n|))
    {w : intervalDomainPoint → ℝ}
    (hagree : Set.EqOn (intervalDomainLift w)
        (fun x => ∑' n, b n * cosineMode n x) (Set.Icc (0 : ℝ) 1))
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift w x) :
    IntervalWeakH2Neumann (fun x : ℝ => ν * intervalDomainLift w x ^ γ) := by
  set u := intervalDomainLift w
  set cseries := fun x : ℝ => ∑' n, b n * cosineMode n x
  set g := fun x : ℝ => ν * u x ^ γ
  -- Step 1: ContDiffOn ℝ 2 g (Icc 0 1) from eigenvalue summability + chain rule.
  have hC2u : ContDiffOn ℝ 2 u (Set.Icc (0 : ℝ) 1) :=
    (Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_contDiff_two hb).contDiffOn.congr hagree
  have hC2g : ContDiffOn ℝ 2 g (Set.Icc (0 : ℝ) 1) :=
    (hC2u.rpow_const_of_ne (fun x hx => ne_of_gt (hpos x hx))).const_smul ν
      |>.congr (fun x _ => by rw [smul_eq_mul])
  -- Step 2: deriv g vanishes at endpoints by junk-value (zero-extension jump).
  have hg_out : ∀ x, x ∉ Set.Icc (0 : ℝ) 1 → g x = 0 := by
    intro x hx; simp only [g, u, intervalDomainLift, dif_neg hx,
      Real.zero_rpow hγ.ne', mul_zero]
  have hbc0 : deriv g 0 = 0 := by
    apply deriv_zero_of_not_differentiableAt; intro hdiff
    have hgp : g 0 ≠ 0 := ne_of_gt
      (mul_pos hν (Real.rpow_pos_of_pos (hpos 0 ⟨le_refl _, by norm_num⟩) _))
    exact hgp (tendsto_nhds_unique
      (hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Iio 0, self_mem_nhdsWithin, fun y hy =>
          (hg_out y (fun h => absurd h.1 (not_le.mpr hy))).symm⟩)))
  have hbc1 : deriv g 1 = 0 := by
    apply deriv_zero_of_not_differentiableAt; intro hdiff
    have hgp : g 1 ≠ 0 := ne_of_gt
      (mul_pos hν (Real.rpow_pos_of_pos (hpos 1 ⟨by norm_num, le_refl _⟩) _))
    exact hgp (tendsto_nhds_unique
      (hdiff.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_const_nhds.congr' (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioi 1, self_mem_nhdsWithin, fun y hy =>
          (hg_out y (fun h => absurd h.2 (not_le.mpr hy))).symm⟩)))
  -- Step 3: One-sided Neumann limits deriv g → 0 at endpoints.
  -- On (0,1), g = ν · cseries^γ (from hagree), so deriv g = deriv(ν · cseries^γ)
  -- eventually near each endpoint.  The cseries derivative vanishes at endpoints
  -- (cosineCoeffSeries_deriv_at_zero/_one), and cseries^{γ-1} is bounded, so
  -- deriv(ν · cseries^γ) = ν γ cseries^{γ-1} · deriv cseries → 0.
  have htend0 : Filter.Tendsto (deriv g) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) (nhds 0) := by
    -- deriv g agrees with deriv(ν * cseries^γ) on (0,1)
    have hmem : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (0:ℝ) (Set.Ioi 0) :=
      mem_nhdsWithin.mpr ⟨Set.Iio 1, isOpen_Iio, by norm_num, fun z hz => ⟨hz.2, hz.1⟩⟩
    have hevt : deriv g =ᶠ[nhdsWithin (0:ℝ) (Set.Ioi 0)]
        deriv (fun x => ν * cseries x ^ γ) := by
      filter_upwards [hmem] with y hy
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      simp only [g, hagree (Set.Ioo_subset_Icc_self hz)]
    refine Filter.Tendsto.congr' hevt.symm ?_
    -- deriv(ν * cseries^γ) is continuous near 0 and vanishes at 0
    -- because cseries is C² and deriv cseries 0 = 0
    have hC2cs : ContDiff ℝ 2 cseries :=
      Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_contDiff_two hb
    have hdcs0 : deriv cseries 0 = 0 :=
      Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_deriv_at_zero
        hb
    -- cseries(0) = u(0) > 0, so cseries is locally positive near 0
    have hcs0_pos : 0 < cseries 0 := by
      rw [← hagree (Set.left_mem_Icc.mpr (by norm_num))]
      exact hpos 0 ⟨le_refl _, by norm_num⟩
    -- There is a neighborhood of 0 where cseries > 0
    have hcs_cont : Continuous cseries := hC2cs.continuous
    have hcs_pos_near : ∀ᶠ x in nhds (0:ℝ), 0 < cseries x :=
      hcs_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hcs0_pos)
    -- On this neighborhood, ν * cseries^γ is C¹ and its derivative is
    -- ν * γ * cseries^{γ-1} * deriv cseries, which → ν * γ * cseries(0)^{γ-1} * 0 = 0
    -- The chain rule derivative ν * γ * cseries^{γ-1} * deriv cseries is continuous
    -- and vanishes at 0 (since deriv cseries 0 = 0).
    set F := fun x => ν * (deriv cseries x * γ * cseries x ^ (γ - 1))
    have hF_at : ContinuousAt F 0 := by
      simp only [F]
      have h1 : ContinuousAt (fun x => cseries x ^ (γ - 1)) 0 :=
        hcs_cont.continuousAt.rpow_const (Or.inl (ne_of_gt hcs0_pos))
      have h2 : ContinuousAt (deriv cseries) 0 :=
        (hC2cs.continuous_deriv (by norm_num)).continuousAt
      exact ((h2.mul_const γ).mul h1).const_mul ν
    have hhas : ∀ᶠ x in nhds (0:ℝ), HasDerivAt (fun z => ν * cseries z ^ γ)
        (F x) x := by
      filter_upwards [hcs_pos_near] with x hx
      have hd : HasDerivAt cseries (deriv cseries x) x :=
        (hC2cs.differentiable (by norm_num) x).hasDerivAt
      exact (hd.rpow_const (Or.inl (ne_of_gt hx))).const_mul ν
    have hderiv_eq : (fun x => deriv (fun z => ν * cseries z ^ γ) x) =ᶠ[nhds (0:ℝ)] F := by
      filter_upwards [hhas] with x hx; exact hx.deriv
    have hval : F 0 = 0 := by simp only [F]; rw [hdcs0, zero_mul, zero_mul, mul_zero]
    have htF : Filter.Tendsto F (nhds (0:ℝ)) (nhds 0) := by
      have := hF_at.tendsto; rwa [hval] at this
    exact (htF.congr' hderiv_eq.symm).mono_left nhdsWithin_le_nhds
  have htend1 : Filter.Tendsto (deriv g) (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds 0) := by
    have hmem : Set.Ioo (0:ℝ) 1 ∈ nhdsWithin (1:ℝ) (Set.Iio 1) :=
      mem_nhdsWithin.mpr ⟨Set.Ioi 0, isOpen_Ioi, by norm_num, fun z hz => ⟨hz.1, hz.2⟩⟩
    have hevt : deriv g =ᶠ[nhdsWithin (1:ℝ) (Set.Iio 1)]
        deriv (fun x => ν * cseries x ^ γ) := by
      filter_upwards [hmem] with y hy
      refine Filter.EventuallyEq.deriv_eq ?_
      filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
      simp only [g, hagree (Set.Ioo_subset_Icc_self hz)]
    refine Filter.Tendsto.congr' hevt.symm ?_
    have hC2cs : ContDiff ℝ 2 cseries :=
      Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_contDiff_two hb
    have hdcs1 : deriv cseries 1 = 0 :=
      Chemotaxis.IntervalDuhamelClosedC2.cosineCoeffSeries_deriv_at_one
        hb
    have hcs1_pos : 0 < cseries 1 := by
      rw [← hagree (Set.right_mem_Icc.mpr (by norm_num))]
      exact hpos 1 ⟨by norm_num, le_refl _⟩
    have hcs_cont : Continuous cseries := hC2cs.continuous
    have hcs_pos_near : ∀ᶠ x in nhds (1:ℝ), 0 < cseries x :=
      hcs_cont.continuousAt.eventually (isOpen_Ioi.mem_nhds hcs1_pos)
    set G := fun x => ν * (deriv cseries x * γ * cseries x ^ (γ - 1))
    have hG_at : ContinuousAt G 1 := by
      simp only [G]
      have h1 : ContinuousAt (fun x => cseries x ^ (γ - 1)) 1 :=
        hcs_cont.continuousAt.rpow_const (Or.inl (ne_of_gt hcs1_pos))
      have h2 : ContinuousAt (deriv cseries) 1 :=
        (hC2cs.continuous_deriv (by norm_num)).continuousAt
      exact ((h2.mul_const γ).mul h1).const_mul ν
    have hhas : ∀ᶠ x in nhds (1:ℝ), HasDerivAt (fun z => ν * cseries z ^ γ)
        (G x) x := by
      filter_upwards [hcs_pos_near] with x hx
      have hd : HasDerivAt cseries (deriv cseries x) x :=
        (hC2cs.differentiable (by norm_num) x).hasDerivAt
      exact (hd.rpow_const (Or.inl (ne_of_gt hx))).const_mul ν
    have hderiv_eq : (fun x => deriv (fun z => ν * cseries z ^ γ) x) =ᶠ[nhds (1:ℝ)] G := by
      filter_upwards [hhas] with x hx; exact hx.deriv
    have hval : G 1 = 0 := by simp only [G]; rw [hdcs1, zero_mul, zero_mul, mul_zero]
    have htG : Filter.Tendsto G (nhds (1:ℝ)) (nhds 0) := by
      have := hG_at.tendsto; rwa [hval] at this
    exact (htG.congr' hderiv_eq.symm).mono_left nhdsWithin_le_nhds
  exact intervalWeakH2Neumann_of_contDiffOn hC2g htend0 htend1 hbc0 hbc1
end
end Chemotaxis.PDE.IntervalMildSourceDecayEstimates
end


