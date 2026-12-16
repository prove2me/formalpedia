-- Prove2me | Definitions.hex_25.hex_56.Def_Chemotaxis_Paper3_IntervalDomainNonlinearStrongEstimate
-- name    : Chemotaxis_Paper3_IntervalDomainNonlinearStrongEstimate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:50:15.364583+00:00
-- url     : https://prove2.me/theorems/2556f93e-479c-59b9-9289-d74a2a8336f9
-- title:
--   Cosine-Coefficient Bounds for the Nonlinear Remainder
-- statement:
--   For $B\ge0$ and an almost everywhere strongly measurable $f$ with $|f(x)|\le B$ for every $x\in[0,1]$, an auxiliary Bessel estimate gives square-summability of the cosine coefficients $c_n(f)$ and the bound $\bigl(\sum_{n\ge0}|c_n(f)|^2\bigr)^{1/2}\le2B$. The bundle also introduces $L^2$ data for the chemotactic and logistic remainder profiles. With profile constants $K_{\mathrm c},K_{\mathrm l}$, the quadratic constant is $C=2\sqrt{2}(K_{\mathrm c}+K_{\mathrm l})$. For the remainder coefficients $r_n$ and data scales $M,L$, the resulting estimate is
--
--   $$
--   (r_n)_{n\ge0}\in\ell^2,\qquad \left(\sum_{n\ge0}|r_n|^2\right)^{1/2}\le CML.
--   $$
--
--   The estimate controls the nonlinear remainder in coefficient space using $L^2$ bounds on the differentiated profiles, without imposing pointwise derivative bounds at strong-space regularity.
-- source:
--   Chemotaxis/Paper3/IntervalDomainNonlinearStrongEstimate.lean, lines 14-168, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_91.hex_1c.Def_Chemotaxis_PDE_Interval_SectorialOperator
import Definitions.hex_24.hex_47.Def_Chemotaxis_Paper3_IntervalDomainEllipticRemainderCoeffs
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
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
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation

set_option maxSynthPendingDepth 3

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.SectorialOperator
noncomputable section
/-- Bessel estimate specialized to a uniform pointwise bound on the unit
interval. -/
theorem cosineCoeffs_l2_norm_le_of_pointwise_abs_bound
    {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf_meas : AEStronglyMeasurable f (intervalMeasure 1))
    (hf : ∀ x ∈ Set.Icc (0 : ℝ) 1, |f x| ≤ B) :
    Summable (fun n => (cosineCoeffs f n) ^ 2) ∧
      Real.sqrt (∑' n, (cosineCoeffs f n) ^ 2) ≤ 2 * B := by
  have hone : MemLp (fun _x : ℝ => (1 : ℝ)) 2 (intervalMeasure 1) :=
    memLp_const 1
  have h := cosineCoeffs_l2_norm_le_of_pointwise_mul
    (f := f) (g := fun _x : ℝ => (1 : ℝ)) (B := B)
    hB hone hf_meas (by simpa using hf)
  rcases h with ⟨hsum, hbound⟩
  refine ⟨hsum, hbound.trans_eq ?_⟩
  have hint : (∫ x in (0 : ℝ)..1, ((1 : ℝ)) ^ 2) = 1 := by norm_num
  rw [hint, Real.sqrt_one]
  ring
/-- The strong-space nonlinear estimate only needs the differentiated physical
profiles in `L²`; asking for pointwise bounds on their derivatives would
silently strengthen `X^sigma`, `sigma > 3/4`, to a classical `C²` space. -/
structure FullNonlinearRemainderL2Data
    (rem : ℕ → ℝ) where
  M : ℝ
  L : ℝ
  Kchem : ℝ
  Klog : ℝ
  chemProfile : ℝ → ℝ
  logProfile : ℝ → ℝ
  M_nonneg : 0 ≤ M
  L_nonneg : 0 ≤ L
  Kchem_nonneg : 0 ≤ Kchem
  Klog_nonneg : 0 ≤ Klog
  chem_memLp : MemLp chemProfile 2 (intervalMeasure 1)
  log_memLp : MemLp logProfile 2 (intervalMeasure 1)
  chem_l2 : Real.sqrt (∫ x in (0 : ℝ)..1, (chemProfile x) ^ 2) ≤
    Kchem * M * L
  log_l2 : Real.sqrt (∫ x in (0 : ℝ)..1, (logProfile x) ^ 2) ≤
    Klog * M * L
  coeff_eq : ∀ n,
    rem n = cosineCoeffs chemProfile n + cosineCoeffs logProfile n
end
end Chemotaxis.Paper3
end

section
namespace Chemotaxis.Paper3
open MeasureTheory Set Real
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.PDE.SectorialOperator
noncomputable section
namespace FullNonlinearRemainderL2Data
def quadraticConstant {rem : ℕ → ℝ}
    (H : FullNonlinearRemainderL2Data rem) : ℝ :=
  2 * Real.sqrt 2 * (H.Kchem + H.Klog)
/-- L12 at its natural regularity: a Bessel estimate applied to the two `L²`
physical remainder profiles. -/
theorem coeffL2Norm_le {rem : ℕ → ℝ}
    (H : FullNonlinearRemainderL2Data rem) :
    Summable (fun n : ℕ => ‖(rem n : ℂ)‖ ^ 2) ∧
      coeffL2Norm (fun n => (rem n : ℂ)) ≤
        H.quadraticConstant * H.M * H.L := by
  rcases Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp H.chem_memLp with
    ⟨hcsum, hcroot⟩
  rcases Chemotaxis.CosineCoefficientSquareSum.cosineCoeffs_l2_of_memLp H.log_memLp with
    ⟨hlsum, hlroot⟩
  let c : ℕ → ℝ := fun n => cosineCoeffs H.chemProfile n
  let l : ℕ → ℝ := fun n => cosineCoeffs H.logProfile n
  have hcsum' : Summable fun n => (c n) ^ 2 := by simpa [c] using hcsum
  have hlsum' : Summable fun n => (l n) ^ 2 := by simpa [l] using hlsum
  have hcroot' : Real.sqrt (∑' n, (c n) ^ 2) ≤
      2 * H.Kchem * H.M * H.L := by
    calc
      _ ≤ 2 * Real.sqrt (∫ x in (0 : ℝ)..1, (H.chemProfile x) ^ 2) := hcroot
      _ ≤ 2 * (H.Kchem * H.M * H.L) :=
        mul_le_mul_of_nonneg_left H.chem_l2 (by norm_num)
      _ = _ := by ring
  have hlroot' : Real.sqrt (∑' n, (l n) ^ 2) ≤
      2 * H.Klog * H.M * H.L := by
    calc
      _ ≤ 2 * Real.sqrt (∫ x in (0 : ℝ)..1, (H.logProfile x) ^ 2) := hlroot
      _ ≤ 2 * (H.Klog * H.M * H.L) :=
        mul_le_mul_of_nonneg_left H.log_l2 (by norm_num)
      _ = _ := by ring
  have hmajor : Summable fun n => 2 * (c n) ^ 2 + 2 * (l n) ^ 2 :=
    (hcsum'.mul_left 2).add (hlsum'.mul_left 2)
  have hpoint : ∀ n, ‖(rem n : ℂ)‖ ^ 2 ≤
      2 * (c n) ^ 2 + 2 * (l n) ^ 2 := by
    intro n
    rw [H.coeff_eq]
    dsimp [c, l]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg
      (cosineCoeffs H.chemProfile n - cosineCoeffs H.logProfile n)]
  have hsum : Summable fun n => ‖(rem n : ℂ)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun n => sq_nonneg _) hpoint hmajor
  refine ⟨hsum, ?_⟩
  have hc0 : 0 ≤ ∑' n, (c n) ^ 2 := tsum_nonneg fun n => sq_nonneg _
  have hl0 : 0 ≤ ∑' n, (l n) ^ 2 := tsum_nonneg fun n => sq_nonneg _
  have hcEnergy : (∑' n, (c n) ^ 2) ≤
      (2 * H.Kchem * H.M * H.L) ^ 2 := by
    nlinarith [Real.sq_sqrt hc0,
      mul_self_le_mul_self (Real.sqrt_nonneg _) hcroot']
  have hlEnergy : (∑' n, (l n) ^ 2) ≤
      (2 * H.Klog * H.M * H.L) ^ 2 := by
    nlinarith [Real.sq_sqrt hl0,
      mul_self_le_mul_self (Real.sqrt_nonneg _) hlroot']
  have henergy : coeffL2Energy (fun n => (rem n : ℂ)) ≤
      2 * (∑' n, (c n) ^ 2) + 2 * (∑' n, (l n) ^ 2) := by
    unfold coeffL2Energy
    calc
      _ ≤ ∑' n, (2 * (c n) ^ 2 + 2 * (l n) ^ 2) :=
        hsum.tsum_le_tsum hpoint hmajor
      _ = (∑' n, 2 * (c n) ^ 2) + ∑' n, 2 * (l n) ^ 2 :=
        (hcsum'.mul_left 2).tsum_add (hlsum'.mul_left 2)
      _ = _ := by rw [tsum_mul_left, tsum_mul_left]
  have htotal : coeffL2Energy (fun n => (rem n : ℂ)) ≤
      2 * ((2 * H.Kchem * H.M * H.L) +
        (2 * H.Klog * H.M * H.L)) ^ 2 := by
    calc
      _ ≤ 2 * (∑' n, (c n) ^ 2) + 2 * (∑' n, (l n) ^ 2) := henergy
      _ ≤ 2 * (2 * H.Kchem * H.M * H.L) ^ 2 +
          2 * (2 * H.Klog * H.M * H.L) ^ 2 := by nlinarith
      _ ≤ _ := by
        nlinarith [mul_nonneg
          (mul_nonneg (mul_nonneg H.Kchem_nonneg H.M_nonneg) H.L_nonneg)
          (mul_nonneg (mul_nonneg H.Klog_nonneg H.M_nonneg) H.L_nonneg)]
  unfold coeffL2Norm
  have hsqrt := Real.sqrt_le_sqrt htotal
  have hsumK : 0 ≤
      2 * H.Kchem * H.M * H.L + 2 * H.Klog * H.M * H.L :=
    add_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) H.Kchem_nonneg)
        H.M_nonneg) H.L_nonneg)
      (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) H.Klog_nonneg)
        H.M_nonneg) H.L_nonneg)
  calc
    Real.sqrt (coeffL2Energy (fun n => (rem n : ℂ))) ≤
        Real.sqrt (2 * ((2 * H.Kchem * H.M * H.L) +
          (2 * H.Klog * H.M * H.L)) ^ 2) := hsqrt
    _ = Real.sqrt 2 *
        (2 * H.Kchem * H.M * H.L + 2 * H.Klog * H.M * H.L) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hsumK]
    _ = H.quadraticConstant * H.M * H.L := by
      unfold quadraticConstant
      ring
end FullNonlinearRemainderL2Data
end
end Chemotaxis.Paper3
end


