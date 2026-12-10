-- Prove2me | Definitions.hex_52.hex_28.Def_EulerChunk3641_001
-- name    : EulerChunk3641_001
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T02:37:01.631112+00:00
-- url     : https://prove2.me/theorems/52282bc7-a07c-560b-b0e8-5deaffee12fe
-- title:
--   Euler blowup chunk 1 (#3641)
-- statement:
--   Chunk 1 of the modular Lean proof of finite-time Euler blowup on R^3 (target fe9fbdb2), split from the v4.33.1-ported Euler closure at module/namespace boundaries.
-- source:
--   Local v4.33.1 port of the Euler blowup proof (wave1 euler lane, 10534-job clean build); see report.md.

import Definitions.hex_83.hex_4c.Def_EulerChunk3641_000
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Tactic.Abel
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.Analysis.Distribution.Sobolev
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Algebra.QuadraticDiscriminant
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.Module
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

noncomputable section
noncomputable section
namespace EulerSobolev

open MeasureTheory FourierTransform
open scoped SchwartzMap ENNReal ContDiff

/-- The real Euclidean domain of dimension `d`. -/
abbrev Domain (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The Fourier weight defining the inhomogeneous Sobolev order `s`. -/
noncomputable def besselWeight (d : ℕ) (s : ℝ) (ξ : Domain d) : ℝ :=
  (1 + ‖ξ‖ ^ 2) ^ (s / 2)

theorem besselWeight_temperate (d : ℕ) (s : ℝ) :
    (besselWeight d s).HasTemperateGrowth :=
  Function.hasTemperateGrowth_one_add_norm_sq_rpow (Domain d) (s / 2)

theorem besselWeight_pos (d : ℕ) (s : ℝ) (ξ : Domain d) : 0 < besselWeight d s ξ := by
  unfold besselWeight
  positivity

theorem besselWeight_neg_mul (d : ℕ) (s : ℝ) (ξ : Domain d) :
    besselWeight d (-s) ξ * besselWeight d s ξ = 1 := by
  unfold besselWeight
  rw [← Real.rpow_add (by positivity)]
  have he : -s / 2 + s / 2 = 0 := by ring
  rw [he, Real.rpow_zero]

theorem besselWeight_add (d : ℕ) (s t : ℝ) (ξ : Domain d) :
    besselWeight d (s + t) ξ = besselWeight d s ξ * besselWeight d t ξ := by
  unfold besselWeight
  rw [← Real.rpow_add (by positivity)]
  congr 1
  ring

/-- One derivative factor is absorbed by one Sobolev order. -/
theorem besselWeight_mul_norm_le (d : ℕ) (s : ℝ) (ξ : Domain d) :
    besselWeight d s ξ * ‖ξ‖ ≤ besselWeight d (s + 1) ξ := by
  have hn : ‖ξ‖ ≤ besselWeight d 1 ξ := by
    unfold besselWeight
    rw [← Real.sqrt_eq_rpow]
    calc
      ‖ξ‖ = Real.sqrt (‖ξ‖ ^ 2) := (Real.sqrt_sq (norm_nonneg ξ)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  rw [besselWeight_add]
  exact mul_le_mul_of_nonneg_left hn (besselWeight_pos d s ξ).le

/-- The reciprocal Bessel weight is in L² exactly in the range needed here. -/
theorem reciprocal_weight_memLp (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s) :
    MemLp (besselWeight d (-s)) 2 (volume : Measure (Domain d)) := by
  have hm : AEStronglyMeasurable (besselWeight d (-s)) (volume : Measure (Domain d)) :=
    (besselWeight_temperate d (-s)).1.continuous.aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).2
  have hi : Integrable (fun ξ : Domain d => (1 + ‖ξ‖ ^ 2) ^ (-(2 * s) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (by simpa [Domain] using hs)
  apply hi.congr
  filter_upwards with ξ
  dsimp only [besselWeight]
  rw [← Real.rpow_mul_natCast (by positivity)]
  congr 1
  push_cast
  ring

/-- The reciprocal Fourier weight represented as a genuine `L²` element. -/
noncomputable def reciprocalWeightLp (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s) :
    Lp ℝ 2 (volume : Measure (Domain d)) :=
  (reciprocal_weight_memLp d s hs).toLp (besselWeight d (-s))

/-- A finite Sobolev embedding constant: the `L²` norm of the reciprocal weight. -/
noncomputable def embeddingConstant (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s) : ℝ :=
  ‖reciprocalWeightLp d s hs‖

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The Fourier transform multiplied by the Sobolev weight. -/
noncomputable def weightedFourier (d : ℕ) (s : ℝ) (f : 𝓢(Domain d, F)) :
    𝓢(Domain d, F) :=
  SchwartzMap.smulLeftCLM F (besselWeight d s) (𝓕 f)

omit [CompleteSpace F] in
theorem weightedFourier_apply (d : ℕ) (s : ℝ) (f : 𝓢(Domain d, F)) (ξ : Domain d) :
    weightedFourier d s f ξ = besselWeight d s ξ • 𝓕 f ξ := by
  simp [weightedFourier, SchwartzMap.smulLeftCLM_apply_apply (besselWeight_temperate d s)]

/-- The inhomogeneous Fourier `Hˢ` norm of a Schwartz function. -/
noncomputable def sobolevNorm (d : ℕ) (s : ℝ) (f : 𝓢(Domain d, F)) : ℝ :=
  ‖(weightedFourier d s f).toLp 2‖

/-- Fourier inversion bounds a Schwartz function pointwise by the L¹ norm of its transform. -/
theorem norm_apply_le_fourier_L1 (d : ℕ) (f : 𝓢(Domain d, F)) (x : Domain d) :
    ‖f x‖ ≤ ‖(𝓕 f).toLp 1‖ := by
  have h := SchwartzMap.norm_fourier_apply_le_toLp_one (𝓕 f) (-x)
  have he : ‖f x‖ = ‖𝓕 (𝓕 f) (-x)‖ := by
    change ‖f x‖ = ‖(𝓕⁻ (𝓕 f)) x‖
    rw [fourierInv_fourier_eq]
  exact he ▸ h

omit [CompleteSpace F] in
/-- Hölder with the reciprocal weight converts the Fourier L¹ norm into the Hˢ norm. -/
theorem fourier_L1_le_sobolevNorm (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s)
    (f : 𝓢(Domain d, F)) :
    ‖(𝓕 f).toLp 1‖ ≤ embeddingConstant d s hs * sobolevNorm d s f := by
  have hid : (besselWeight d (-s) • (weightedFourier d s f : Domain d → F)) =
      ((𝓕 f : 𝓢(Domain d, F)) : Domain d → F) := by
    ext ξ
    simp only [Pi.smul_apply', weightedFourier_apply, smul_smul, besselWeight_neg_mul, one_smul]
  have hh := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1)
    ((weightedFourier d s f).memLp 2 volume).1 (reciprocal_weight_memLp d s hs).1
  rw [hid] at hh
  have hfin : eLpNorm (besselWeight d (-s)) 2 volume *
      eLpNorm (weightedFourier d s f) 2 volume ≠ ⊤ :=
    ENNReal.mul_ne_top (reciprocal_weight_memLp d s hs).eLpNorm_ne_top
      ((weightedFourier d s f).memLp 2 volume).eLpNorm_ne_top
  have h := ENNReal.toReal_mono hfin hh
  simpa only [SchwartzMap.norm_toLp, embeddingConstant, reciprocalWeightLp,
    Lp.norm_toLp, sobolevNorm, ENNReal.toReal_mul] using h

/-- A genuine pointwise Sobolev embedding for every `s > d/2`. -/
theorem norm_apply_le_sobolevNorm (d : ℕ) (s : ℝ) (hs : (d : ℝ) < 2 * s)
    (f : 𝓢(Domain d, F)) (x : Domain d) :
    ‖f x‖ ≤ embeddingConstant d s hs * sobolevNorm d s f :=
  (norm_apply_le_fourier_L1 d f x).trans (fourier_L1_le_sobolevNorm d s hs f)

open scoped LineDeriv

omit [CompleteSpace F] in
/-- The actual Fourier multiplier formula bounds each directional derivative. -/
theorem fourier_lineDeriv_norm_le (d : ℕ) (f : 𝓢(Domain d, F)) (m ξ : Domain d) :
    ‖𝓕 (∂_{m} f) ξ‖ ≤ (2 * Real.pi) * ‖ξ‖ * ‖m‖ * ‖𝓕 f ξ‖ := by
  have ht : (fun ξ : Domain d => inner ℝ ξ m).HasTemperateGrowth :=
    ((innerSL ℝ).flip m).hasTemperateGrowth
  have he : 𝓕 (∂_{m} f) ξ = (2 * Real.pi * Complex.I) • ((inner ℝ ξ m) • 𝓕 f ξ) := by
    rw [SchwartzMap.fourier_lineDerivOp_eq]
    simp [SchwartzMap.smulLeftCLM_apply_apply ht]
  have hc : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
    simp [Real.pi_pos.le]
  rw [he, norm_smul, norm_smul, hc]
  have hi := norm_inner_le_norm (𝕜 := ℝ) ξ m
  nlinarith [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hi (norm_nonneg (𝓕 f ξ))) (show 0 ≤ 2 * Real.pi by positivity)]

omit [CompleteSpace F] in
theorem weightedFourier_lineDeriv_norm_le (d : ℕ) (s : ℝ)
    (f : 𝓢(Domain d, F)) (m ξ : Domain d) :
    ‖weightedFourier d s (∂_{m} f) ξ‖ ≤
      (2 * Real.pi * ‖m‖) * ‖weightedFourier d (s + 1) f ξ‖ := by
  rw [weightedFourier_apply, weightedFourier_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (besselWeight_pos d s ξ).le,
    Real.norm_of_nonneg (besselWeight_pos d (s + 1) ξ).le]
  calc
    _ ≤ besselWeight d s ξ * ((2 * Real.pi) * ‖ξ‖ * ‖m‖ * ‖𝓕 f ξ‖) :=
      mul_le_mul_of_nonneg_left (fourier_lineDeriv_norm_le d f m ξ) (besselWeight_pos d s ξ).le
    _ = (2 * Real.pi * ‖m‖) * (besselWeight d s ξ * ‖ξ‖) * ‖𝓕 f ξ‖ := by ring
    _ ≤ (2 * Real.pi * ‖m‖) * besselWeight d (s + 1) ξ * ‖𝓕 f ξ‖ := by
      gcongr
      exact besselWeight_mul_norm_le d s ξ
    _ = _ := by ring

omit [CompleteSpace F] in
/-- A directional derivative maps H^(s+1) to H^s with its explicit Fourier factor. -/
theorem sobolevNorm_lineDeriv_le (d : ℕ) (s : ℝ) (f : 𝓢(Domain d, F)) (m : Domain d) :
    sobolevNorm d s (∂_{m} f) ≤ (2 * Real.pi * ‖m‖) * sobolevNorm d (s + 1) f := by
  unfold sobolevNorm
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(weightedFourier d s (∂_{m} f)).coeFn_toLp 2,
    (weightedFourier d (s + 1) f).coeFn_toLp 2] with ξ hd hf
  rw [hd, hf]
  exact weightedFourier_lineDeriv_norm_le d s f m ξ

omit [CompleteSpace F] in
/-- Iterating the Fourier multiplier estimate loses exactly one Sobolev order per derivative. -/
theorem sobolevNorm_iteratedLineDeriv_le (d k : ℕ) (s : ℝ)
    (f : 𝓢(Domain d, F)) (m : Fin k → Domain d) :
    sobolevNorm d s (∂^{m} f) ≤
      (2 * Real.pi) ^ k * (∏ i, ‖m i‖) * sobolevNorm d (s + k) f := by
  induction k generalizing s with
  | zero => simp
  | succ k ih =>
    rw [LineDeriv.iteratedLineDerivOp_succ_left]
    calc
      _ ≤ (2 * Real.pi * ‖m 0‖) * sobolevNorm d (s + 1) (∂^{Fin.tail m} f) :=
        sobolevNorm_lineDeriv_le d s (∂^{Fin.tail m} f) (m 0)
      _ ≤ (2 * Real.pi * ‖m 0‖) *
          ((2 * Real.pi) ^ k * (∏ i, ‖Fin.tail m i‖) *
            sobolevNorm d ((s + 1) + k) f) := by
        gcongr
        exact ih (s + 1) (Fin.tail m)
      _ = _ := by
        rw [Fin.prod_univ_succ, pow_succ]
        have he : (s + 1) + (k : ℝ) = s + (↑(k + 1) : ℝ) := by push_cast; ring
        rw [he]
        simp only [Fin.tail]
        ring

/-- Sobolev embedding controls the operator norm of every actual Fréchet derivative. -/
theorem iteratedFDeriv_norm_le_sobolevNorm (d k : ℕ) (s : ℝ)
    (hs : (d : ℝ) < 2 * s) (f : 𝓢(Domain d, F)) (x : Domain d) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      embeddingConstant d s hs * (2 * Real.pi) ^ k * sobolevNorm d (s + k) f := by
  apply ContinuousMultilinearMap.opNorm_le_bound (by
    unfold embeddingConstant sobolevNorm
    positivity)
  intro m
  rw [← SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  calc
    _ ≤ embeddingConstant d s hs * sobolevNorm d s (∂^{m} f) :=
      norm_apply_le_sobolevNorm d s hs (∂^{m} f) x
    _ ≤ embeddingConstant d s hs *
        ((2 * Real.pi) ^ k * (∏ i, ‖m i‖) * sobolevNorm d (s + k) f) :=
      mul_le_mul_of_nonneg_left (sobolevNorm_iteratedLineDeriv_le d k s f m) (norm_nonneg _)
    _ = _ := by ring

/-- Coordinatewise complexification is an actual linear isometry of Euclidean spaces. -/
noncomputable def complexify (q : ℕ) :
    Domain q →ₗᵢ[ℝ] EuclideanSpace ℂ (Fin q) where
  toFun x := WithLp.toLp 2 (fun i => (x i : ℂ))
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp [Complex.real_smul]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp

/-- Coordinatewise isometric complexification of a real Schwartz vector field. -/
noncomputable def complexifySchwartz (d q : ℕ) (f : 𝓢(Domain d, Domain q)) :
    𝓢(Domain d, EuclideanSpace ℂ (Fin q)) :=
  SchwartzMap.postcompCLM (complexify q).toContinuousLinearMap f

/-- The usual Fourier Hˢ norm of a real vector field, via isometric complexification. -/
noncomputable def realSobolevNorm (d q : ℕ) (s : ℝ) (f : 𝓢(Domain d, Domain q)) : ℝ :=
  sobolevNorm d s (complexifySchwartz d q f)

theorem complexifySchwartz_iteratedFDeriv_norm (d q k : ℕ)
    (f : 𝓢(Domain d, Domain q)) (x : Domain d) :
    ‖iteratedFDeriv ℝ k (complexifySchwartz d q f) x‖ = ‖iteratedFDeriv ℝ k f x‖ := by
  change ‖iteratedFDeriv ℝ k ((complexify q) ∘ f) x‖ = _
  exact (complexify q).norm_iteratedFDeriv_comp_left f.smooth'.contDiffAt ENat.LEInfty.out

/-- Sobolev embedding for genuine real Euclidean vector fields and all derivative orders. -/
theorem real_iteratedFDeriv_norm_le_sobolevNorm (d q k : ℕ) (s : ℝ)
    (hs : (d : ℝ) < 2 * s) (f : 𝓢(Domain d, Domain q)) (x : Domain d) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      embeddingConstant d s hs * (2 * Real.pi) ^ k * realSobolevNorm d q (s + k) f := by
  rw [← complexifySchwartz_iteratedFDeriv_norm d q k f x]
  exact iteratedFDeriv_norm_le_sobolevNorm d k s hs (complexifySchwartz d q f) x

/-- On ℝ³, `H^(k+2)` controls every derivative of order `k`. In particular, `H³ → C¹`. -/
theorem real_three_dimensional_sobolev (q k : ℕ)
    (f : 𝓢(Domain 3, Domain q)) (x : Domain 3) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      embeddingConstant 3 2 (by norm_num) * (2 * Real.pi) ^ k *
        realSobolevNorm 3 q (2 + k) f :=
  real_iteratedFDeriv_norm_le_sobolevNorm 3 q k 2 (by norm_num) f x

/-- On ℝ⁴, `H^(k+3)` controls every derivative of order `k`. -/
theorem real_four_dimensional_sobolev (q k : ℕ)
    (f : 𝓢(Domain 4, Domain q)) (x : Domain 4) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      embeddingConstant 4 3 (by norm_num) * (2 * Real.pi) ^ k *
        realSobolevNorm 4 q (3 + k) f :=
  real_iteratedFDeriv_norm_le_sobolevNorm 4 q k 3 (by norm_num) f x

/-- The same concrete Fourier norm, now for an unbundled smooth compactly supported field. -/
noncomputable def compactSobolevNorm (d q : ℕ) (s : ℝ) (f : Domain d → Domain q)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) : ℝ :=
  realSobolevNorm d q s (hc.toSchwartzMap hf)

theorem compact_iteratedFDeriv_norm_le (q k : ℕ) (f : Domain 3 → Domain q)
    (hf : ContDiff ℝ ∞ f) (hc : HasCompactSupport f) (x : Domain 3) :
    ‖iteratedFDeriv ℝ k f x‖ ≤
      embeddingConstant 3 2 (by norm_num) * (2 * Real.pi) ^ k *
        compactSobolevNorm 3 q (2 + k) f hf hc :=
  real_three_dimensional_sobolev q k (hc.toSchwartzMap hf) x

open Filter EulerSmoothLimit

/--
The all-order Sobolev estimates construct the actual smooth, compactly supported,
finite-energy solenoidal limit. Uniform derivative bounds are derived by Fourier
analysis inside the proof, rather than supplied as an additional hypothesis.
-/
theorem smooth_compact_solenoidal_limit_of_sobolev
    (f : ℕ → Space → Space) (hf : ∀ n, ContDiff ℝ ∞ (f n))
    (hc : ∀ n, HasCompactSupport (f n))
    (hSob : ∀ k : ℕ, Summable (fun n =>
      compactSobolevNorm 3 3 (2 + k) (f n) (hf n) (hc n)))
    (K : Set Space) (hK : IsCompact K) (hsupp : ∀ n, Function.support (f n) ⊆ K)
    (hdiv : ∀ n x, divergence (f n) x = 0) :
    ∃ u : Space → Space,
      (∀ x, HasSum (fun n => f n x) (u x)) ∧
      TendstoUniformly (fun N x => ∑ n ∈ Finset.range N, f n x) u atTop ∧
      ContDiff ℝ ∞ u ∧ tsupport u ⊆ K ∧ HasCompactSupport u ∧
      MemLp u 2 volume ∧ Integrable (fun x => ‖u x‖ ^ 2) volume ∧
      (∀ x, divergence u x = 0) ∧
      (∀ k x, iteratedFDeriv ℝ k u x = ∑' n, iteratedFDeriv ℝ k (f n) x) := by
  let v : ℕ → ℕ → ℝ := fun k n =>
    embeddingConstant 3 2 (by norm_num) * (2 * Real.pi) ^ k *
      compactSobolevNorm 3 3 (2 + k) (f n) (hf n) (hc n)
  have hv : ∀ k, Summable (v k) := fun k => (hSob k).mul_left _
  have hb : ∀ k n x, ‖iteratedFDeriv ℝ k (f n) x‖ ≤ v k n :=
    fun k n x => compact_iteratedFDeriv_norm_le 3 k (f n) (hf n) (hc n) x
  exact EulerSmoothLimit.smooth_compact_solenoidal_limit f v hf hv hb K hK hsupp hdiv

end EulerSobolev

end

section

namespace EulerSobolevProducts

open MeasureTheory FourierTransform EulerSobolev
open scoped SchwartzMap ENNReal ContDiff LineDeriv Convolution

theorem sobolevNorm_zero (d : ℕ) (f : 𝓢(Domain d, ℂ)) :
    sobolevNorm d 0 f = ‖f.toLp 2‖ := by
  have he : weightedFourier d 0 f = 𝓕 f := by
    ext ξ
    simp [weightedFourier_apply, besselWeight]
  simp [sobolevNorm, he]

theorem besselWeight_mono (d : ℕ) {s t : ℝ} (hst : s ≤ t) (ξ : Domain d) :
    besselWeight d s ξ ≤ besselWeight d t ξ := by
  apply Real.rpow_le_rpow_of_exponent_le (by nlinarith [sq_nonneg ‖ξ‖])
  exact div_le_div_of_nonneg_right hst (by norm_num)

theorem sobolevNorm_mono (d : ℕ) {s t : ℝ} (hst : s ≤ t) (f : 𝓢(Domain d, ℂ)) :
    sobolevNorm d s f ≤ sobolevNorm d t f := by
  unfold sobolevNorm
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [(weightedFourier d s f).coeFn_toLp 2,
    (weightedFourier d t f).coeFn_toLp 2] with ξ hs ht
  rw [hs, ht, weightedFourier_apply, weightedFourier_apply, norm_smul, norm_smul,
    Real.norm_of_nonneg (besselWeight_pos d s ξ).le,
    Real.norm_of_nonneg (besselWeight_pos d t ξ).le]
  exact mul_le_mul_of_nonneg_right (besselWeight_mono d hst ξ) (norm_nonneg _)

/-- Repeated differentiation in one fixed direction, as a Schwartz function. -/
noncomputable def directional (d n : ℕ) (v : Domain d) (f : 𝓢(Domain d, ℂ)) :
    𝓢(Domain d, ℂ) := ∂^{fun _ : Fin n => v} f

theorem directional_eq_iteratedDeriv (d n : ℕ) (v x : Domain d)
    (f : 𝓢(Domain d, ℂ)) :
    directional d n v f x = iteratedDeriv n (fun t : ℝ => f (x + t • v)) 0 := by
  rw [directional, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
    iteratedDeriv_eq_iteratedFDeriv]
  let L : ℝ →L[ℝ] Domain d := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hC : ContDiff ℝ ∞ (fun z => f (x + z)) := f.smooth'.comp (contDiff_const.add contDiff_id)
  have he := L.iteratedFDeriv_comp_right hC (0 : ℝ) (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  change iteratedFDeriv ℝ n f x (fun _ => v) = _
  change _ = iteratedFDeriv ℝ n ((fun z => f (x + z)) ∘ L) 0 (fun _ => 1)
  rw [he]
  simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_comp_add_left]

/-- Pointwise multiplication of two complex Schwartz functions. -/
noncomputable def product (d : ℕ) (f g : 𝓢(Domain d, ℂ)) : 𝓢(Domain d, ℂ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) f g

@[simp] theorem product_apply (d : ℕ) (f g : 𝓢(Domain d, ℂ)) (x : Domain d) :
    product d f g x = f x * g x := rfl

theorem directional_product (d n : ℕ) (v : Domain d) (f g : 𝓢(Domain d, ℂ)) :
    directional d n v (product d f g) =
      ∑ j ∈ Finset.range (n + 1), (n.choose j : ℂ) •
        product d (directional d j v f) (directional d (n-j) v g) := by
  ext x
  simp only [directional_eq_iteratedDeriv, product_apply, sum_apply,
    smul_apply, smul_eq_mul]
  have hf : ContDiff ℝ ∞ (fun t : ℝ => f (x + t • v)) :=
    f.smooth'.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hg : ContDiff ℝ ∞ (fun t : ℝ => g (x + t • v)) :=
    g.smooth'.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  simpa only [Pi.mul_apply, mul_assoc] using iteratedDeriv_fun_mul
    (hf.of_le ENat.LEInfty.out).contDiffAt (hg.of_le ENat.LEInfty.out).contDiffAt

theorem directional_L2_le (d n : ℕ) (v : Domain d) (f : 𝓢(Domain d, ℂ)) :
    ‖(directional d n v f).toLp 2‖ ≤
      (2 * Real.pi) ^ n * ‖v‖ ^ n * sobolevNorm d n f := by
  rw [← sobolevNorm_zero]
  simpa [directional] using sobolevNorm_iteratedLineDeriv_le d n 0 f (fun _ => v)

theorem besselWeight_six_le_pure_six (d : ℕ) (ξ : Domain d) :
    besselWeight d 6 ξ ≤ ((d : ℝ) + 1) ^ 2 * (1 + ∑ i, ‖ξ i‖ ^ 6) := by
  let a : Option (Fin d) → ℝ := fun i => match i with
    | none => 1
    | some i => ‖ξ i‖ ^ 2
  have ha : ∀ i ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ a i := by
    intro i _
    cases i <;> simp only [a] <;> positivity
  have h := pow_sum_le_card_mul_sum_pow ha 2
  have he : besselWeight d 6 ξ = (1 + ∑ i, ‖ξ i‖ ^ 2) ^ 3 := by
    norm_num [besselWeight, EuclideanSpace.norm_sq_eq]
  rw [he]
  have hp (i : Fin d) : ‖ξ i‖ ^ 6 = (ξ i) ^ 6 := by
    exact (by decide : Even 6).pow_abs (ξ i)
  simp only [hp]
  simpa [a, Fintype.sum_option, ← pow_mul, Nat.mul_comm] using h

theorem fourier_directional_norm (d n : ℕ) (v : Domain d)
    (f : 𝓢(Domain d, ℂ)) (ξ : Domain d) :
    ‖𝓕 (directional d n v f) ξ‖ =
      (2 * Real.pi) ^ n * ‖inner ℝ ξ v‖ ^ n * ‖𝓕 f ξ‖ := by
  induction n with
  | zero => simp [directional]
  | succ n ih =>
    have ht : (fun ξ : Domain d => inner ℝ ξ v).HasTemperateGrowth :=
      ((innerSL ℝ).flip v).hasTemperateGrowth
    have hd : directional d (n+1) v f = ∂_{v} (directional d n v f) := rfl
    rw [hd, SchwartzMap.fourier_lineDerivOp_eq]
    simp only [smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul]
    have hc : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      simp [Real.pi_pos.le]
    rw [hc, ih, pow_succ, pow_succ]
    ring

/-- The pointwise norm of a Schwartz function, represented in the real `L²` space. -/
noncomputable def normLp (d : ℕ) (f : 𝓢(Domain d, ℂ)) :
    Lp ℝ 2 (volume : Measure (Domain d)) :=
  (f.memLp 2 volume).norm.toLp (fun x => ‖f x‖)

theorem norm_normLp (d : ℕ) (f : 𝓢(Domain d, ℂ)) :
    ‖normLp d f‖ = ‖f.toLp 2‖ := by
  simp only [normLp, Lp.norm_toLp, eLpNorm_norm, SchwartzMap.norm_toLp]

theorem coe_normLp (d : ℕ) (f : 𝓢(Domain d, ℂ)) :
    (normLp d f : Domain d → ℝ) =ᵐ[volume] (fun x => ‖f x‖) :=
  (f.memLp 2 volume).norm.coeFn_toLp

theorem normLp_le_sum {ι : Type*} [Fintype ι] (d : ℕ) (f : 𝓢(Domain d, ℂ))
    (g : ι → 𝓢(Domain d, ℂ)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C * ∑ i, ‖g i x‖) :
    ‖f.toLp 2‖ ≤ C * ∑ i, ‖(g i).toLp 2‖ := by
  have hs : ∀ᵐ x ∂(volume : Measure (Domain d)), ∀ i, normLp d (g i) x = ‖g i x‖ :=
    Filter.eventually_all.2 (fun i => coe_normLp d (g i))
  have hb : ‖f.toLp 2‖ ≤ C * ‖∑ i, normLp d (g i)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [f.coeFn_toLp 2, Lp.coeFn_finsetSum Finset.univ (fun i => normLp d (g i)), hs]
      with x hf hsum hx
    rw [hf, hsum]
    simp only [Finset.sum_apply, hx, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _))]
    exact h x
  refine hb.trans ?_
  calc
    _ ≤ C * ∑ i, ‖normLp d (g i)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC
    _ = _ := by simp only [norm_normLp]

theorem sobolevNorm_six_le_pure_derivatives (d : ℕ) (f : 𝓢(Domain d, ℂ)) :
    sobolevNorm d 6 f ≤ ((d : ℝ) + 1) ^ 2 *
      (‖f.toLp 2‖ + (2 * Real.pi) ^ (-6 : ℤ) *
        ∑ i : Fin d, ‖(directional d 6 (EuclideanSpace.single i 1) f).toLp 2‖) := by
  let g : Option (Fin d) → 𝓢(Domain d, ℂ) := fun i => match i with
    | none => 𝓕 f
    | some i => ((2 * Real.pi) ^ (-6 : ℤ) : ℝ) •
        𝓕 (directional d 6 (EuclideanSpace.single i 1) f)
  have hpoint (ξ : Domain d) :
      ‖weightedFourier d 6 f ξ‖ ≤ ((d : ℝ) + 1) ^ 2 * ∑ i, ‖g i ξ‖ := by
    rw [weightedFourier_apply, norm_smul, Real.norm_of_nonneg (besselWeight_pos d 6 ξ).le]
    have hg : ∑ i, ‖g i ξ‖ = (1 + ∑ i, ‖ξ i‖ ^ 6) * ‖𝓕 f ξ‖ := by
      rw [Fintype.sum_option]
      simp only [g, smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-6 : ℤ)),
        fourier_directional_norm, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      have hp : (2 * Real.pi) ^ (-6 : ℤ) * (2 * Real.pi) ^ (6 : ℕ) = 1 := by
        rw [show (-6 : ℤ) = -(6 : ℤ) from rfl, zpow_neg]
        exact inv_mul_cancel₀ (by positivity)
      simp_rw [← mul_assoc, hp, one_mul]
      rw [add_mul, one_mul, Finset.sum_mul]
    rw [hg]
    nlinarith [mul_le_mul_of_nonneg_right (besselWeight_six_le_pure_six d ξ) (norm_nonneg (𝓕 f ξ))]
  have h := normLp_le_sum d (weightedFourier d 6 f) g (((d : ℝ) + 1) ^ 2)
    (sq_nonneg _) hpoint
  have hnorm : ∑ i, ‖(g i).toLp 2‖ = ‖f.toLp 2‖ +
      (2 * Real.pi) ^ (-6 : ℤ) * ∑ i : Fin d,
        ‖(directional d 6 (EuclideanSpace.single i 1) f).toLp 2‖ := by
    rw [Fintype.sum_option]
    simp only [g]
    change ‖(𝓕 f).toLp 2‖ + ∑ i,
      ‖SchwartzMap.toLpCLM ℝ ℂ 2 volume (((2 * Real.pi) ^ (-6 : ℤ)) •
        𝓕 (directional d 6 (EuclideanSpace.single i 1) f))‖ = _
    simp only [map_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-6 : ℤ)),
      SchwartzMap.toLpCLM_apply, SchwartzMap.norm_fourier_toL2_eq, Finset.mul_sum]
  rw [hnorm] at h
  exact h

theorem product_L2_le_of_sup (d : ℕ) (f g : 𝓢(Domain d, ℂ)) (A : ℝ)
    (hA : ∀ x, ‖f x‖ ≤ A) : ‖(product d f g).toLp 2‖ ≤ A * ‖g.toLp 2‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [(product d f g).coeFn_toLp 2, g.coeFn_toLp 2] with x hp hg
  rw [hp, hg, product_apply, norm_mul]
  exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)

theorem directional_sup_le_H6 (d j : ℕ) (hd : (d : ℝ) < 2 * 3) (hj : j ≤ 3)
    (v : Domain d) (hv : ‖v‖ ≤ 1) (f : 𝓢(Domain d, ℂ)) (x : Domain d) :
    ‖directional d j v f x‖ ≤
      embeddingConstant d 3 hd * (2 * Real.pi) ^ j * sobolevNorm d 6 f := by
  have hC : 0 ≤ embeddingConstant d 3 hd := norm_nonneg _
  have hS : 0 ≤ sobolevNorm d (3+j) f := norm_nonneg _
  have hb := sobolevNorm_iteratedLineDeriv_le d j 3 f (fun _ : Fin j => v)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  have hvp : ‖v‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have hs : sobolevNorm d (3 + j) f ≤ sobolevNorm d 6 f :=
    sobolevNorm_mono d (by exact_mod_cast (show 3 + j ≤ 6 by omega)) f
  calc
    _ ≤ embeddingConstant d 3 hd * sobolevNorm d 3 (directional d j v f) :=
      norm_apply_le_sobolevNorm d 3 hd _ x
    _ ≤ embeddingConstant d 3 hd *
        ((2 * Real.pi) ^ j * ‖v‖ ^ j * sobolevNorm d (3 + j) f) :=
      mul_le_mul_of_nonneg_left hb (norm_nonneg _)
    _ ≤ embeddingConstant d 3 hd * ((2 * Real.pi) ^ j * 1 * sobolevNorm d 6 f) := by
      gcongr
    _ = _ := by ring

theorem directional_L2_le_H6 (d j : ℕ) (hj : j ≤ 6) (v : Domain d) (hv : ‖v‖ ≤ 1)
    (f : 𝓢(Domain d, ℂ)) :
    ‖(directional d j v f).toLp 2‖ ≤ (2 * Real.pi) ^ j * sobolevNorm d 6 f := by
  have hvp : ‖v‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have hS : 0 ≤ sobolevNorm d j f := norm_nonneg _
  have hmono : sobolevNorm d j f ≤ sobolevNorm d 6 f :=
    sobolevNorm_mono d (s := (j : ℝ)) (t := 6) (by exact_mod_cast hj) f
  calc
    _ ≤ (2 * Real.pi) ^ j * ‖v‖ ^ j * sobolevNorm d j f := directional_L2_le d j v f
    _ ≤ (2 * Real.pi) ^ j * 1 * sobolevNorm d 6 f := by
      gcongr
    _ = _ := by ring

attribute [local irreducible] sobolevNorm embeddingConstant

theorem product_directional_L2_le_left (d j k : ℕ) (hd : (d : ℝ) < 2 * 3)
    (hj : j ≤ 3) (hk : k ≤ 6) (v : Domain d) (hv : ‖v‖ ≤ 1)
    (f g : 𝓢(Domain d, ℂ)) :
    ‖(product d (directional d j v f) (directional d k v g)).toLp 2‖ ≤
      embeddingConstant d 3 hd * (2 * Real.pi) ^ (j+k) *
        sobolevNorm d 6 f * sobolevNorm d 6 g := by
  have hC : 0 ≤ embeddingConstant d 3 hd := by unfold embeddingConstant; exact norm_nonneg _
  have hS : 0 ≤ sobolevNorm d 6 f := by unfold sobolevNorm; exact norm_nonneg _
  have hA := product_L2_le_of_sup d (directional d j v f) (directional d k v g)
    (embeddingConstant d 3 hd * (2 * Real.pi) ^ j * sobolevNorm d 6 f)
    (directional_sup_le_H6 d j hd hj v hv f)
  have hB := mul_le_mul_of_nonneg_left (directional_L2_le_H6 d k hk v hv g)
    (mul_nonneg (mul_nonneg hC (by positivity : 0 ≤ (2 * Real.pi) ^ j)) hS)
  have harith (A B C p : ℝ) : (C * p ^ j * A) * (p ^ k * B) =
      C * p ^ (j+k) * A * B := by rw [pow_add]; ring
  exact hA.trans (hB.trans_eq (harith _ _ _ _))

theorem product_directional_L2_le (d j k : ℕ) (hd : (d : ℝ) < 2 * 3) (hjk : j+k ≤ 6)
    (v : Domain d) (hv : ‖v‖ ≤ 1) (f g : 𝓢(Domain d, ℂ)) :
    ‖(product d (directional d j v f) (directional d k v g)).toLp 2‖ ≤
      embeddingConstant d 3 hd * (2 * Real.pi) ^ (j+k) *
        sobolevNorm d 6 f * sobolevNorm d 6 g := by
  by_cases hj : j ≤ 3
  · exact product_directional_L2_le_left d j k hd hj (by omega) v hv f g
  · have he : product d (directional d j v f) (directional d k v g) =
        product d (directional d k v g) (directional d j v f) := by
      ext x
      simp [mul_comm]
    rw [he]
    have h := product_directional_L2_le_left d k j hd (by omega) (by omega) v hv g f
    rw [Nat.add_comm k j] at h
    convert h using 1; ring

theorem directional_product_L2_le (d n : ℕ) (hd : (d : ℝ) < 2 * 3) (hn : n ≤ 6)
    (v : Domain d) (hv : ‖v‖ ≤ 1) (f g : 𝓢(Domain d, ℂ)) :
    ‖(directional d n v (product d f g)).toLp 2‖ ≤
      2 ^ n * (embeddingConstant d 3 hd * (2 * Real.pi) ^ n *
        sobolevNorm d 6 f * sobolevNorm d 6 g) := by
  rw [directional_product]
  change ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume
    (∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) •
      product d (directional d j v f) (directional d (n-j) v g))‖ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1),
        ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume ((n.choose j : ℂ) •
          product d (directional d j v f) (directional d (n-j) v g))‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
        ‖(product d (directional d j v f) (directional d (n-j) v g)).toLp 2‖ := by
      simp only [map_smul, norm_smul, Complex.norm_natCast, SchwartzMap.toLpCLM_apply]
    _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
        (embeddingConstant d 3 hd * (2 * Real.pi) ^ n *
          sobolevNorm d 6 f * sobolevNorm d 6 g) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j ≤ n := by simpa using (Finset.mem_range.1 hj)
      have h := product_directional_L2_le d j (n-j) hd (by omega) v hv f g
      rw [Nat.add_sub_of_le hjn] at h
      exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)
    _ = _ := by
      rw [← Finset.sum_mul]
      congr 1
      exact_mod_cast Nat.sum_range_choose n

/-- A concrete algebra constant, obtained by Leibniz, Plancherel and the Sobolev embedding. -/
theorem sobolevNorm_six_product (d : ℕ) (hd : (d : ℝ) < 2 * 3) (f g : 𝓢(Domain d, ℂ)) :
    sobolevNorm d 6 (product d f g) ≤
      (((d : ℝ) + 1) ^ 2 * (1 + 64 * d) * embeddingConstant d 3 hd) *
        sobolevNorm d 6 f * sobolevNorm d 6 g := by
  have hzero : ‖(product d f g).toLp 2‖ ≤
      embeddingConstant d 3 hd * sobolevNorm d 6 f * sobolevNorm d 6 g := by
    simpa only [directional, LineDeriv.iteratedLineDerivOp_fin_zero, pow_zero, one_mul,
      mul_one] using directional_product_L2_le d 0 hd (by omega)
      0 (by simp) f g
  have hsix (i : Fin d) :
      ‖(directional d 6 (EuclideanSpace.single i 1) (product d f g)).toLp 2‖ ≤
        64 * (embeddingConstant d 3 hd * (2 * Real.pi) ^ 6 *
          sobolevNorm d 6 f * sobolevNorm d 6 g) := by
    have h := directional_product_L2_le d 6 hd (by omega)
      (EuclideanSpace.single i 1) (by simp) f g
    rw [show (2 : ℝ) ^ 6 = 64 by norm_num] at h
    exact h
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin d))) => hsix i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hp : (2 * Real.pi) ^ (-6 : ℤ) * (2 * Real.pi) ^ (6 : ℕ) = 1 := by
    rw [show (-6 : ℤ) = -(6 : ℤ) from rfl, zpow_neg]
    exact inv_mul_cancel₀ (by positivity)
  have harith (D C A B p r : ℝ) (hpr : r * p = 1) :
      (D + 1) ^ 2 * (C*A*B + r*(D*(64*(C*p*A*B)))) =
      ((D + 1) ^ 2 * (1 + 64*D) * C) * A * B := by
    linear_combination ((D + 1) ^ 2 * (64*D) * C * A * B) * hpr
  have hA := sobolevNorm_six_le_pure_derivatives d (product d f g)
  have hB := mul_le_mul_of_nonneg_left
    (add_le_add hzero (mul_le_mul_of_nonneg_left hsum
      (by positivity : 0 ≤ (2 * Real.pi) ^ (-6 : ℤ))))
    (sq_nonneg ((d : ℝ) + 1))
  exact hA.trans (hB.trans_eq (harith _ _ _ _ _ _ hp))

/-- The fixed four-dimensional `H⁶` algebra estimate used in the packet energy argument. -/
theorem four_dimensional_H6_algebra (f g : 𝓢(Domain 4, ℂ)) :
    sobolevNorm 4 6 (product 4 f g) ≤
      (6425 * embeddingConstant 4 3 (by norm_num)) *
        sobolevNorm 4 6 f * sobolevNorm 4 6 g := by
  convert sobolevNorm_six_product 4 (by norm_num) f g using 1; norm_num

end EulerSobolevProducts

end

-- Component: SobolevTransport.lean

section

/-!
The fixed-order transport commutator estimate.
-/

namespace EulerSobolevTransport

open MeasureTheory FourierTransform EulerSobolev EulerSobolevProducts
open scoped SchwartzMap ENNReal ContDiff LineDeriv


theorem directional_sup_le_H5 (d j : ℕ) (hd : (d : ℝ) < 2 * 3) (hj : j ≤ 2)
    (v : Domain d) (hv : ‖v‖ ≤ 1) (f : 𝓢(Domain d, ℂ)) (x : Domain d) :
    ‖directional d j v f x‖ ≤
      embeddingConstant d 3 hd * (2 * Real.pi) ^ j * sobolevNorm d 5 f := by
  have hC : 0 ≤ embeddingConstant d 3 hd := norm_nonneg _
  have hS : 0 ≤ sobolevNorm d (3+j) f := norm_nonneg _
  have hb := sobolevNorm_iteratedLineDeriv_le d j 3 f (fun _ : Fin j => v)
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hb
  have hvp : ‖v‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have hs : sobolevNorm d (3 + j) f ≤ sobolevNorm d 5 f :=
    sobolevNorm_mono d (by exact_mod_cast (show 3 + j ≤ 5 by omega)) f
  calc
    _ ≤ embeddingConstant d 3 hd * sobolevNorm d 3 (directional d j v f) :=
      norm_apply_le_sobolevNorm d 3 hd _ x
    _ ≤ embeddingConstant d 3 hd *
        ((2 * Real.pi) ^ j * ‖v‖ ^ j * sobolevNorm d (3 + j) f) :=
      mul_le_mul_of_nonneg_left hb hC
    _ ≤ embeddingConstant d 3 hd * ((2 * Real.pi) ^ j * 1 * sobolevNorm d 5 f) := by
      gcongr
    _ = _ := by ring

theorem directional_L2_le_H5 (d j : ℕ) (hj : j ≤ 5) (v : Domain d) (hv : ‖v‖ ≤ 1)
    (f : 𝓢(Domain d, ℂ)) :
    ‖(directional d j v f).toLp 2‖ ≤ (2 * Real.pi) ^ j * sobolevNorm d 5 f := by
  have hvp : ‖v‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg _) hv
  have hS : 0 ≤ sobolevNorm d j f := norm_nonneg _
  have hmono : sobolevNorm d j f ≤ sobolevNorm d 5 f :=
    sobolevNorm_mono d (s := (j : ℝ)) (t := 5) (by exact_mod_cast hj) f
  calc
    _ ≤ (2 * Real.pi) ^ j * ‖v‖ ^ j * sobolevNorm d j f := directional_L2_le d j v f
    _ ≤ (2 * Real.pi) ^ j * 1 * sobolevNorm d 5 f := by gcongr
    _ = _ := by ring

attribute [local irreducible] sobolevNorm embeddingConstant

theorem product_directional_L2_H5_left (d j k : ℕ) (hd : (d : ℝ) < 2 * 3)
    (hj : j ≤ 2) (hk : k ≤ 5) (v : Domain d) (hv : ‖v‖ ≤ 1)
    (f g : 𝓢(Domain d, ℂ)) :
    ‖(product d (directional d j v f) (directional d k v g)).toLp 2‖ ≤
      embeddingConstant d 3 hd * (2 * Real.pi) ^ (j+k) *
        sobolevNorm d 5 f * sobolevNorm d 5 g := by
  have hC : 0 ≤ embeddingConstant d 3 hd := by unfold embeddingConstant; exact norm_nonneg _
  have hS : 0 ≤ sobolevNorm d 5 f := by unfold sobolevNorm; exact norm_nonneg _
  have hA := product_L2_le_of_sup d (directional d j v f) (directional d k v g)
    (embeddingConstant d 3 hd * (2 * Real.pi) ^ j * sobolevNorm d 5 f)
    (directional_sup_le_H5 d j hd hj v hv f)
  have hB := mul_le_mul_of_nonneg_left (directional_L2_le_H5 d k hk v hv g)
    (mul_nonneg (mul_nonneg hC (by positivity : 0 ≤ (2 * Real.pi) ^ j)) hS)
  have harith (A B C p : ℝ) : (C * p ^ j * A) * (p ^ k * B) =
      C * p ^ (j+k) * A * B := by rw [pow_add]; ring
  exact hA.trans (hB.trans_eq (harith _ _ _ _))

theorem product_directional_L2_H5 (d j k : ℕ) (hd : (d : ℝ) < 2 * 3) (hjk : j+k ≤ 5)
    (v : Domain d) (hv : ‖v‖ ≤ 1) (f g : 𝓢(Domain d, ℂ)) :
    ‖(product d (directional d j v f) (directional d k v g)).toLp 2‖ ≤
      embeddingConstant d 3 hd * (2 * Real.pi) ^ (j+k) *
        sobolevNorm d 5 f * sobolevNorm d 5 g := by
  by_cases hj : j ≤ 2
  · exact product_directional_L2_H5_left d j k hd hj (by omega) v hv f g
  · have he : product d (directional d j v f) (directional d k v g) =
        product d (directional d k v g) (directional d j v f) := by
      ext x
      simp [mul_comm]
    rw [he]
    have h := product_directional_L2_H5_left d k j hd (by omega) (by omega) v hv g f
    rw [Nat.add_comm k j] at h
    convert h using 1; ring

/-- The actual commutator of an iterated directional derivative with multiplication. -/
noncomputable def commutator (d n : ℕ) (v : Domain d) (b h : 𝓢(Domain d, ℂ)) :
    𝓢(Domain d, ℂ) :=
  directional d n v (product d b h) - product d b (directional d n v h)

theorem directional_succ_right (d n : ℕ) (v : Domain d) (f : 𝓢(Domain d, ℂ)) :
    directional d (n+1) v f = directional d n v (directional d 1 v f) := by
  simp [directional, LineDeriv.iteratedLineDerivOp_succ_right, Fin.init_def]

theorem commutator_expansion (d n : ℕ) (v : Domain d) (b h : 𝓢(Domain d, ℂ)) :
    commutator d n v b h = ∑ j ∈ Finset.range n, (n.choose (j+1) : ℂ) •
      product d (directional d j v (directional d 1 v b)) (directional d (n-(j+1)) v h) := by
  unfold commutator
  rw [directional_product, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, directional,
    LineDeriv.iteratedLineDerivOp_fin_zero, Nat.sub_zero, one_smul, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  exact directional_succ_right d j v b

theorem sum_choose_successors_le (n : ℕ) :
    (∑ j ∈ Finset.range n, (n.choose (j+1) : ℝ)) ≤ 2 ^ n := by
  have h : (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ)) = 2 ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  rw [Finset.sum_range_succ'] at h
  simp only [Nat.choose_zero_right, Nat.cast_one] at h
  linarith

/--
No derivative is lost in the fixed-order transport commutator: after removing
the top term, one derivative falls on `b`, leaving a total of at most five.
-/
theorem transport_commutator_L2 (d n : ℕ) (hd : (d : ℝ) < 2 * 3) (hn : n ≤ 6)
    (v : Domain d) (hv : ‖v‖ ≤ 1) (b h : 𝓢(Domain d, ℂ)) :
    ‖(commutator d n v b h).toLp 2‖ ≤
      2 ^ n * (embeddingConstant d 3 hd * (2 * Real.pi) ^ (n-1) *
        sobolevNorm d 5 (directional d 1 v b) * sobolevNorm d 5 h) := by
  rw [commutator_expansion]
  change ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume
    (∑ j ∈ Finset.range n, (n.choose (j+1) : ℂ) •
      product d (directional d j v (directional d 1 v b)) (directional d (n-(j+1)) v h))‖ ≤ _
  rw [map_sum]
  calc
    _ ≤ ∑ j ∈ Finset.range n,
        ‖SchwartzMap.toLpCLM ℂ ℂ 2 volume ((n.choose (j+1) : ℂ) •
          product d (directional d j v (directional d 1 v b))
            (directional d (n-(j+1)) v h))‖ := norm_sum_le _ _
    _ = ∑ j ∈ Finset.range n, (n.choose (j+1) : ℝ) *
        ‖(product d (directional d j v (directional d 1 v b))
          (directional d (n-(j+1)) v h)).toLp 2‖ := by
      simp only [map_smul, norm_smul, Complex.norm_natCast, SchwartzMap.toLpCLM_apply]
    _ ≤ ∑ j ∈ Finset.range n, (n.choose (j+1) : ℝ) *
        (embeddingConstant d 3 hd * (2 * Real.pi) ^ (n-1) *
          sobolevNorm d 5 (directional d 1 v b) * sobolevNorm d 5 h) := by
      apply Finset.sum_le_sum
      intro j hj
      have hjn : j < n := Finset.mem_range.1 hj
      have he : j + (n-(j+1)) = n-1 := by omega
      have hbound := product_directional_L2_H5 d j (n-(j+1)) hd (by omega) v hv
        (directional d 1 v b) h
      rw [he] at hbound
      exact mul_le_mul_of_nonneg_left hbound (Nat.cast_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      apply mul_le_mul_of_nonneg_right (sum_choose_successors_le n)
      unfold embeddingConstant sobolevNorm
      positivity

end EulerSobolevTransport

end

section

/-! The Fourier H³ norm is controlled by genuine third directional derivatives in L². -/

namespace EulerSobolevDerivativeNorm

open MeasureTheory FourierTransform EulerSobolev EulerSobolevProducts
open scoped SchwartzMap ENNReal ContDiff LineDeriv


theorem norm_le_sum_coordinates (d : ℕ) (ξ : Domain d) : ‖ξ‖ ≤ ∑ i, ‖ξ i‖ := by
  have he : (∑ i : Fin d, EuclideanSpace.single i (ξ i)) = ξ := by
    ext j
    simp
  calc
    ‖ξ‖ = ‖∑ i : Fin d, EuclideanSpace.single i (ξ i)‖ := by rw [he]
    _ ≤ ∑ i : Fin d, ‖EuclideanSpace.single i (ξ i)‖ := norm_sum_le _ _
    _ = _ := by simp

/-- The operator norm of a derivative tensor is bounded by the sum of its coordinate entries. -/
theorem multilinear_norm_le_coordinate_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (d n : ℕ) (T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Domain d) F) :
    ‖T‖ ≤ ∑ w : Fin n → Fin d,
      ‖T (fun j => EuclideanSpace.single (w j) 1)‖ := by
  apply ContinuousMultilinearMap.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro m
  have hm (j : Fin n) : (∑ i : Fin d, (m j i) • EuclideanSpace.single i (1 : ℝ)) = m j := by
    ext i
    simp [Pi.single_apply, mul_ite]
  have hexpand : T m = ∑ w : Fin n → Fin d,
      T (fun j => (m j (w j)) • EuclideanSpace.single (w j) (1 : ℝ)) := by
    change T.toMultilinearMap m = ∑ w : Fin n → Fin d,
      T.toMultilinearMap (fun j => (m j (w j)) • EuclideanSpace.single (w j) (1 : ℝ))
    have h := T.toMultilinearMap.map_sum
      (fun (j : Fin n) (i : Fin d) => (m j i) • EuclideanSpace.single i (1 : ℝ))
    simpa only [hm] using h
  rw [hexpand]
  calc
    _ ≤ ∑ w : Fin n → Fin d,
        ‖T (fun j => (m j (w j)) • EuclideanSpace.single (w j) (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ w : Fin n → Fin d, (∏ j, ‖m j (w j)‖) *
        ‖T (fun j => EuclideanSpace.single (w j) (1 : ℝ))‖ := by
      apply Finset.sum_congr rfl
      intro w _
      rw [T.map_smul_univ, norm_smul, norm_prod]
    _ ≤ ∑ w : Fin n → Fin d, (∏ j, ‖m j‖) *
        ‖T (fun j => EuclideanSpace.single (w j) (1 : ℝ))‖ := by
      apply Finset.sum_le_sum
      intro w _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => PiLp.norm_apply_le (m j) (w j))
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem besselWeight_one_le_coordinate_sum (d : ℕ) (ξ : Domain d) :
    besselWeight d 1 ξ ≤ 1 + ∑ i, ‖ξ i‖ := by
  have h : besselWeight d 1 ξ ≤ 1 + ‖ξ‖ := by
    unfold besselWeight
    rw [← Real.sqrt_eq_rpow]
    apply (Real.sqrt_le_left (by positivity)).2
    nlinarith [norm_nonneg ξ]
  exact h.trans (by linarith [norm_le_sum_coordinates d ξ])

theorem besselWeight_three_le_pure_three (d : ℕ) (ξ : Domain d) :
    besselWeight d 3 ξ ≤ ((d : ℝ) + 1) ^ 2 * (1 + ∑ i, ‖ξ i‖ ^ 3) := by
  let a : Option (Fin d) → ℝ := fun i => match i with
    | none => 1
    | some i => ‖ξ i‖
  have ha : ∀ i ∈ (Finset.univ : Finset (Option (Fin d))), 0 ≤ a i := by
    intro i _
    cases i <;> simp only [a] <;> positivity
  have h := pow_sum_le_card_mul_sum_pow ha 2
  have he : besselWeight d 3 ξ = (besselWeight d 1 ξ) ^ 3 := by
    unfold besselWeight
    rw [← Real.rpow_mul_natCast (by positivity)]
    congr 1
    norm_num
  rw [he]
  apply (pow_le_pow_left₀ (besselWeight_pos d 1 ξ).le
    (besselWeight_one_le_coordinate_sum d ξ) 3).trans
  simpa [a, Fintype.sum_option] using h

theorem sobolevNorm_three_le_pure_derivatives (d : ℕ) (f : 𝓢(Domain d, ℂ)) :
    sobolevNorm d 3 f ≤ ((d : ℝ) + 1) ^ 2 *
      (‖f.toLp 2‖ + (2 * Real.pi) ^ (-3 : ℤ) *
        ∑ i : Fin d, ‖(directional d 3 (EuclideanSpace.single i 1) f).toLp 2‖) := by
  let g : Option (Fin d) → 𝓢(Domain d, ℂ) := fun i => match i with
    | none => 𝓕 f
    | some i => ((2 * Real.pi) ^ (-3 : ℤ) : ℝ) •
        𝓕 (directional d 3 (EuclideanSpace.single i 1) f)
  have hpoint (ξ : Domain d) :
      ‖weightedFourier d 3 f ξ‖ ≤ ((d : ℝ) + 1) ^ 2 * ∑ i, ‖g i ξ‖ := by
    rw [weightedFourier_apply, norm_smul, Real.norm_of_nonneg (besselWeight_pos d 3 ξ).le]
    have hg : ∑ i, ‖g i ξ‖ = (1 + ∑ i, ‖ξ i‖ ^ 3) * ‖𝓕 f ξ‖ := by
      rw [Fintype.sum_option]
      simp only [g, smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-3 : ℤ)),
        fourier_directional_norm, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      have hp : (2 * Real.pi) ^ (-3 : ℤ) * (2 * Real.pi) ^ (3 : ℕ) = 1 := by
        rw [show (-3 : ℤ) = -(3 : ℤ) from rfl, zpow_neg]
        exact inv_mul_cancel₀ (by positivity)
      simp_rw [← mul_assoc, hp, one_mul]
      rw [add_mul, one_mul, Finset.sum_mul]
    rw [hg]
    nlinarith [mul_le_mul_of_nonneg_right (besselWeight_three_le_pure_three d ξ) (norm_nonneg (𝓕 f ξ))]
  have h := normLp_le_sum d (weightedFourier d 3 f) g (((d : ℝ) + 1) ^ 2)
    (sq_nonneg _) hpoint
  have hnorm : ∑ i, ‖(g i).toLp 2‖ = ‖f.toLp 2‖ +
      (2 * Real.pi) ^ (-3 : ℤ) * ∑ i : Fin d,
        ‖(directional d 3 (EuclideanSpace.single i 1) f).toLp 2‖ := by
    rw [Fintype.sum_option]
    simp only [g]
    change ‖(𝓕 f).toLp 2‖ + ∑ i,
      ‖SchwartzMap.toLpCLM ℝ ℂ 2 volume (((2 * Real.pi) ^ (-3 : ℤ)) •
        𝓕 (directional d 3 (EuclideanSpace.single i 1) f))‖ = _
    simp only [map_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-3 : ℤ)),
      SchwartzMap.toLpCLM_apply, SchwartzMap.norm_fourier_toL2_eq, Finset.mul_sum]
  rw [hnorm] at h
  exact h

/-- Four-dimensional Sobolev embedding stated solely with actual L² derivative norms. -/
theorem pointwise_le_L2_third_derivatives (f : 𝓢(Domain 4, ℂ)) (x : Domain 4) :
    ‖f x‖ ≤ embeddingConstant 4 3 (by norm_num) * 25 *
      (‖f.toLp 2‖ + (2 * Real.pi) ^ (-3 : ℤ) *
        ∑ i : Fin 4, ‖(directional 4 3 (EuclideanSpace.single i 1) f).toLp 2‖) := by
  have hA := norm_apply_le_sobolevNorm 4 3 (by norm_num) f x
  have hB := mul_le_mul_of_nonneg_left (sobolevNorm_three_le_pure_derivatives 4 f)
    (show 0 ≤ embeddingConstant 4 3 (by norm_num) from norm_nonneg _)
  refine hA.trans (hB.trans_eq ?_)
  norm_num
  ring

end EulerSobolevDerivativeNorm

end

section

/-! Measure-preserving Euclidean coordinates and the actual L² bridge to the cylinder. -/

namespace EulerCylinderCoordinates

open MeasureTheory EulerSobolev EulerLiftedGradientSpace EulerMetricTransport
open scoped ContDiff ENNReal NNReal Topology SchwartzMap


/-- Euclidean coordinate zero is the angle; coordinates one through three are spatial. -/
noncomputable def coordinateLinearEquiv : Domain 4 ≃ₗ[ℝ] LiftTangent where
  toFun z := (WithLp.toLp 2 (fun i : Fin 3 => z i.succ), z 0)
  invFun p := WithLp.toLp 2 (Fin.cons p.2 (fun i => p.1 i))
  left_inv z := by
    ext i
    cases i using Fin.cases <;> simp
  right_inv p := by
    apply Prod.ext
    · ext i
      simp
    · simp
  map_add' z w := by
    apply Prod.ext
    · ext i
      simp
    · simp
  map_smul' c z := by
    apply Prod.ext
    · ext i
      simp
    · simp

/-- The coordinate isomorphism, continuous in both directions. -/
noncomputable def coordinateEquiv : Domain 4 ≃L[ℝ] LiftTangent :=
  coordinateLinearEquiv.toContinuousLinearEquiv

@[simp] theorem coordinateEquiv_apply (z : Domain 4) :
    coordinateEquiv z = (WithLp.toLp 2 (fun i : Fin 3 => z i.succ), z 0) := rfl

@[simp] theorem coordinateEquiv_symm_apply (p : LiftTangent) :
    coordinateEquiv.symm p = WithLp.toLp 2 (Fin.cons p.2 (fun i => p.1 i)) := rfl

/-- The coordinate change preserves the genuine product Lebesgue measure exactly. -/
theorem coordinateEquiv_measurePreserving :
    MeasurePreserving coordinateEquiv (volume : Measure (Domain 4))
      ((volume : Measure Vector3).prod (volume : Measure ℝ)) := by
  have h₁ := PiLp.volume_preserving_ofLp (Fin 4)
  have h₂ := volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 0
  have h₃ : MeasurePreserving (Prod.swap : ℝ × (Fin 3 → ℝ) → (Fin 3 → ℝ) × ℝ) :=
    Measure.measurePreserving_swap
  have h₄ := (PiLp.volume_preserving_toLp (Fin 3)).prod (MeasurePreserving.id (μ := volume (α := ℝ)))
  have h := h₄.comp (h₃.comp (h₂.comp h₁))
  convert! h using 1

variable (period : ℝ) [Fact (0 < period)]

/-- A fundamental strip in the real covering space. -/
noncomputable def fundamentalMeasure (a : ℝ) : Measure LiftTangent :=
  (volume : Measure Vector3).prod (volume.restrict (Set.Ioc a (a + period)))

/-- Covering coordinates restricted to one period preserve the cylinder's measure. -/
theorem covering_fundamental_measurePreserving (a : ℝ) :
    MeasurePreserving (coveringMap period) (fundamentalMeasure period a) (liftMeasure period) :=
  (MeasurePreserving.id (μ := (volume : Measure Vector3))).prod (AddCircle.measurePreserving_mk period a)

/-- Euclidean coordinates for the actual quotient covering map. -/
noncomputable def euclideanCover : Domain 4 → LiftDomain period :=
  coveringMap period ∘ coordinateEquiv

/-- Euclidean measure restricted to one fundamental angular strip. -/
noncomputable def stripMeasure (a : ℝ) : Measure (Domain 4) :=
  volume.restrict {z : Domain 4 | z 0 ∈ Set.Ioc a (a + period)}

omit [Fact (0 < period)] in
theorem coordinateEquiv_fundamental_measurePreserving (a : ℝ) :
    MeasurePreserving coordinateEquiv (stripMeasure period a) (fundamentalMeasure period a) := by
  have hm : MeasurableSet ((Set.univ : Set Vector3) ×ˢ Set.Ioc a (a + period)) :=
    MeasurableSet.univ.prod measurableSet_Ioc
  have h := coordinateEquiv_measurePreserving.restrict_preimage hm
  have he : coordinateEquiv ⁻¹' ((Set.univ : Set Vector3) ×ˢ Set.Ioc a (a + period)) =
      {z : Domain 4 | z 0 ∈ Set.Ioc a (a + period)} := by
    ext z
    simp
  rw [he] at h
  simpa only [stripMeasure, fundamentalMeasure, ← Measure.prod_restrict,
    Measure.restrict_univ] using h

theorem euclideanCover_fundamental_measurePreserving (a : ℝ) :
    MeasurePreserving (euclideanCover period) (stripMeasure period a) (liftMeasure period) :=
  (covering_fundamental_measurePreserving period a).comp
    (coordinateEquiv_fundamental_measurePreserving period a)

/-- The fundamental-strip Lᵖ seminorm is exactly the Lᵖ seminorm on the cylinder. -/
theorem eLpNorm_cover {F : Type*} [NormedAddCommGroup F]
    (f : LiftDomain period → F) (hf : AEStronglyMeasurable f (liftMeasure period))
    (a : ℝ) (p : ℝ≥0∞) :
    eLpNorm (f ∘ euclideanCover period) p (stripMeasure period a) =
      eLpNorm f p (liftMeasure period) :=
  eLpNorm_comp_measurePreserving hf (euclideanCover_fundamental_measurePreserving period a)

/-- Square integrability of actual fields transfers to their Euclidean periodic lifts. -/
theorem memLp_cover {F : Type*} [NormedAddCommGroup F]
    (f : LiftDomain period → F) (hf : MemLp f 2 (liftMeasure period)) (a : ℝ) :
    MemLp (f ∘ euclideanCover period) 2 (stripMeasure period a) :=
  hf.comp_measurePreserving (euclideanCover_fundamental_measurePreserving period a)


/-- Six consecutive fundamental strips, retaining the actual Euclidean measures. -/
noncomputable def chartMeasure : Measure (Domain 4) :=
  Measure.sum (fun i : Fin 6 => stripMeasure period (((i : ℝ) - 3) * period))

theorem chartSupport_cover : ({z : EulerSobolev.Domain 4 | |z 0| ≤ 2 * period}) ⊆
    ⋃ i : Fin 6, {z : Domain 4 | z 0 ∈
      Set.Ioc (((i : ℝ)-3)*period) ((((i : ℝ)-3)*period)+period)} := by
  intro z hz
  have hT : 0 < period := Fact.out
  have hz' := abs_le.1 (show |z 0| ≤ 2 * period from hz)
  by_cases h₀ : z 0 ≤ -2 * period
  · apply Set.mem_iUnion.2 ⟨0, ?_⟩
    norm_num
    constructor <;> linarith
  by_cases h₁ : z 0 ≤ -period
  · apply Set.mem_iUnion.2 ⟨1, ?_⟩
    norm_num
    constructor <;> linarith
  by_cases h₂ : z 0 ≤ 0
  · apply Set.mem_iUnion.2 ⟨2, ?_⟩
    norm_num
    constructor <;> linarith
  by_cases h₃ : z 0 ≤ period
  · apply Set.mem_iUnion.2 ⟨3, ?_⟩
    norm_num
    constructor <;> linarith
  · apply Set.mem_iUnion.2 ⟨4, ?_⟩
    norm_num
    constructor <;> linarith

theorem chartSupport_measure_le :
    volume.restrict (({z : EulerSobolev.Domain 4 | |z 0| ≤ 2 * period})) ≤ chartMeasure period :=
  (Measure.restrict_mono_set volume (chartSupport_cover period)).trans Measure.restrict_iUnion_le

/-- The finite chart cover has exactly six times the cylinder measure. -/
theorem euclideanCover_chart_measurePreserving :
    MeasurePreserving (euclideanCover period) (chartMeasure period)
      ((6 : ℝ≥0∞) • liftMeasure period) := by
  have hm := (euclideanCover_fundamental_measurePreserving period 0).measurable
  refine ⟨hm, ?_⟩
  rw [chartMeasure, Measure.sum_fintype, Measure.map_finset_sum' hm.aemeasurable]
  simp only [(euclideanCover_fundamental_measurePreserving period _).map_eq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  exact (Nat.cast_smul_eq_nsmul ℝ≥0∞ 6 (liftMeasure period)).symm

theorem eLpNorm_cover_chart {F : Type*} [NormedAddCommGroup F]
    (f : LiftDomain period → F) (hf : AEStronglyMeasurable f (liftMeasure period)) :
    eLpNorm (f ∘ euclideanCover period) 2 (chartMeasure period) =
      (6 : ℝ≥0∞) ^ (1/2 : ℝ) * eLpNorm f 2 (liftMeasure period) := by
  rw [eLpNorm_comp_measurePreserving (hf.smul_measure _)
    (euclideanCover_chart_measurePreserving period)]
  rw [eLpNorm_smul_measure_of_ne_top (by norm_num)]
  norm_num

/-- A localized lift is controlled by the genuine cylinder norm, with explicit chart multiplicity. -/
theorem eLpNorm_localized_le {F G : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    (f : LiftDomain period → F) (hf : AEStronglyMeasurable f (liftMeasure period))
    (g : Domain 4 → G) (hsupp : Function.support g ⊆ ({z : EulerSobolev.Domain 4 | |z 0| ≤ 2 * period}))
    (B : ℝ≥0) (hb : ∀ z, ‖g z‖ ≤ B * ‖f (euclideanCover period z)‖) :
    eLpNorm g 2 volume ≤ (B : ℝ≥0∞) * (6 : ℝ≥0∞) ^ (1/2 : ℝ) *
      eLpNorm f 2 (liftMeasure period) := by
  rw [← eLpNorm_restrict_eq_of_support_subset hsupp]
  calc
    _ ≤ eLpNorm g 2 (chartMeasure period) := eLpNorm_mono_measure g (chartSupport_measure_le period)
    _ ≤ (B : ℝ≥0∞) * eLpNorm (f ∘ euclideanCover period) 2 (chartMeasure period) :=
      eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (Filter.Eventually.of_forall hb) 2
    _ = _ := by rw [eLpNorm_cover_chart period f hf, mul_assoc]

/-- The localized-lift estimate as an inequality between ordinary real L² norms. -/
theorem localized_L2_le {F : Type*} [NormedAddCommGroup F]
    (f : LiftDomain period → F) (hf : MemLp f 2 (liftMeasure period))
    (g : 𝓢(Domain 4, ℂ)) (hsupp : Function.support g ⊆ ({z : EulerSobolev.Domain 4 | |z 0| ≤ 2 * period}))
    (B : ℝ≥0) (hb : ∀ z, ‖g z‖ ≤ B * ‖f (euclideanCover period z)‖) :
    ‖g.toLp 2‖ ≤ (B : ℝ) * (6 : ℝ) ^ (1/2 : ℝ) * ‖hf.toLp f‖ := by
  have h := eLpNorm_localized_le period f hf.1 g hsupp B hb
  have hfin : (B : ℝ≥0∞) * (6 : ℝ≥0∞) ^ (1/2 : ℝ) *
      eLpNorm f 2 (liftMeasure period) ≠ ⊤ := by
    finiteness
  have hreal := ENNReal.toReal_mono hfin h
  simpa only [SchwartzMap.norm_toLp, Lp.norm_toLp, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ← ENNReal.toReal_rpow, ENNReal.toReal_ofNat] using hreal

end EulerCylinderCoordinates

end

section

/-! Actual derivative-word Sobolev norms on R³ × T and compact localizations. -/

namespace EulerCylinderSobolev

open MeasureTheory EulerSobolev EulerSobolevProducts EulerSobolevDerivativeNorm
open EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
open EulerCylinderCoordinates
open scoped SchwartzMap ENNReal NNReal ContDiff Topology LineDeriv


/-- The four coordinate directions, with angle first and the spatial coordinates following. -/
noncomputable def standardDirection (i : Fin 4) : LiftTangent :=
  coordinateEquiv (EuclideanSpace.single i 1)

@[simp] theorem standardDirection_zero : standardDirection 0 = (0,1) := by
  apply Prod.ext
  · ext i
    simp [standardDirection]
  · simp [standardDirection]

@[simp] theorem standardDirection_succ (i : Fin 3) :
    standardDirection i.succ = (EuclideanSpace.single i 1, 0) := by
  apply Prod.ext
  · ext j
    simp [standardDirection]
  · simp [standardDirection]

variable (period : ℝ)

section Fields

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Ordered actual derivatives on the cylinder; the head is differentiated last. -/
noncomputable def iteratedFieldDerivative : {n : ℕ} → (Fin n → Fin 4) →
    (LiftDomain period → F) → LiftDomain period → F
  | 0, _, f => f
  | _n+1, w, f => fieldDerivative period (standardDirection (w 0))
      (iteratedFieldDerivative (Fin.tail w) f)

@[simp] theorem iteratedFieldDerivative_zero (w : Fin 0 → Fin 4) (f : LiftDomain period → F) :
    iteratedFieldDerivative period w f = f := rfl

@[simp] theorem iteratedFieldDerivative_succ {n : ℕ} (w : Fin (n+1) → Fin 4)
    (f : LiftDomain period → F) :
    iteratedFieldDerivative period w f = fieldDerivative period (standardDirection (w 0))
      (iteratedFieldDerivative period (Fin.tail w) f) := rfl

/-- A concrete norm: the sum of L² norms of all ordered coordinate derivatives up to order `s`. -/
noncomputable def liftSobolevNorm (s : ℕ) (f : LiftDomain period → F)
    [Fact (0 < period)] : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun n => ∑ w : Fin n → Fin 4,
    (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal)

theorem iteratedFieldDerivative_smooth {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (iteratedFieldDerivative period w f) x) := by
  induction n with
  | zero => exact hf
  | succ n ih =>
    exact fieldDerivative_smooth period _ _ (ih (Fin.tail w))

/-- The actual field lifted to Euclidean coordinates centered at a cylinder point. -/
noncomputable def euclideanLift (f : LiftDomain period → F) (x : LiftDomain period) : Domain 4 → F :=
  localFieldLift period f x ∘ coordinateEquiv

theorem euclideanLift_smooth (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    ContDiff ℝ ∞ (euclideanLift period f x) := (hf x).comp coordinateEquiv.contDiff

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem euclideanLift_zero (f : LiftDomain period → F) (x : LiftDomain period) :
    euclideanLift period f x 0 = f x := by
  change localFieldLift period f x (coordinateEquiv 0) = _
  rw [map_zero]
  simp [localFieldLift]

theorem euclideanLift_fieldDerivative (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (v z : Domain 4)
    (x : LiftDomain period) :
    euclideanLift period (fieldDerivative period (coordinateEquiv v) f) x z =
      fderiv ℝ (euclideanLift period f x) z v := by
  have hchain := ((hf x).differentiable (by simp) (coordinateEquiv z)).hasFDerivAt.comp z
    coordinateEquiv.hasFDerivAt
  rw [euclideanLift, localFieldLift_fieldDerivative]
  change fderiv ℝ (localFieldLift period f x) (coordinateEquiv z) (coordinateEquiv v) = _
  rw [show fderiv ℝ (euclideanLift period f x) z =
      (fderiv ℝ (localFieldLift period f x) (coordinateEquiv z)).comp
        coordinateEquiv.toContinuousLinearMap from hchain.fderiv]
  rfl

/-- The word derivative is exactly the corresponding coordinate entry of the Fréchet tensor. -/
theorem euclideanLift_iteratedFieldDerivative {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (x : LiftDomain period) (z : Domain 4) :
    euclideanLift period (iteratedFieldDerivative period w f) x z =
      iteratedFDeriv ℝ n (euclideanLift period f x) z
        (fun j => EuclideanSpace.single (w j) 1) := by
  induction n generalizing z with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, standardDirection,
      euclideanLift_fieldDerivative _ _ (iteratedFieldDerivative_smooth period (Fin.tail w) f hf),
      iteratedFDeriv_succ_apply_left, ← fderiv_continuousMultilinear_apply_const_apply]
    · congr 2
      funext y
      exact ih (Fin.tail w) y
    · exact (euclideanLift_smooth period f hf x).differentiable_iteratedFDeriv
        (show (n : ℕ∞ω) < (∞ : ℕ∞ω) by exact_mod_cast ENat.natCast_lt_top n) z

/-- Tensor operator norms are controlled by the actual coordinate-word derivatives. -/
theorem euclideanLift_tensor_norm_le (n : ℕ) (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) (z : Domain 4) :
    ‖iteratedFDeriv ℝ n (euclideanLift period f x) z‖ ≤
      ∑ w : Fin n → Fin 4, ‖euclideanLift period (iteratedFieldDerivative period w f) x z‖ := by
  have h := multilinear_norm_le_coordinate_sum 4 n (iteratedFDeriv ℝ n (euclideanLift period f x) z)
  simpa only [euclideanLift_iteratedFieldDerivative period _ f hf] using h

/-- Sum of the norms of all coordinate words of one fixed order. -/
noncomputable def wordMagnitude (n : ℕ) (f : LiftDomain period → F) (x : LiftDomain period) : ℝ :=
  ∑ w : Fin n → Fin 4, ‖iteratedFieldDerivative period w f x‖

theorem wordMagnitude_nonneg (n : ℕ) (f : LiftDomain period → F) (x : LiftDomain period) :
    0 ≤ wordMagnitude period n f x := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

/-- The sum of all coordinate derivative magnitudes through a given order. -/
noncomputable def totalMagnitude (s : ℕ) (f : LiftDomain period → F) (x : LiftDomain period) : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun n => wordMagnitude period n f x)

theorem totalMagnitude_nonneg (s : ℕ) (f : LiftDomain period → F) (x : LiftDomain period) :
    0 ≤ totalMagnitude period s f x :=
  Finset.sum_nonneg (fun n _ => wordMagnitude_nonneg period n f x)

theorem wordMagnitude_le_total (s n : ℕ) (hn : n ≤ s) (f : LiftDomain period → F)
    (x : LiftDomain period) : wordMagnitude period n f x ≤ totalMagnitude period s f x :=
  Finset.single_le_sum (fun j _ => wordMagnitude_nonneg period j f x)
    (Finset.mem_range.2 (by omega))

end Fields

section Translations

variable [Fact (0 < period)]
variable {F : Type*} [NormedAddCommGroup F]

/-- Translation of an actual cylinder function. -/
noncomputable def translated (f : LiftDomain period → F) (x : LiftDomain period) :
    LiftDomain period → F := fun y => f (y + x)

theorem eLpNorm_translated (f : LiftDomain period → F)
    (hf : AEStronglyMeasurable f (liftMeasure period)) (x : LiftDomain period) :
    eLpNorm (translated period f x) 2 (liftMeasure period) = eLpNorm f 2 (liftMeasure period) :=
  eLpNorm_comp_measurePreserving hf (measurePreserving_translation period x)

theorem memLp_translated (f : LiftDomain period → F)
    (hf : MemLp f 2 (liftMeasure period)) (x : LiftDomain period) :
    MemLp (translated period f x) 2 (liftMeasure period) :=
  hf.comp_measurePreserving (measurePreserving_translation period x)

variable [NormedSpace ℝ F]

omit [Fact (0 < period)] [NormedAddCommGroup F] [NormedSpace ℝ F] in
theorem euclideanLift_eq_translated_cover (f : LiftDomain period → F)
    (x : LiftDomain period) (z : Domain 4) :
    euclideanLift period f x z = translated period f x (euclideanCover period z) := by
  change f (x.1 + (coordinateEquiv z).1, x.2 + ((coordinateEquiv z).2 : AddCircle period)) =
    f ((coveringMap period (coordinateEquiv z)) + x)
  congr 1
  ext <;> simp [coveringMap, add_comm]

theorem wordMagnitude_memLp (n : ℕ) (f : LiftDomain period → F)
    (hf : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    MemLp (wordMagnitude period n f) 2 (liftMeasure period) :=
  memLp_finsetSum _ (fun w _ => (hf w).norm)

theorem eLpNorm_wordMagnitude_le (n : ℕ) (f : LiftDomain period → F)
    (hf : ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    eLpNorm (wordMagnitude period n f) 2 (liftMeasure period) ≤
      ∑ w : Fin n → Fin 4, eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period) := by
  have he : wordMagnitude period n f = ∑ w : Fin n → Fin 4,
      (fun x => ‖iteratedFieldDerivative period w f x‖) := by
    funext x
    simp [wordMagnitude]
  rw [he]
  simpa only [eLpNorm_norm] using eLpNorm_sum_le
    (fun w (_ : w ∈ (Finset.univ : Finset (Fin n → Fin 4))) => (hf w).1.norm)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)

theorem totalMagnitude_memLp (s : ℕ) (f : LiftDomain period → F)
    (hf : ∀ n ≤ s, ∀ w : Fin n → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    MemLp (totalMagnitude period s f) 2 (liftMeasure period) :=
  memLp_finsetSum _ (fun n hn => wordMagnitude_memLp period n f (hf n (by simpa using Finset.mem_range.1 hn)))

theorem totalMagnitude_L2_le (s : ℕ) (f : LiftDomain period → F)
    (hf : ∀ n ≤ s, ∀ w : Fin n → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    ‖(totalMagnitude_memLp period s f hf).toLp (totalMagnitude period s f)‖ ≤
      liftSobolevNorm period s f := by
  have he : totalMagnitude period s f = ∑ n ∈ Finset.range (s+1), wordMagnitude period n f := by
    funext x
    simp [totalMagnitude]
  have hA : eLpNorm (totalMagnitude period s f) 2 (liftMeasure period) ≤
      ∑ n ∈ Finset.range (s+1), eLpNorm (wordMagnitude period n f) 2 (liftMeasure period) := by
    rw [he]
    exact eLpNorm_sum_le (fun n hn =>
      (wordMagnitude_memLp period n f (hf n (by simpa using Finset.mem_range.1 hn))).1) (by norm_num)
  have hB : (∑ n ∈ Finset.range (s+1), eLpNorm (wordMagnitude period n f) 2 (liftMeasure period)) ≤
      ∑ n ∈ Finset.range (s+1), ∑ w : Fin n → Fin 4,
        eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period) := by
    exact Finset.sum_le_sum (fun n hn => eLpNorm_wordMagnitude_le period n f
      (hf n (by simpa using Finset.mem_range.1 hn)))
  have hfin (n : ℕ) (hn : n ∈ Finset.range (s+1)) :
      (∑ w : Fin n → Fin 4, eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun w _ => (hf n (by simpa using Finset.mem_range.1 hn) w).eLpNorm_ne_top)
  have hreal := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) (hA.trans hB)
  rw [Lp.norm_toLp]
  convert hreal using 1
  rw [ENNReal.toReal_sum hfin]
  apply Finset.sum_congr rfl
  intro n hn
  exact (ENNReal.toReal_sum (fun w _ =>
    (hf n (by simpa using Finset.mem_range.1 hn) w).eLpNorm_ne_top)).symm

end Translations

variable [Fact (0 < period)]

/-- A fixed compact smooth localizer, supported in the chart neighborhood and equal to one at zero. -/
noncomputable def localBump : ContDiffBump (0 : Domain 4) where
  rIn := period
  rOut := 2 * period
  rIn_pos := Fact.out
  rIn_lt_rOut := by have h : 0 < period := Fact.out; linarith

theorem localBump_smooth : ContDiff ℝ ∞ (localBump period) := (localBump period).contDiff

theorem localBump_zero : localBump period 0 = 1 :=
  (localBump period).one_of_mem_closedBall
    (by simpa [localBump] using (show 0 ≤ period from (Fact.out : 0 < period).le))

theorem localBump_support : tsupport (localBump period) ⊆ ({z : EulerSobolev.Domain 4 | |z 0| ≤ 2 * period}) := by
  rw [(localBump period).tsupport_eq]
  intro z hz
  have hnorm : ‖z‖ ≤ 2 * period := by simpa [localBump] using hz
  exact (PiLp.norm_apply_le z 0).trans hnorm

/-- The local bump regarded as a real Schwartz function. -/
noncomputable def bumpSchwartz : 𝓢(Domain 4, ℝ) :=
  (localBump period).hasCompactSupport.toSchwartzMap (localBump_smooth period)

/-- A finite, explicitly defined bound for each derivative of the fixed local bump. -/
noncomputable def bumpBound (j : ℕ) : NNReal :=
  ⟨SchwartzMap.seminorm ℝ 0 j (bumpSchwartz period), apply_nonneg _ _⟩

theorem localBump_derivative_bound (j : ℕ) (z : Domain 4) :
    ‖iteratedFDeriv ℝ j (localBump period) z‖ ≤ bumpBound period j :=
  SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ (bumpSchwartz period) j z

/-- Finite Leibniz coefficient controlling localization at derivative order `n`. -/
noncomputable def bumpCoefficient (n : ℕ) : NNReal :=
  Finset.sum (Finset.range (n+1)) (fun j => (n.choose j : ℝ≥0) * bumpBound period j)

/-- An actual compactly supported localization of an arbitrary smooth cylinder field. -/
noncomputable def localized (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) : 𝓢(Domain 4, ℂ) :=
  ((localBump period).hasCompactSupport.smul_right (f' := euclideanLift period f x)).toSchwartzMap
    ((localBump_smooth period).smul (euclideanLift_smooth period f hf x))

@[simp] theorem localized_apply (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) (z : Domain 4) :
    localized period f hf x z = localBump period z • euclideanLift period f x z := rfl

theorem localized_zero (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    localized period f hf x 0 = f x := by
  rw [localized_apply, localBump_zero, one_smul, euclideanLift_zero]

theorem localized_tsupport (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    tsupport (localized period f hf x) ⊆ ({z : EulerSobolev.Domain 4 | |z 0| ≤ 2 * period}) :=
  (tsupport_smul_subset_left (localBump period) (euclideanLift period f x)).trans
    (localBump_support period)

/-- The actual Leibniz rule controls every localized derivative by cylinder derivative words. -/
theorem localized_tensor_norm_le (n : ℕ) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) (z : Domain 4) :
    ‖iteratedFDeriv ℝ n (localized period f hf x) z‖ ≤
      bumpCoefficient period n * translated period (totalMagnitude period n f) x
        (euclideanCover period z) := by
  have hA := norm_iteratedFDeriv_smul_le (localBump_smooth period)
    (euclideanLift_smooth period f hf x) z (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  apply hA.trans
  change (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
    ‖iteratedFDeriv ℝ j (localBump period) z‖ *
      ‖iteratedFDeriv ℝ (n-j) (euclideanLift period f x) z‖) ≤ _
  have hB (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      ‖iteratedFDeriv ℝ (n-j) (euclideanLift period f x) z‖ ≤
        translated period (totalMagnitude period n f) x (euclideanCover period z) := by
    have hT := euclideanLift_tensor_norm_le period (n-j) f hf x z
    simp only [euclideanLift_eq_translated_cover, translated] at hT
    exact hT.trans (wordMagnitude_le_total period n (n-j) (by omega) f _)
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), ((n.choose j : ℝ) * bumpBound period j) *
        translated period (totalMagnitude period n f) x (euclideanCover period z) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (localBump_derivative_bound period j z) (Nat.cast_nonneg _))
        (hB j hj) (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (bumpBound period j).coe_nonneg)
    _ = _ := by simp only [bumpCoefficient, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_natCast,
      Finset.sum_mul]

/-- Each pure directional derivative of the localization has the same chart support. -/
theorem directional_localized_support (n : ℕ) (i : Fin 4) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    Function.support (directional 4 n (EuclideanSpace.single i 1) (localized period f hf x)) ⊆
      ({z : EulerSobolev.Domain 4 | |z 0| ≤ 2 * period}) := by
  have he : (directional 4 n (EuclideanSpace.single i 1) (localized period f hf x) :
      Domain 4 → ℂ) = (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin n => Domain 4) ℂ =>
        T (fun _ => EuclideanSpace.single i 1)) ∘ iteratedFDeriv ℝ n (localized period f hf x) := by
    funext z
    exact SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv
  rw [he]
  exact subset_closure.trans ((tsupport_comp_subset (by simp) _).trans
    ((tsupport_iteratedFDeriv_subset n).trans (localized_tsupport period f hf x)))

/-- Every localized pure derivative is controlled by the actual cylinder derivative L² sum. -/
theorem localized_directional_L2_le (n : ℕ) (i : Fin 4) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ n, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖(directional 4 n (EuclideanSpace.single i 1) (localized period f hf x)).toLp 2‖ ≤
      (bumpCoefficient period n : ℝ) * (6 : ℝ) ^ (1/2 : ℝ) * liftSobolevNorm period n f := by
  let q := totalMagnitude period n f
  have hq : MemLp q 2 (liftMeasure period) := totalMagnitude_memLp period n f hfL2
  have hqt := memLp_translated period q hq x
  have hb (z : Domain 4) :
      ‖directional 4 n (EuclideanSpace.single i 1) (localized period f hf x) z‖ ≤
        (bumpCoefficient period n : ℝ) * ‖translated period q x (euclideanCover period z)‖ := by
    rw [directional, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
    have hA := (iteratedFDeriv ℝ n (localized period f hf x) z).le_opNorm
      (fun _ : Fin n => EuclideanSpace.single i (1 : ℝ))
    simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at hA
    have hB := localized_tensor_norm_le period n f hf x z
    change _ ≤ (bumpCoefficient period n : ℝ) * ‖totalMagnitude period n f (_ + x)‖
    rw [Real.norm_of_nonneg (totalMagnitude_nonneg period n f _)]
    exact hA.trans hB
  have hA := localized_L2_le period (translated period q x) hqt
    (directional 4 n (EuclideanSpace.single i 1) (localized period f hf x))
    (directional_localized_support period n i f hf x) (bumpCoefficient period n) hb
  have hnorm : ‖hqt.toLp (translated period q x)‖ = ‖hq.toLp q‖ := by
    simp only [Lp.norm_toLp, eLpNorm_translated period q hq.1]
  rw [hnorm] at hA
  exact hA.trans (mul_le_mul_of_nonneg_left (totalMagnitude_L2_le period n f hfL2)
    (mul_nonneg (bumpCoefficient period n).coe_nonneg (Real.rpow_nonneg (by norm_num) _)))

theorem liftSobolevNorm_nonneg {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (s : ℕ) (f : LiftDomain period → F) : 0 ≤ liftSobolevNorm period s f :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))

theorem liftSobolevNorm_mono {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {s t : ℕ} (hst : s ≤ t) (f : LiftDomain period → F) :
    liftSobolevNorm period s f ≤ liftSobolevNorm period t f := by
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
  intro n _ _
  exact Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)

/-- A concrete finite embedding constant depending only on the circle period. -/
noncomputable def cylinderEmbeddingConstant : ℝ :=
  embeddingConstant 4 3 (by norm_num) * 25 * (6 : ℝ) ^ (1/2 : ℝ) *
    ((bumpCoefficient period 0 : ℝ) + (2 * Real.pi) ^ (-3 : ℤ) * 4 * bumpCoefficient period 3)

theorem cylinderEmbeddingConstant_nonneg : 0 ≤ cylinderEmbeddingConstant period := by
  unfold cylinderEmbeddingConstant
  have hc : 0 ≤ embeddingConstant 4 3 (by norm_num) := norm_nonneg _
  positivity

/-- Genuine H³ to L∞ embedding on R³ × T for arbitrary smooth fields with square-integrable derivatives. -/
theorem cylinder_pointwise_le_H3 (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 3, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖f x‖ ≤ cylinderEmbeddingConstant period * liftSobolevNorm period 3 f := by
  have hbase := localized_directional_L2_le period 0 0 f hf
    (fun j hj => hfL2 j (by omega)) x
  have he : directional 4 0 (EuclideanSpace.single 0 1) (localized period f hf x) =
      localized period f hf x := by ext z; simp [directional]
  rw [he] at hbase
  have hbase' := hbase.trans (mul_le_mul_of_nonneg_left
    (liftSobolevNorm_mono period (show 0 ≤ 3 by omega) f)
    (mul_nonneg (bumpCoefficient period 0).coe_nonneg (Real.rpow_nonneg (by norm_num) _)))
  have hthird : (∑ i : Fin 4,
      ‖(directional 4 3 (EuclideanSpace.single i 1) (localized period f hf x)).toLp 2‖) ≤
        4 * ((bumpCoefficient period 3 : ℝ) * (6 : ℝ) ^ (1/2 : ℝ) * liftSobolevNorm period 3 f) := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) =>
      localized_directional_L2_le period 3 i f hf hfL2 x)
  have hA := pointwise_le_L2_third_derivatives (localized period f hf x) 0
  rw [localized_zero] at hA
  have hB := add_le_add hbase' (mul_le_mul_of_nonneg_left hthird
    (zpow_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi) (-3 : ℤ)))
  have hC := mul_le_mul_of_nonneg_left hB
    (mul_nonneg (show 0 ≤ embeddingConstant 4 3 (by norm_num) from norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 25))
  refine hA.trans (hC.trans_eq ?_)
  unfold cylinderEmbeddingConstant
  ring

section WordComposition
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fact (0 < period)] in
/-- Composing two actual derivative words gives a word of the combined length. -/
theorem iteratedFieldDerivative_comp_exists {m n : ℕ} (v : Fin n → Fin 4)
    (w : Fin m → Fin 4) (f : LiftDomain period → F) :
    ∃ u : Fin (m+n) → Fin 4, iteratedFieldDerivative period v
      (iteratedFieldDerivative period w f) = iteratedFieldDerivative period u f := by
  induction n with
  | zero => exact ⟨w, rfl⟩
  | succ n ih =>
    obtain ⟨u, hu⟩ := ih (Fin.tail v)
    refine ⟨Fin.cons (v 0) u, ?_⟩
    simp only [iteratedFieldDerivative_succ, Fin.cons_zero, Fin.tail_cons, hu]

theorem word_L2_le_liftSobolevNorm {s n : ℕ} (hn : n ≤ s) (w : Fin n → Fin 4)
    (f : LiftDomain period → F) :
    (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal ≤
      liftSobolevNorm period s f := by
  have hA : (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal ≤
      ∑ v : Fin n → Fin 4, (eLpNorm (iteratedFieldDerivative period v f) 2 (liftMeasure period)).toReal :=
    Finset.single_le_sum (f := fun v : Fin n → Fin 4 =>
      (eLpNorm (iteratedFieldDerivative period v f) 2 (liftMeasure period)).toReal)
      (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_univ w)
  have hB : (∑ v : Fin n → Fin 4,
      (eLpNorm (iteratedFieldDerivative period v f) 2 (liftMeasure period)).toReal) ≤
        liftSobolevNorm period s f :=
    Finset.single_le_sum (s := Finset.range (s+1)) (a := n)
      (f := fun j => ∑ v : Fin j → Fin 4,
        (eLpNorm (iteratedFieldDerivative period v f) 2 (liftMeasure period)).toReal)
      (fun _ _ => Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg))
      (Finset.mem_range.2 (by omega))
  exact hA.trans hB

theorem word_memLp {s m n : ℕ} (h : m+n ≤ s) (v : Fin n → Fin 4) (w : Fin m → Fin 4)
    (f : LiftDomain period → F)
    (hfL2 : ∀ j ≤ s, ∀ u : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period v (iteratedFieldDerivative period w f)) 2
      (liftMeasure period) := by
  obtain ⟨u, hu⟩ := iteratedFieldDerivative_comp_exists period v w f
  rw [hu]
  exact hfL2 (m+n) h u

theorem word_H3_le_H6 {m : ℕ} (hm : m ≤ 3) (w : Fin m → Fin 4)
    (f : LiftDomain period → F) :
    liftSobolevNorm period 3 (iteratedFieldDerivative period w f) ≤
      85 * liftSobolevNorm period 6 f := by
  have hA : (∑ n ∈ Finset.range (3+1), ∑ v : Fin n → Fin 4,
      (eLpNorm (iteratedFieldDerivative period v (iteratedFieldDerivative period w f)) 2
        (liftMeasure period)).toReal) ≤
      ∑ n ∈ Finset.range (3+1), ∑ _v : Fin n → Fin 4, liftSobolevNorm period 6 f := by
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨u, hu⟩ := iteratedFieldDerivative_comp_exists period v w f
    rw [hu]
    exact word_L2_le_liftSobolevNorm period (by have := Finset.mem_range.1 hn; omega) u f
  apply hA.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Finset.sum_range_succ]
  ring

end WordComposition

/-- Uniform control of any derivative word of order at most three by the H⁶ norm. -/
theorem cylinder_word_pointwise_le_H6 {m : ℕ} (hm : m ≤ 3) (w : Fin m → Fin 4)
    (f : LiftDomain period → ℂ) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 6, ∀ u : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w f x‖ ≤
      cylinderEmbeddingConstant period * (85 * liftSobolevNorm period 6 f) := by
  have hA := cylinder_pointwise_le_H3 period (iteratedFieldDerivative period w f)
    (iteratedFieldDerivative_smooth period w f hf)
    (fun j hj v => word_memLp period (by omega : m+j ≤ 6) v w f hfL2) x
  exact hA.trans (mul_le_mul_of_nonneg_left (word_H3_le_H6 period hm w f)
    (cylinderEmbeddingConstant_nonneg period))

end EulerCylinderSobolev

end

section

/-! Actual H⁶ multiplication on the three-dimensional cylinder. -/

namespace EulerCylinderAlgebra

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderCoordinates
open EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
open scoped ENNReal NNReal ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The low-order tensor bound furnished by the cylinder embedding. -/
noncomputable def lowDerivativeConstant : ℝ := 64 * 85 * cylinderEmbeddingConstant period

theorem lowDerivativeConstant_nonneg : 0 ≤ lowDerivativeConstant period :=
  mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period)

theorem tensor_low_le_H6 {m : ℕ} (hm : m ≤ 3) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 6, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ m (euclideanLift period f x) 0‖ ≤
      lowDerivativeConstant period * liftSobolevNorm period 6 f := by
  have hA := euclideanLift_tensor_norm_le period m f hf x 0
  simp only [euclideanLift_zero] at hA
  have hB := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin m → Fin 4))) =>
    cylinder_word_pointwise_le_H6 period hm w f hf hfL2 x)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hB
  have hp : (4 : ℝ) ^ m ≤ 64 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) hm
    norm_num at h ⊢
    exact h
  have hC := mul_le_mul_of_nonneg_right hp (mul_nonneg
    (cylinderEmbeddingConstant_nonneg period) (mul_nonneg (by norm_num : (0 : ℝ) ≤ 85) (liftSobolevNorm_nonneg period 6 f)))
  have he (C A : ℝ) : 64 * (C * (85 * A)) = (64 * 85 * C) * A := by ring
  exact hA.trans (hB.trans (hC.trans_eq (he _ _)))

omit [Fact (0 < period)] in
theorem tensor_le_totalMagnitude {n : ℕ} (hn : n ≤ 6) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ n (euclideanLift period f x) 0‖ ≤ totalMagnitude period 6 f x := by
  have hA := euclideanLift_tensor_norm_le period n f hf x 0
  simp only [euclideanLift_zero] at hA
  exact hA.trans (wordMagnitude_le_total period 6 n hn f x)

/-- The real-valued envelope arising from the low/high derivative split. -/
noncomputable def productEnvelope (f g : LiftDomain period → ℂ) : LiftDomain period → ℝ :=
  liftSobolevNorm period 6 f • totalMagnitude period 6 g +
    liftSobolevNorm period 6 g • totalMagnitude period 6 f

theorem productEnvelope_nonneg (f g : LiftDomain period → ℂ) (x : LiftDomain period) :
    0 ≤ productEnvelope period f g x :=
  add_nonneg (mul_nonneg (liftSobolevNorm_nonneg period 6 f) (totalMagnitude_nonneg period 6 g x))
    (mul_nonneg (liftSobolevNorm_nonneg period 6 g) (totalMagnitude_nonneg period 6 f x))

omit [Fact (0 < period)] in
theorem product_smooth (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (f*g) x) := fun x => (hf x).mul (hg x)

theorem product_tensor_term_le {n j : ℕ} (hn : n ≤ 6) (hj : j ≤ n)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ 6, ∀ w : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ 6, ∀ w : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ j (euclideanLift period f x) 0‖ *
      ‖iteratedFDeriv ℝ (n-j) (euclideanLift period g x) 0‖ ≤
        lowDerivativeConstant period * productEnvelope period f g x := by
  by_cases hj3 : j ≤ 3
  · have hA := mul_le_mul (tensor_low_le_H6 period hj3 f hf hfL2 x)
      (tensor_le_totalMagnitude period (by omega : n-j ≤ 6) g hg x) (norm_nonneg _)
      (mul_nonneg (lowDerivativeConstant_nonneg period) (liftSobolevNorm_nonneg period 6 f))
    have hB : liftSobolevNorm period 6 f * totalMagnitude period 6 g x ≤ productEnvelope period f g x := by
      exact le_add_of_nonneg_right (mul_nonneg (liftSobolevNorm_nonneg period 6 g)
        (totalMagnitude_nonneg period 6 f x))
    have hC := mul_le_mul_of_nonneg_left hB (lowDerivativeConstant_nonneg period)
    rw [mul_assoc] at hA
    exact hA.trans hC
  · have hA := mul_le_mul (tensor_le_totalMagnitude period (by omega : j ≤ 6) f hf x)
      (tensor_low_le_H6 period (by omega : n-j ≤ 3) g hg hgL2 x) (norm_nonneg _)
      (totalMagnitude_nonneg period 6 f x)
    have hB : liftSobolevNorm period 6 g * totalMagnitude period 6 f x ≤ productEnvelope period f g x := by
      exact le_add_of_nonneg_left (mul_nonneg (liftSobolevNorm_nonneg period 6 f)
        (totalMagnitude_nonneg period 6 g x))
    have hC := mul_le_mul_of_nonneg_left hB (lowDerivativeConstant_nonneg period)
    have he (A B C : ℝ) : A * (B*C) = B*(C*A) := by ring
    exact hA.trans ((he _ _ _).trans_le hC)

/-- Actual Leibniz derivatives of a product have a square-integrable low/high envelope. -/
theorem product_word_pointwise_le {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w (f*g) x‖ ≤
      64 * lowDerivativeConstant period * productEnvelope period f g x := by
  have he := euclideanLift_iteratedFieldDerivative period w (f*g) (product_smooth period f g hf hg) x 0
  rw [euclideanLift_zero] at he
  rw [he]
  have hA := (iteratedFDeriv ℝ n (euclideanLift period (f*g) x) 0).le_opNorm
    (fun j => EuclideanSpace.single (w j) (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at hA
  have hB := norm_iteratedFDeriv_mul_le (euclideanLift_smooth period f hf x)
    (euclideanLift_smooth period g hg x) 0 (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hC : (∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (euclideanLift period f x) 0‖ *
      ‖iteratedFDeriv ℝ (n-j) (euclideanLift period g x) 0‖) ≤
        2^n * (lowDerivativeConstant period * productEnvelope period f g x) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n+1), (n.choose j : ℝ) *
          (lowDerivativeConstant period * productEnvelope period f g x) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (product_tensor_term_le period hn
          (by simpa using Finset.mem_range.1 hj) f g hf hg hfL2 hgL2 x) (Nat.cast_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose n
  have hp : (2 : ℝ)^n ≤ 64 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    norm_num at h ⊢
    exact h
  have hD := mul_le_mul_of_nonneg_right hp (mul_nonneg
    (lowDerivativeConstant_nonneg period) (productEnvelope_nonneg period f g x))
  exact hA.trans (hB.trans (hC.trans (hD.trans_eq (mul_assoc _ _ _).symm)))

theorem productEnvelope_memLp (f g : LiftDomain period → ℂ)
    (hfL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (productEnvelope period f g) 2 (liftMeasure period) :=
  ((totalMagnitude_memLp period 6 g hgL2).const_smul (liftSobolevNorm period 6 f)).add
    ((totalMagnitude_memLp period 6 f hfL2).const_smul (liftSobolevNorm period 6 g))

theorem productEnvelope_L2_le (f g : LiftDomain period → ℂ)
    (hfL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    ‖(productEnvelope_memLp period f g hfL2 hgL2).toLp (productEnvelope period f g)‖ ≤
      2 * liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
  change ‖liftSobolevNorm period 6 f • (totalMagnitude_memLp period 6 g hgL2).toLp _ +
    liftSobolevNorm period 6 g • (totalMagnitude_memLp period 6 f hfL2).toLp _‖ ≤ _
  have hA := norm_add_le
    (liftSobolevNorm period 6 f • (totalMagnitude_memLp period 6 g hgL2).toLp (totalMagnitude period 6 g))
    (liftSobolevNorm period 6 g • (totalMagnitude_memLp period 6 f hfL2).toLp (totalMagnitude period 6 f))
  simp only [norm_smul, Real.norm_of_nonneg (liftSobolevNorm_nonneg period 6 f),
    Real.norm_of_nonneg (liftSobolevNorm_nonneg period 6 g)] at hA
  have hB := add_le_add
    (mul_le_mul_of_nonneg_left (totalMagnitude_L2_le period 6 g hgL2) (liftSobolevNorm_nonneg period 6 f))
    (mul_le_mul_of_nonneg_left (totalMagnitude_L2_le period 6 f hfL2) (liftSobolevNorm_nonneg period 6 g))
  have he (A B : ℝ) : A*B+B*A = 2*A*B := by ring
  exact hA.trans (hB.trans_eq (he _ _))

/-- Every derivative word through order six of the product is genuinely square-integrable. -/
theorem product_word_memLp {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (f*g)) 2 (liftMeasure period) := by
  apply (productEnvelope_memLp period f g hfL2 hgL2).of_le_mul
    ((smoothField_continuous period _ (iteratedFieldDerivative_smooth period w (f*g)
      (product_smooth period f g hf hg))).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (productEnvelope_nonneg period f g x)]
  exact product_word_pointwise_le period hn w f g hf hg hfL2 hgL2 x

/-- An explicit bound for each actual product derivative in L². -/
theorem product_word_L2_le {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    (eLpNorm (iteratedFieldDerivative period w (f*g)) 2 (liftMeasure period)).toReal ≤
      128 * lowDerivativeConstant period * liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
  have hq := productEnvelope_memLp period f g hfL2 hgL2
  have hA := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := liftMeasure period)
    (Filter.Eventually.of_forall (fun x => show ‖iteratedFieldDerivative period w (f*g) x‖ ≤
      (64 * lowDerivativeConstant period) * ‖productEnvelope period f g x‖ by
        rw [Real.norm_of_nonneg (productEnvelope_nonneg period f g x)]
        exact product_word_pointwise_le period hn w f g hf hg hfL2 hgL2 x)) (2 : ℝ≥0∞)
  have hc : 0 ≤ 64 * lowDerivativeConstant period := mul_nonneg (by norm_num) (lowDerivativeConstant_nonneg period)
  have hfin : ENNReal.ofReal (64 * lowDerivativeConstant period) *
      eLpNorm (productEnvelope period f g) 2 (liftMeasure period) ≠ ⊤ := by finiteness
  have hB := ENNReal.toReal_mono hfin hA
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hB
  have hC := mul_le_mul_of_nonneg_left (productEnvelope_L2_le period f g hfL2 hgL2) hc
  rw [Lp.norm_toLp] at hC
  have he (L A B : ℝ) : (64*L)*(2*A*B) = 128*L*A*B := by ring
  exact hB.trans (hC.trans_eq (he _ _ _))

/-- The H⁶ algebra estimate on the actual cylinder, with a finite explicit constant. -/
theorem cylinder_H6_algebra (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ 6, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    liftSobolevNorm period 6 (f*g) ≤
      (5461 * 128 * lowDerivativeConstant period) *
        liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
  have hA : liftSobolevNorm period 6 (f*g) ≤
      ∑ n ∈ Finset.range 7, ∑ _w : Fin n → Fin 4,
        128 * lowDerivativeConstant period * liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro w _
    exact product_word_L2_le period (by have := Finset.mem_range.1 hn; omega) w f g hf hg hfL2 hgL2
  have hcard (A : ℝ) : (∑ n ∈ Finset.range 7, ∑ _w : Fin n → Fin 4, A) = 5461*A := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Finset.sum_range_succ]
    ring
  rw [hcard] at hA
  have he (L A B : ℝ) : 5461*(128*L*A*B) = (5461*128*L)*A*B := by ring
  exact hA.trans_eq (he _ _ _)

end EulerCylinderAlgebra

end

section

/-! Real-valued forms of the cylinder Sobolev and multiplication estimates. -/

namespace EulerRealCylinder

open MeasureTheory EulerCylinderSobolev EulerCylinderAlgebra
open EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
open scoped ENNReal NNReal ContDiff

variable (period : ℝ)

section LinearMaps
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

theorem fieldDerivative_postcomp (L : F →L[ℝ] G) (a : LiftTangent)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    fieldDerivative period a (L ∘ f) = L ∘ fieldDerivative period a f := by
  funext x
  have h := L.hasFDerivAt.comp 0 (((hf x).differentiable (by simp)) 0).hasFDerivAt
  exact congrArg (fun A : LiftTangent →L[ℝ] G => A a) h.fderiv

theorem iteratedFieldDerivative_postcomp {n : ℕ} (L : F →L[ℝ] G) (w : Fin n → Fin 4)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    iteratedFieldDerivative period w (L ∘ f) = L ∘ iteratedFieldDerivative period w f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iteratedFieldDerivative_succ, ih (Fin.tail w), fieldDerivative_postcomp period L _ _
      (iteratedFieldDerivative_smooth period (Fin.tail w) f hf)]
    rfl

end LinearMaps

/-- Isometric complexification of a real scalar cylinder field. -/
noncomputable def complexField (f : LiftDomain period → ℝ) : LiftDomain period → ℂ :=
  Complex.ofRealCLM ∘ f

theorem complexField_smooth (f : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (complexField period f) x) :=
  fun x => Complex.ofRealCLM.contDiff.comp (hf x)

theorem complexField_word {n : ℕ} (w : Fin n → Fin 4) (f : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    iteratedFieldDerivative period w (complexField period f) =
      complexField period (iteratedFieldDerivative period w f) :=
  iteratedFieldDerivative_postcomp period Complex.ofRealCLM w f hf

variable [Fact (0 < period)]

theorem complexField_eLpNorm (f : LiftDomain period → ℝ) :
    eLpNorm (complexField period f) 2 (liftMeasure period) = eLpNorm f 2 (liftMeasure period) := by
  apply eLpNorm_congr_norm_ae
  filter_upwards [] with x
  exact Complex.norm_real _

theorem complexField_memLp (f : LiftDomain period → ℝ) (hf : MemLp f 2 (liftMeasure period)) :
    MemLp (complexField period f) 2 (liftMeasure period) :=
  Complex.ofRealCLM.comp_memLp' hf

theorem complexField_sobolevNorm (s : ℕ) (f : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    liftSobolevNorm period s (complexField period f) = liftSobolevNorm period s f := by
  unfold liftSobolevNorm
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro w _
  rw [complexField_word period w f hf, complexField_eLpNorm]

/-- The actual real H³ to L∞ embedding on the cylinder. -/
theorem real_cylinder_pointwise_le_H3 (f : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 3, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖f x‖ ≤ cylinderEmbeddingConstant period * liftSobolevNorm period 3 f := by
  have h := cylinder_pointwise_le_H3 period (complexField period f) (complexField_smooth period f hf)
    (fun j hj w => by rw [complexField_word period w f hf]; exact complexField_memLp period _ (hfL2 j hj w)) x
  rw [complexField_sobolevNorm period 3 f hf] at h
  simpa only [complexField, Function.comp_apply, Complex.ofRealCLM_apply, Complex.norm_real] using h

/-- The real H⁶ algebra estimate on the actual cylinder. -/
theorem real_cylinder_H6_algebra (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ 6, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ 6, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period)) :
    liftSobolevNorm period 6 (f*g) ≤ (5461 * 128 * lowDerivativeConstant period) *
      liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
  have h := cylinder_H6_algebra period (complexField period f) (complexField period g)
    (complexField_smooth period f hf) (complexField_smooth period g hg)
    (fun j hj w => by rw [complexField_word period w f hf]; exact complexField_memLp period _ (hfL2 j hj w))
    (fun j hj w => by rw [complexField_word period w g hg]; exact complexField_memLp period _ (hgL2 j hj w))
  have he : complexField period f * complexField period g = complexField period (f*g) := by
    ext x
    exact (Complex.ofReal_mul _ _).symm
  rw [he, complexField_sobolevNorm period 6 (f*g) (fun x => (hf x).mul (hg x)),
    complexField_sobolevNorm period 6 f hf, complexField_sobolevNorm period 6 g hg] at h
  exact h

end EulerRealCylinder

end

section

/-! Real Euclidean vector wrappers for the actual cylinder Sobolev estimates. -/

namespace EulerVectorCylinder

open MeasureTheory EulerSobolev EulerSobolevDerivativeNorm EulerRealCylinder
open EulerCylinderSobolev EulerCylinderAlgebra EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives
open scoped ENNReal NNReal ContDiff

variable (period : ℝ) [Fact (0 < period)]

section Postcomposition
variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [Fact (0 < period)] in
theorem postcomp_smooth (L : F →L[ℝ] G) (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (L ∘ f) x) := fun x => L.contDiff.comp (hf x)

theorem postcomp_word_memLp {s n : ℕ} (hn : n ≤ s) (L : F →L[ℝ] G)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ s, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (w : Fin n → Fin 4) :
    MemLp (iteratedFieldDerivative period w (L ∘ f)) 2 (liftMeasure period) := by
  rw [iteratedFieldDerivative_postcomp period L w f hf]
  exact L.comp_memLp' (hfL2 n hn w)

theorem postcomp_sobolevNorm_le (s : ℕ) (L : F →L[ℝ] G) (hL : ‖L‖ ≤ 1)
    (f : LiftDomain period → F) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ s, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) :
    liftSobolevNorm period s (L ∘ f) ≤ liftSobolevNorm period s f := by
  apply Finset.sum_le_sum
  intro n hn
  apply Finset.sum_le_sum
  intro w _
  rw [iteratedFieldDerivative_postcomp period L w f hf]
  apply ENNReal.toReal_mono (hfL2 n (by have := Finset.mem_range.1 hn; omega) w).eLpNorm_ne_top
  apply eLpNorm_mono
  intro x
  have h := L.le_opNorm (iteratedFieldDerivative period w f x)
  exact h.trans ((mul_le_mul_of_nonneg_right hL (norm_nonneg _)).trans_eq (one_mul _))

end Postcomposition

/-- A coordinate projection on a real Euclidean target, of operator norm at most one. -/
noncomputable def coordinate (q : ℕ) (i : Fin q) : Domain q →L[ℝ] ℝ := EuclideanSpace.proj i

theorem coordinate_norm_le (q : ℕ) (i : Fin q) : ‖coordinate q i‖ ≤ 1 := by
  apply (coordinate q i).opNorm_le_bound (by norm_num)
  intro x
  change ‖x i‖ ≤ 1 * ‖x‖
  simpa only [one_mul] using PiLp.norm_apply_le x i

/-- H³ controls the pointwise norm of a genuine real Euclidean cylinder field. -/
theorem vector_cylinder_pointwise_le_H3 (q : ℕ) (f : LiftDomain period → Domain q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 3, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖f x‖ ≤ ((q : ℝ) * cylinderEmbeddingConstant period) * liftSobolevNorm period 3 f := by
  have hA := norm_le_sum_coordinates q (f x)
  have hB (i : Fin q) : ‖f x i‖ ≤ cylinderEmbeddingConstant period * liftSobolevNorm period 3 f := by
    have h := real_cylinder_pointwise_le_H3 period (coordinate q i ∘ f)
      (postcomp_smooth period _ f hf) (fun j hj w => postcomp_word_memLp period hj _ f hf hfL2 w) x
    exact h.trans (mul_le_mul_of_nonneg_left
      (postcomp_sobolevNorm_le period 3 _ (coordinate_norm_le q i) f hf hfL2)
      (cylinderEmbeddingConstant_nonneg period))
  have hC := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin q))) => hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
  exact hA.trans (hC.trans_eq (mul_assoc _ _ _).symm)

omit [Fact (0 < period)] in
/-- The coordinate of a classical derivative is the derivative of the coordinate. -/
theorem coordinate_word {n : ℕ} (q : ℕ) (i : Fin q) (w : Fin n → Fin 4)
    (f : LiftDomain period → Domain q) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    iteratedFieldDerivative period w (coordinate q i ∘ f) x = iteratedFieldDerivative period w f x i := by
  rw [iteratedFieldDerivative_postcomp period _ w f hf]
  rfl

theorem vector_eLpNorm_le_sum_coordinates (q : ℕ) (f : LiftDomain period → Domain q)
    (hf : ∀ i : Fin q, MemLp (fun x => f x i) 2 (liftMeasure period)) :
    eLpNorm f 2 (liftMeasure period) ≤ ∑ i : Fin q, eLpNorm (fun x => f x i) 2 (liftMeasure period) := by
  have hA : eLpNorm f 2 (liftMeasure period) ≤
      eLpNorm (fun x => ∑ i : Fin q, ‖f x i‖) 2 (liftMeasure period) := by
    apply eLpNorm_mono
    intro x
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    exact norm_le_sum_coordinates q (f x)
  have he : (fun x => ∑ i : Fin q, ‖f x i‖) = ∑ i : Fin q, (fun x => ‖f x i‖) := by
    funext x
    simp
  rw [he] at hA
  have hB := eLpNorm_sum_le
    (fun i (_ : i ∈ (Finset.univ : Finset (Fin q))) => (hf i).1.norm) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simpa only [eLpNorm_norm] using hA.trans hB

theorem vector_word_L2_le_sum_coordinates {s n : ℕ} (hn : n ≤ s) (q : ℕ) (w : Fin n → Fin 4)
    (f : LiftDomain period → Domain q) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ i : Fin q, ∀ j ≤ s, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (coordinate q i ∘ f)) 2 (liftMeasure period)) :
    (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal ≤
      ∑ i : Fin q, (eLpNorm (iteratedFieldDerivative period w (coordinate q i ∘ f)) 2 (liftMeasure period)).toReal := by
  have hc (i : Fin q) : MemLp (fun x => iteratedFieldDerivative period w f x i) 2 (liftMeasure period) := by
    have h := hfL2 i n hn w
    rw [iteratedFieldDerivative_postcomp period _ w f hf] at h
    exact h
  have hA := vector_eLpNorm_le_sum_coordinates period q (iteratedFieldDerivative period w f) hc
  have hfin : (∑ i : Fin q, eLpNorm (fun x => iteratedFieldDerivative period w f x i) 2 (liftMeasure period)) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 (fun i _ => (hc i).eLpNorm_ne_top)
  have hB := ENNReal.toReal_mono hfin hA
  rw [ENNReal.toReal_sum (fun i _ => (hc i).eLpNorm_ne_top)] at hB
  have he (i : Fin q) : (fun x => iteratedFieldDerivative period w f x i) =
      iteratedFieldDerivative period w (coordinate q i ∘ f) := by
    funext x
    exact (coordinate_word period q i w f hf x).symm
  simp_rw [he] at hB
  exact hB

/-- A vector Sobolev norm is controlled by the sum of its scalar coordinate norms. -/
theorem vector_sobolevNorm_le_sum_coordinates (q s : ℕ) (f : LiftDomain period → Domain q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ i : Fin q, ∀ j ≤ s, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (coordinate q i ∘ f)) 2 (liftMeasure period)) :
    liftSobolevNorm period s f ≤ ∑ i : Fin q, liftSobolevNorm period s (coordinate q i ∘ f) := by
  have hA : liftSobolevNorm period s f ≤
      ∑ n ∈ Finset.range (s+1), ∑ w : Fin n → Fin 4, ∑ i : Fin q,
        (eLpNorm (iteratedFieldDerivative period w (coordinate q i ∘ f)) 2 (liftMeasure period)).toReal := by
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro w _
    exact vector_word_L2_le_sum_coordinates period (by have := Finset.mem_range.1 hn; omega) q w f hf hfL2
  apply hA.trans_eq
  calc
    _ = ∑ n ∈ Finset.range (s+1), ∑ i : Fin q, ∑ w : Fin n → Fin 4,
        (eLpNorm (iteratedFieldDerivative period w (coordinate q i ∘ f)) 2 (liftMeasure period)).toReal := by
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.sum_comm]
    _ = _ := Finset.sum_comm

theorem real_product_word_memLp {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (f g : LiftDomain period → ℝ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ 6, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ 6, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (f*g)) 2 (liftMeasure period) := by
  have h := product_word_memLp period hn w (complexField period f) (complexField period g)
    (complexField_smooth period f hf) (complexField_smooth period g hg)
    (fun j hj v => by rw [complexField_word period v f hf]; exact complexField_memLp period _ (hfL2 j hj v))
    (fun j hj v => by rw [complexField_word period v g hg]; exact complexField_memLp period _ (hgL2 j hj v))
  have he : complexField period f * complexField period g = complexField period (f*g) := by
    ext x
    exact (Complex.ofReal_mul _ _).symm
  rw [he, complexField_word period w (f*g) (fun x => (hf x).mul (hg x))] at h
  apply h.of_le
    ((smoothField_continuous period _ (iteratedFieldDerivative_smooth period w (f*g)
      (fun x => (hf x).mul (hg x)))).aestronglyMeasurable)
  filter_upwards [] with x
  exact (Complex.norm_real _).ge

omit [Fact (0 < period)] in
theorem coordinate_smul (q : ℕ) (i : Fin q) (f : LiftDomain period → ℝ) (g : LiftDomain period → Domain q) :
    coordinate q i ∘ (fun x => f x • g x) = f * (coordinate q i ∘ g) := by
  funext x
  simp [Function.comp_def, map_smul, smul_eq_mul]

/-- Multiplication of an actual vector field by a scalar field is bounded in H⁶. -/
theorem cylinder_H6_scalar_vector_product (q : ℕ) (f : LiftDomain period → ℝ)
    (g : LiftDomain period → Domain q)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ j ≤ 6, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ j ≤ 6, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    liftSobolevNorm period 6 (fun x => f x • g x) ≤
      ((q : ℝ) * (5461 * 128 * lowDerivativeConstant period)) *
        liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
  have hs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (fun x => f x • g x) x) :=
    fun x => (hf x).smul (hg x)
  have hcomp (i : Fin q) : ∀ j ≤ 6, ∀ v : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period v (coordinate q i ∘ g)) 2 (liftMeasure period) :=
    fun j hj v => postcomp_word_memLp period hj _ g hg hgL2 v
  have hA := vector_sobolevNorm_le_sum_coordinates period q 6 (fun x => f x • g x) hs
    (fun i j hj v => by
      rw [coordinate_smul]
      exact real_product_word_memLp period hj v f (coordinate q i ∘ g) hf
        (postcomp_smooth period _ g hg) hfL2 (hcomp i))
  have hB (i : Fin q) : liftSobolevNorm period 6 (coordinate q i ∘ (fun x => f x • g x)) ≤
      (5461 * 128 * lowDerivativeConstant period) * liftSobolevNorm period 6 f * liftSobolevNorm period 6 g := by
    rw [coordinate_smul]
    have h := real_cylinder_H6_algebra period f (coordinate q i ∘ g) hf (postcomp_smooth period _ g hg) hfL2 (hcomp i)
    exact h.trans (mul_le_mul_of_nonneg_left
      (postcomp_sobolevNorm_le period 6 _ (coordinate_norm_le q i) g hg hgL2)
      (mul_nonneg (mul_nonneg (by norm_num) (lowDerivativeConstant_nonneg period)) (liftSobolevNorm_nonneg period 6 f)))
  have hC := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin q))) => hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
  have he (q C A B : ℝ) : q*(C*A*B) = (q*C)*A*B := by ring
  exact hA.trans (hC.trans_eq (he _ _ _ _))

end EulerVectorCylinder

end

section

/-! A genuine coordinate transport commutator on R³ × T without derivative loss. -/

namespace EulerCylinderTransport

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderAlgebra EulerCylinderCoordinates
open EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
open scoped ENNReal NNReal ContDiff Topology

variable (period : ℝ)

/-- Repeated differentiation in one of the four actual cylinder coordinate directions. -/
noncomputable def pureFieldDerivative (n : ℕ) (i : Fin 4) (f : LiftDomain period → ℂ) :=
  iteratedFieldDerivative period (fun _ : Fin n => i) f

@[simp] theorem pureFieldDerivative_zero (i : Fin 4) (f : LiftDomain period → ℂ) :
    pureFieldDerivative period 0 i f = f := rfl

@[simp] theorem pureFieldDerivative_succ (n : ℕ) (i : Fin 4) (f : LiftDomain period → ℂ) :
    pureFieldDerivative period (n+1) i f =
      fieldDerivative period (standardDirection i) (pureFieldDerivative period n i f) := rfl

theorem pureFieldDerivative_succ_right (n : ℕ) (i : Fin 4) (f : LiftDomain period → ℂ) :
    pureFieldDerivative period (n+1) i f =
      pureFieldDerivative period n i (pureFieldDerivative period 1 i f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pureFieldDerivative_succ, ih, pureFieldDerivative_succ]
    rfl

theorem pureFieldDerivative_eq_iteratedDeriv (n : ℕ) (i : Fin 4) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    pureFieldDerivative period n i f x = iteratedDeriv n
      (fun t : ℝ => euclideanLift period f x (t • EuclideanSpace.single i 1)) 0 := by
  have hA := euclideanLift_iteratedFieldDerivative period (fun _ : Fin n => i) f hf x 0
  rw [euclideanLift_zero] at hA
  rw [pureFieldDerivative, hA, iteratedDeriv_eq_iteratedFDeriv]
  let L : ℝ →L[ℝ] Domain 4 := (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)
  have hB := L.iteratedFDeriv_comp_right (euclideanLift_smooth period f hf x)
    (0 : ℝ) (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  change _ = iteratedFDeriv ℝ n (euclideanLift period f x ∘ L) 0 (fun _ => 1)
  rw [hB]
  simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]

theorem pureFieldDerivative_product (n : ℕ) (i : Fin 4) (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    pureFieldDerivative period n i (f*g) =
      ∑ j ∈ Finset.range (n+1), (n.choose j : ℂ) •
        (pureFieldDerivative period j i f * pureFieldDerivative period (n-j) i g) := by
  funext x
  rw [pureFieldDerivative_eq_iteratedDeriv period n i (f*g) (product_smooth period f g hf hg)]
  have hline : ContDiff ℝ ∞ (fun t : ℝ => t • (EuclideanSpace.single i 1 : Domain 4)) :=
    contDiff_id.smul contDiff_const
  have hF := ((euclideanLift_smooth period f hf x).comp hline).of_le
    (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hG := ((euclideanLift_smooth period g hg x).comp hline).of_le
    (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have h := iteratedDeriv_mul (x := (0 : ℝ)) hF.contDiffAt hG.contDiffAt
  have he : (fun t : ℝ => euclideanLift period (f*g) x (t • EuclideanSpace.single i 1)) =
      (euclideanLift period f x ∘ (fun t : ℝ => t • EuclideanSpace.single i 1)) *
      (euclideanLift period g x ∘ (fun t : ℝ => t • EuclideanSpace.single i 1)) := rfl
  rw [he]
  simpa only [Function.comp_def, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    pureFieldDerivative_eq_iteratedDeriv period _ i f hf,
    pureFieldDerivative_eq_iteratedDeriv period _ i g hg, mul_assoc] using h


/-- The actual commutator of pure coordinate differentiation with multiplication. -/
noncomputable def coordinateCommutator (n : ℕ) (i : Fin 4) (b h : LiftDomain period → ℂ) :=
  pureFieldDerivative period n i (b*h) - b * pureFieldDerivative period n i h

theorem coordinateCommutator_expansion (n : ℕ) (i : Fin 4) (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x)) :
    coordinateCommutator period n i b h = ∑ j ∈ Finset.range n, (n.choose (j+1) : ℂ) •
      (pureFieldDerivative period j i (pureFieldDerivative period 1 i b) *
        pureFieldDerivative period (n-(j+1)) i h) := by
  unfold coordinateCommutator
  rw [pureFieldDerivative_product period n i b h hb hh, Finset.sum_range_succ']
  simp only [Nat.choose_zero_right, Nat.cast_one, pureFieldDerivative_zero, Nat.sub_zero,
    one_smul, add_sub_cancel_right]
  apply Finset.sum_congr rfl
  intro j _
  rw [pureFieldDerivative_succ_right]

variable [Fact (0 < period)]

theorem word_H3_le_H5 {m : ℕ} (hm : m ≤ 2) (w : Fin m → Fin 4)
    (f : LiftDomain period → ℂ) :
    liftSobolevNorm period 3 (iteratedFieldDerivative period w f) ≤
      85 * liftSobolevNorm period 5 f := by
  have hA : liftSobolevNorm period 3 (iteratedFieldDerivative period w f) ≤
      ∑ n ∈ Finset.range 4, ∑ _v : Fin n → Fin 4, liftSobolevNorm period 5 f := by
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨u, hu⟩ := iteratedFieldDerivative_comp_exists period v w f
    rw [hu]
    exact word_L2_le_liftSobolevNorm period (by have := Finset.mem_range.1 hn; omega) u f
  have he (A : ℝ) : (∑ n ∈ Finset.range 4, ∑ _v : Fin n → Fin 4, A) = 85*A := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    norm_num [Finset.sum_range_succ]
    ring
  exact hA.trans_eq (he _)

theorem pureFieldDerivative_le_H5 {m : ℕ} (hm : m ≤ 2) (i : Fin 4)
    (f : LiftDomain period → ℂ) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 5, ∀ w : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖pureFieldDerivative period m i f x‖ ≤
      (85 * cylinderEmbeddingConstant period) * liftSobolevNorm period 5 f := by
  have hA := cylinder_pointwise_le_H3 period (pureFieldDerivative period m i f)
    (iteratedFieldDerivative_smooth period _ f hf)
    (fun j hj v => word_memLp period (by omega : m+j ≤ 5) v (fun _ => i) f hfL2) x
  have hB := mul_le_mul_of_nonneg_left (word_H3_le_H5 period hm (fun _ => i) f)
    (cylinderEmbeddingConstant_nonneg period)
  have he (C A : ℝ) : C*(85*A) = (85*C)*A := by ring
  exact hA.trans (hB.trans_eq (he _ _))

/-- An L² envelope depending only on five derivatives of each argument. -/
noncomputable def commutatorEnvelope (f g : LiftDomain period → ℂ) : LiftDomain period → ℝ :=
  liftSobolevNorm period 5 f • totalMagnitude period 5 g +
    liftSobolevNorm period 5 g • totalMagnitude period 5 f

theorem commutatorEnvelope_nonneg (f g : LiftDomain period → ℂ) (x : LiftDomain period) :
    0 ≤ commutatorEnvelope period f g x :=
  add_nonneg (mul_nonneg (liftSobolevNorm_nonneg period 5 f) (totalMagnitude_nonneg period 5 g x))
    (mul_nonneg (liftSobolevNorm_nonneg period 5 g) (totalMagnitude_nonneg period 5 f x))

omit [Fact (0 < period)] in
theorem pureFieldDerivative_le_total {n : ℕ} (hn : n ≤ 5) (i : Fin 4)
    (f : LiftDomain period → ℂ) (x : LiftDomain period) :
    ‖pureFieldDerivative period n i f x‖ ≤ totalMagnitude period 5 f x := by
  have hA : ‖pureFieldDerivative period n i f x‖ ≤ wordMagnitude period n f x :=
    Finset.single_le_sum (f := fun w : Fin n → Fin 4 => ‖iteratedFieldDerivative period w f x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ (fun _ => i))
  exact hA.trans (wordMagnitude_le_total period 5 n hn f x)

theorem pure_product_le_envelope {j k : ℕ} (hjk : j+k ≤ 5) (i : Fin 4)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ n ≤ 5, ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ n ≤ 5, ∀ w : Fin n → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖pureFieldDerivative period j i f x * pureFieldDerivative period k i g x‖ ≤
      (85 * cylinderEmbeddingConstant period) * commutatorEnvelope period f g x := by
  rw [norm_mul]
  have hc : 0 ≤ 85 * cylinderEmbeddingConstant period :=
    mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period)
  by_cases hj : j ≤ 2
  · have hA := mul_le_mul (pureFieldDerivative_le_H5 period hj i f hf hfL2 x)
      (pureFieldDerivative_le_total period (by omega : k ≤ 5) i g x) (norm_nonneg _)
      (mul_nonneg hc (liftSobolevNorm_nonneg period 5 f))
    have hB : liftSobolevNorm period 5 f * totalMagnitude period 5 g x ≤ commutatorEnvelope period f g x :=
      le_add_of_nonneg_right (mul_nonneg (liftSobolevNorm_nonneg period 5 g) (totalMagnitude_nonneg period 5 f x))
    rw [mul_assoc] at hA
    exact hA.trans (mul_le_mul_of_nonneg_left hB hc)
  · have hA := mul_le_mul (pureFieldDerivative_le_total period (by omega : j ≤ 5) i f x)
      (pureFieldDerivative_le_H5 period (by omega : k ≤ 2) i g hg hgL2 x) (norm_nonneg _)
      (totalMagnitude_nonneg period 5 f x)
    have hB : liftSobolevNorm period 5 g * totalMagnitude period 5 f x ≤ commutatorEnvelope period f g x :=
      le_add_of_nonneg_left (mul_nonneg (liftSobolevNorm_nonneg period 5 f) (totalMagnitude_nonneg period 5 g x))
    have he (A B C : ℝ) : A*(B*C)=B*(C*A) := by ring
    exact hA.trans ((he _ _ _).trans_le (mul_le_mul_of_nonneg_left hB hc))

theorem coordinateCommutator_pointwise_le {n : ℕ} (hn : n ≤ 6) (i : Fin 4)
    (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ k ≤ 5, ∀ w : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period w (pureFieldDerivative period 1 i b)) 2 (liftMeasure period))
    (hhL2 : ∀ k ≤ 5, ∀ w : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period w h) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖coordinateCommutator period n i b h x‖ ≤
      (64 * (85 * cylinderEmbeddingConstant period)) *
        commutatorEnvelope period (pureFieldDerivative period 1 i b) h x := by
  rw [coordinateCommutator_expansion period n i b h hb hh]
  have hA := norm_sum_le (Finset.range n) (fun j => (n.choose (j+1) : ℂ) •
    (pureFieldDerivative period j i (pureFieldDerivative period 1 i b) x *
      pureFieldDerivative period (n-(j+1)) i h x))
  simp only [norm_smul, Complex.norm_natCast] at hA
  have hB : (∑ j ∈ Finset.range n, (n.choose (j+1) : ℝ) *
      ‖pureFieldDerivative period j i (pureFieldDerivative period 1 i b) x *
        pureFieldDerivative period (n-(j+1)) i h x‖) ≤
      (∑ j ∈ Finset.range n, (n.choose (j+1) : ℝ)) *
        ((85 * cylinderEmbeddingConstant period) *
          commutatorEnvelope period (pureFieldDerivative period 1 i b) h x) := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    exact mul_le_mul_of_nonneg_left (pure_product_le_envelope period
      (by have := Finset.mem_range.1 hj; omega : j+(n-(j+1)) ≤ 5) i
      (pureFieldDerivative period 1 i b) h (iteratedFieldDerivative_smooth period _ b hb)
      hh hbL2 hhL2 x) (Nat.cast_nonneg _)
  have hchoose := EulerSobolevTransport.sum_choose_successors_le n
  have hp : (2 : ℝ)^n ≤ 64 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn
    norm_num at h ⊢
    exact h
  have hc : 0 ≤ (85 * cylinderEmbeddingConstant period) *
      commutatorEnvelope period (pureFieldDerivative period 1 i b) h x :=
    mul_nonneg (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period))
      (commutatorEnvelope_nonneg period _ _ x)
  have hC := mul_le_mul_of_nonneg_right (hchoose.trans hp) hc
  simpa only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply] using
    hA.trans (hB.trans (hC.trans_eq (mul_assoc _ _ _).symm))

theorem commutatorEnvelope_memLp (f g : LiftDomain period → ℂ)
    (hfL2 : ∀ k ≤ 5, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ 5, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    MemLp (commutatorEnvelope period f g) 2 (liftMeasure period) :=
  ((totalMagnitude_memLp period 5 g hgL2).const_smul (liftSobolevNorm period 5 f)).add
    ((totalMagnitude_memLp period 5 f hfL2).const_smul (liftSobolevNorm period 5 g))

theorem commutatorEnvelope_L2_le (f g : LiftDomain period → ℂ)
    (hfL2 : ∀ k ≤ 5, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (hgL2 : ∀ k ≤ 5, ∀ v : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period v g) 2 (liftMeasure period)) :
    ‖(commutatorEnvelope_memLp period f g hfL2 hgL2).toLp (commutatorEnvelope period f g)‖ ≤
      2 * liftSobolevNorm period 5 f * liftSobolevNorm period 5 g := by
  change ‖liftSobolevNorm period 5 f • (totalMagnitude_memLp period 5 g hgL2).toLp _ +
    liftSobolevNorm period 5 g • (totalMagnitude_memLp period 5 f hfL2).toLp _‖ ≤ _
  have hA := norm_add_le
    (liftSobolevNorm period 5 f • (totalMagnitude_memLp period 5 g hgL2).toLp (totalMagnitude period 5 g))
    (liftSobolevNorm period 5 g • (totalMagnitude_memLp period 5 f hfL2).toLp (totalMagnitude period 5 f))
  simp only [norm_smul, Real.norm_of_nonneg (liftSobolevNorm_nonneg period 5 f),
    Real.norm_of_nonneg (liftSobolevNorm_nonneg period 5 g)] at hA
  have hB := add_le_add
    (mul_le_mul_of_nonneg_left (totalMagnitude_L2_le period 5 g hgL2) (liftSobolevNorm_nonneg period 5 f))
    (mul_le_mul_of_nonneg_left (totalMagnitude_L2_le period 5 f hfL2) (liftSobolevNorm_nonneg period 5 g))
  have he (A B : ℝ) : A*B+B*A = 2*A*B := by ring
  exact hA.trans (hB.trans_eq (he _ _))

omit [Fact (0 < period)] in
theorem coordinateCommutator_smooth (n : ℕ) (i : Fin 4) (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (coordinateCommutator period n i b h) x) := by
  intro x
  exact (iteratedFieldDerivative_smooth period _ (b*h) (product_smooth period b h hb hh) x).sub
    ((hb x).mul (iteratedFieldDerivative_smooth period _ h hh x))

/-- The commutator is in L²; neither factor needs compact support or decay assumptions beyond H⁵. -/
theorem coordinateCommutator_memLp {n : ℕ} (hn : n ≤ 6) (i : Fin 4)
    (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ k ≤ 5, ∀ w : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period w (pureFieldDerivative period 1 i b)) 2 (liftMeasure period))
    (hhL2 : ∀ k ≤ 5, ∀ w : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period w h) 2 (liftMeasure period)) :
    MemLp (coordinateCommutator period n i b h) 2 (liftMeasure period) := by
  apply (commutatorEnvelope_memLp period (pureFieldDerivative period 1 i b) h hbL2 hhL2).of_le_mul
    ((smoothField_continuous period _ (coordinateCommutator_smooth period n i b h hb hh)).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (commutatorEnvelope_nonneg period _ _ x)]
  exact coordinateCommutator_pointwise_le period hn i b h hb hh hbL2 hhL2 x

/-- No derivative is lost: `[D_i^n,b]h` is controlled by H⁵ of `D_i b` and H⁵ of `h`. -/
theorem cylinder_transport_commutator_L2 {n : ℕ} (hn : n ≤ 6) (i : Fin 4)
    (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ k ≤ 5, ∀ w : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period w (pureFieldDerivative period 1 i b)) 2 (liftMeasure period))
    (hhL2 : ∀ k ≤ 5, ∀ w : Fin k → Fin 4,
      MemLp (iteratedFieldDerivative period w h) 2 (liftMeasure period)) :
    (eLpNorm (coordinateCommutator period n i b h) 2 (liftMeasure period)).toReal ≤
      (128 * 85 * cylinderEmbeddingConstant period) *
        liftSobolevNorm period 5 (pureFieldDerivative period 1 i b) * liftSobolevNorm period 5 h := by
  have hq := commutatorEnvelope_memLp period (pureFieldDerivative period 1 i b) h hbL2 hhL2
  have hA := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := liftMeasure period)
    (Filter.Eventually.of_forall (fun x => show ‖coordinateCommutator period n i b h x‖ ≤
      (64 * (85 * cylinderEmbeddingConstant period)) *
        ‖commutatorEnvelope period (pureFieldDerivative period 1 i b) h x‖ by
        rw [Real.norm_of_nonneg (commutatorEnvelope_nonneg period _ _ x)]
        exact coordinateCommutator_pointwise_le period hn i b h hb hh hbL2 hhL2 x)) (2 : ℝ≥0∞)
  have hc : 0 ≤ 64 * (85 * cylinderEmbeddingConstant period) :=
    mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period))
  have hfin : ENNReal.ofReal (64 * (85 * cylinderEmbeddingConstant period)) *
      eLpNorm (commutatorEnvelope period (pureFieldDerivative period 1 i b) h) 2 (liftMeasure period) ≠ ⊤ := by
    finiteness
  have hB := ENNReal.toReal_mono hfin hA
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hB
  have hC := mul_le_mul_of_nonneg_left
    (commutatorEnvelope_L2_le period (pureFieldDerivative period 1 i b) h hbL2 hhL2) hc
  rw [Lp.norm_toLp] at hC
  have he (C A B : ℝ) : (64*(85*C))*(2*A*B) = (128*85*C)*A*B := by ring
  exact hB.trans (hC.trans_eq (he _ _ _))

end EulerCylinderTransport

end

section

/-! Smooth compact cylinder fields realize the strong-translation Sobolev jets. -/

namespace EulerCompactSmoothJet

open MeasureTheory EulerCylinderSobolev EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerLiftedWeakDerivative EulerSpatialSobolevInverse EulerPressureSpatialRegularity
open scoped ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
theorem iteratedFieldDerivative_compact {n : ℕ} (w : Fin n → Fin 4)
    (f : LiftDomain period → Vector3) (hfc : HasCompactSupport f) :
    HasCompactSupport (iteratedFieldDerivative period w f) := by
  induction n with
  | zero => exact hfc
  | succ n ih => exact fieldDerivative_compact period _ _ (ih (Fin.tail w))

omit [Fact (0 < period)] in
/-- Splitting off the last direction agrees with the jet's derivative-word convention. -/
theorem iteratedFieldDerivative_init_last {n : ℕ} (w : Fin (n+1) → Fin 4)
    (f : LiftDomain period → Vector3) :
    iteratedFieldDerivative period w f = iteratedFieldDerivative period (Fin.init w)
      (fieldDerivative period (standardDirection (w (Fin.last n))) f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change fieldDerivative period (standardDirection (w 0))
      (iteratedFieldDerivative period (Fin.tail w) f) =
      fieldDerivative period (standardDirection (w 0))
        (iteratedFieldDerivative period (Fin.tail (Fin.init w))
          (fieldDerivative period (standardDirection (w (Fin.last (n+1)))) f))
    rw [ih (Fin.tail w)]
    rfl

theorem translation_hasDerivAt_smoothFieldLp (a : LiftTangent)
    (f : LiftDomain period → Vector3) (hfc : HasCompactSupport f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    HasDerivAt (fun t => translation period (translationPath period a t)
      (smoothFieldLp period f hfc hf))
      (smoothFieldLp period (fieldDerivative period a f)
        (fieldDerivative_compact period a f hfc) (fieldDerivative_smooth period a f hf)) 0 :=
  smoothFieldLp_translation_hasDerivAt period a f hfc hf

/-- The actual strong L² translation jet of a smooth compact field. -/
noncomputable def compactSmoothJet (n : ℕ) (f : LiftDomain period → Vector3)
    (hfc : HasCompactSupport f) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    SpatialJet period standardDirection n (smoothFieldLp period f hfc hf) :=
  match n with
  | 0 => .zero _
  | n+1 => .succ (fun i => smoothFieldLp period (fieldDerivative period (standardDirection i) f)
      (fieldDerivative_compact period _ f hfc) (fieldDerivative_smooth period _ f hf))
      (fun i => compactSmoothJet n (fieldDerivative period (standardDirection i) f)
        (fieldDerivative_compact period _ f hfc) (fieldDerivative_smooth period _ f hf))
      (fun i => translation_hasDerivAt_smoothFieldLp period (standardDirection i) f hfc hf)

theorem smoothFieldLp_congr (f g : LiftDomain period → Vector3) (he : f = g)
    (hfc : HasCompactSupport f) (hgc : HasCompactSupport g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    smoothFieldLp period f hfc hf = smoothFieldLp period g hgc hg := by
  subst g
  rfl

/-- Every word in the strong jet is represented by the corresponding actual smooth derivative. -/
theorem compactSmoothJet_word {s n : ℕ} (hn : n ≤ s) (w : Fin n → Fin 4)
    (f : LiftDomain period → Vector3) (hfc : HasCompactSupport f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    (compactSmoothJet period s f hfc hf).word w =
      smoothFieldLp period (iteratedFieldDerivative period w f)
        (iteratedFieldDerivative_compact period w f hfc) (iteratedFieldDerivative_smooth period w f hf) := by
  induction n generalizing s f with
  | zero => simp only [SpatialJet.word_zero, iteratedFieldDerivative_zero]
  | succ n ih =>
    cases s with
    | zero => omega
    | succ s =>
      rw [compactSmoothJet, SpatialJet.word_succ]
      rw [ih (by omega : n ≤ s)]
      exact smoothFieldLp_congr period _ _ (iteratedFieldDerivative_init_last period w f).symm _ _ _ _

/-- The L² norm of each jet word is exactly the norm of the actual classical derivative. -/
theorem compactSmoothJet_word_norm {s n : ℕ} (hn : n ≤ s) (w : Fin n → Fin 4)
    (f : LiftDomain period → Vector3) (hfc : HasCompactSupport f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    ‖(compactSmoothJet period s f hfc hf).word w‖ =
      (eLpNorm (iteratedFieldDerivative period w f) 2 (liftMeasure period)).toReal := by
  rw [compactSmoothJet_word period hn w f hfc hf]
  rw [smoothFieldLp, Lp.norm_toLp]

/-- The strong Sobolev jet norm is exactly the actual derivative-word Sobolev norm. -/
theorem compactSmoothJet_sobolevNorm (s : ℕ) (f : LiftDomain period → Vector3)
    (hfc : HasCompactSupport f) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    (compactSmoothJet period s f hfc hf).sobolevNorm = liftSobolevNorm period s f := by
  rw [SpatialJet.sobolevNorm_eq_sum_words]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro w _
  exact compactSmoothJet_word_norm period (by have := Finset.mem_range.1 hn; omega) w f hfc hf

end EulerCompactSmoothJet

end

section

/-! Sobolev embedding for general smooth fields on R³, without Schwartz assumptions. -/

namespace EulerSmoothSobolev

open MeasureTheory FourierTransform EulerSobolev
open scoped SchwartzMap ENNReal NNReal ContDiff Topology LineDeriv

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- Repeated directional derivatives of a vector-valued Schwartz function. -/
noncomputable def pureDerivative (d n : ℕ) (v : Domain d) (f : 𝓢(Domain d, F)) :
    𝓢(Domain d, F) := ∂^{fun _ : Fin n => v} f

omit [CompleteSpace F] in
theorem fourier_pureDerivative_norm (d n : ℕ) (v : Domain d)
    (f : 𝓢(Domain d, F)) (ξ : Domain d) :
    ‖𝓕 (pureDerivative d n v f) ξ‖ =
      (2 * Real.pi) ^ n * ‖inner ℝ ξ v‖ ^ n * ‖𝓕 f ξ‖ := by
  induction n with
  | zero => simp [pureDerivative]
  | succ n ih =>
    have ht : (fun ξ : Domain d => inner ℝ ξ v).HasTemperateGrowth :=
      ((innerSL ℝ).flip v).hasTemperateGrowth
    have hd : pureDerivative d (n+1) v f = ∂_{v} (pureDerivative d n v f) := rfl
    rw [hd, SchwartzMap.fourier_lineDerivOp_eq]
    simp only [smul_apply,
      SchwartzMap.smulLeftCLM_apply_apply ht, norm_smul]
    have hc : ‖(2 * Real.pi * Complex.I : ℂ)‖ = 2 * Real.pi := by
      simp [Real.pi_pos.le]
    rw [hc, ih, pow_succ, pow_succ]
    ring

/-- The pointwise norm of a Schwartz function, represented in the real `L²` space. -/
noncomputable def normLp (d : ℕ) (f : 𝓢(Domain d, F)) :
    Lp ℝ 2 (volume : Measure (Domain d)) :=
  (f.memLp 2 volume).norm.toLp (fun x => ‖f x‖)

omit [CompleteSpace F] in
theorem norm_normLp (d : ℕ) (f : 𝓢(Domain d, F)) :
    ‖normLp d f‖ = ‖f.toLp 2‖ := by
  simp only [normLp, Lp.norm_toLp, eLpNorm_norm, SchwartzMap.norm_toLp]

omit [CompleteSpace F] in
theorem coe_normLp (d : ℕ) (f : 𝓢(Domain d, F)) :
    (normLp d f : Domain d → ℝ) =ᵐ[volume] (fun x => ‖f x‖) :=
  (f.memLp 2 volume).norm.coeFn_toLp

omit [CompleteSpace F] in
theorem normLp_le_sum {ι : Type*} [Fintype ι] (d : ℕ) (f : 𝓢(Domain d, F))
    (g : ι → 𝓢(Domain d, F)) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x, ‖f x‖ ≤ C * ∑ i, ‖g i x‖) :
    ‖f.toLp 2‖ ≤ C * ∑ i, ‖(g i).toLp 2‖ := by
  have hs : ∀ᵐ x ∂(volume : Measure (Domain d)), ∀ i, normLp d (g i) x = ‖g i x‖ :=
    Filter.eventually_all.2 (fun i => coe_normLp d (g i))
  have hb : ‖f.toLp 2‖ ≤ C * ‖∑ i, normLp d (g i)‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [f.coeFn_toLp 2, Lp.coeFn_finsetSum Finset.univ (fun i => normLp d (g i)), hs]
      with x hf hsum hx
    rw [hf, hsum]
    simp only [Finset.sum_apply, hx, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg (fun i _ => norm_nonneg _))]
    exact h x
  refine hb.trans ?_
  calc
    _ ≤ C * ∑ i, ‖normLp d (g i)‖ := mul_le_mul_of_nonneg_left (norm_sum_le _ _) hC
    _ = _ := by simp only [norm_normLp]

theorem sobolevNorm_two_le_pure_derivatives (d : ℕ) (f : 𝓢(Domain d, F)) :
    sobolevNorm d 2 f ≤ 1 *
      (‖f.toLp 2‖ + (2 * Real.pi) ^ (-2 : ℤ) *
        ∑ i : Fin d, ‖(pureDerivative d 2 (EuclideanSpace.single i 1) f).toLp 2‖) := by
  let g : Option (Fin d) → 𝓢(Domain d, F) := fun i => match i with
    | none => 𝓕 f
    | some i => ((2 * Real.pi) ^ (-2 : ℤ) : ℝ) •
        𝓕 (pureDerivative d 2 (EuclideanSpace.single i 1) f)
  have hpoint (ξ : Domain d) :
      ‖weightedFourier d 2 f ξ‖ ≤ 1 * ∑ i, ‖g i ξ‖ := by
    rw [weightedFourier_apply, norm_smul, Real.norm_of_nonneg (besselWeight_pos d 2 ξ).le]
    have hg : ∑ i, ‖g i ξ‖ = (1 + ∑ i, ‖ξ i‖ ^ 2) * ‖𝓕 f ξ‖ := by
      rw [Fintype.sum_option]
      simp only [g, smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-2 : ℤ)),
        fourier_pureDerivative_norm, EuclideanSpace.inner_single_right,
        starRingEnd_apply, star_trivial]
      have hp : (2 * Real.pi) ^ (-2 : ℤ) * (2 * Real.pi) ^ (2 : ℕ) = 1 := by
        rw [show (-2 : ℤ) = -(2 : ℤ) from rfl, zpow_neg]
        exact inv_mul_cancel₀ (by positivity)
      simp_rw [← mul_assoc, hp, one_mul]
      rw [add_mul, one_mul, Finset.sum_mul]
    rw [hg]
    nlinarith [mul_le_mul_of_nonneg_right (le_of_eq (show besselWeight d 2 ξ = 1 + ∑ i, ‖ξ i‖ ^ 2 by norm_num [besselWeight, EuclideanSpace.norm_sq_eq])) (norm_nonneg (𝓕 f ξ))]
  have h := normLp_le_sum d (weightedFourier d 2 f) g 1
    (by norm_num) hpoint
  have hnorm : ∑ i, ‖(g i).toLp 2‖ = ‖f.toLp 2‖ +
      (2 * Real.pi) ^ (-2 : ℤ) * ∑ i : Fin d,
        ‖(pureDerivative d 2 (EuclideanSpace.single i 1) f).toLp 2‖ := by
    rw [Fintype.sum_option]
    simp only [g]
    change ‖(𝓕 f).toLp 2‖ + ∑ i,
      ‖SchwartzMap.toLpCLM ℝ F 2 volume (((2 * Real.pi) ^ (-2 : ℤ)) •
        𝓕 (pureDerivative d 2 (EuclideanSpace.single i 1) f))‖ = _
    simp only [map_smul, norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ (-2 : ℤ)),
      SchwartzMap.toLpCLM_apply, SchwartzMap.norm_fourier_toL2_eq, Finset.mul_sum]
  rw [hnorm] at h
  exact h

/-- The sharp three-dimensional H² pointwise bound in terms of actual second derivatives. -/
theorem pointwise_le_L2_second_derivatives (f : 𝓢(Domain 3, F)) (x : Domain 3) :
    ‖f x‖ ≤ embeddingConstant 3 2 (by norm_num) *
      (‖f.toLp 2‖ + (2 * Real.pi) ^ (-2 : ℤ) *
        ∑ i : Fin 3, ‖(pureDerivative 3 2 (EuclideanSpace.single i 1) f).toLp 2‖) := by
  have hA := norm_apply_le_sobolevNorm 3 2 (by norm_num) f x
  have hB := mul_le_mul_of_nonneg_left (sobolevNorm_two_le_pure_derivatives 3 f)
    (show 0 ≤ embeddingConstant 3 2 (by norm_num) from norm_nonneg _)
  simpa only [one_mul] using hA.trans hB

/-- The sum of the actual L² norms of Fréchet derivatives through order `s`. -/
noncomputable def tensorSobolevNorm (s : ℕ) (f : Domain 3 → F) : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun j => (eLpNorm (iteratedFDeriv ℝ j f) 2 volume).toReal)

omit [CompleteSpace F] in
theorem tensorSobolevNorm_nonneg (s : ℕ) (f : Domain 3 → F) : 0 ≤ tensorSobolevNorm s f :=
  Finset.sum_nonneg (fun _ _ => ENNReal.toReal_nonneg)

omit [CompleteSpace F] in
theorem tensorSobolevNorm_mono {s t : ℕ} (hst : s ≤ t) (f : Domain 3 → F) :
    tensorSobolevNorm s f ≤ tensorSobolevNorm t f :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun _ _ _ => ENNReal.toReal_nonneg)

/-- Sum of the pointwise norms of all derivatives through a fixed order. -/
noncomputable def derivativeMagnitude (s : ℕ) (f : Domain 3 → F) (x : Domain 3) : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun j => ‖iteratedFDeriv ℝ j f x‖)

omit [CompleteSpace F] in
theorem derivativeMagnitude_nonneg (s : ℕ) (f : Domain 3 → F) (x : Domain 3) :
    0 ≤ derivativeMagnitude s f x := Finset.sum_nonneg (fun _ _ => norm_nonneg _)

omit [CompleteSpace F] in
theorem derivativeMagnitude_memLp (s : ℕ) (f : Domain 3 → F)
    (hfL2 : ∀ j ≤ s, MemLp (iteratedFDeriv ℝ j f) 2 volume) :
    MemLp (derivativeMagnitude s f) 2 volume :=
  memLp_finsetSum _ (fun j hj => (hfL2 j (by have := Finset.mem_range.1 hj; omega)).norm)

omit [CompleteSpace F] in
theorem derivativeMagnitude_L2_le (s : ℕ) (f : Domain 3 → F)
    (hfL2 : ∀ j ≤ s, MemLp (iteratedFDeriv ℝ j f) 2 volume) :
    ‖(derivativeMagnitude_memLp s f hfL2).toLp (derivativeMagnitude s f)‖ ≤ tensorSobolevNorm s f := by
  have he : derivativeMagnitude s f = ∑ j ∈ Finset.range (s+1), fun x => ‖iteratedFDeriv ℝ j f x‖ := by
    funext x
    simp [derivativeMagnitude]
  have hA : eLpNorm (derivativeMagnitude s f) 2 volume ≤
      ∑ j ∈ Finset.range (s+1), eLpNorm (iteratedFDeriv ℝ j f) 2 volume := by
    rw [he]
    simpa only [eLpNorm_norm] using eLpNorm_sum_le (fun j hj =>
      (hfL2 j (by have := Finset.mem_range.1 hj; omega)).1.norm) (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hfin (j : ℕ) (hj : j ∈ Finset.range (s+1)) : eLpNorm (iteratedFDeriv ℝ j f) 2 volume ≠ ⊤ :=
    (hfL2 j (by have := Finset.mem_range.1 hj; omega)).eLpNorm_ne_top
  have hB := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hA
  rw [ENNReal.toReal_sum hfin] at hB
  rw [Lp.norm_toLp]
  exact hB

/-- A fixed bump equal to one near zero, independent of the function being estimated. -/
noncomputable def unitBump : ContDiffBump (0 : Domain 3) where
  rIn := 1
  rOut := 2
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- The same fixed bump as a Schwartz function. -/
noncomputable def unitBumpSchwartz : 𝓢(Domain 3, ℝ) :=
  unitBump.hasCompactSupport.toSchwartzMap unitBump.contDiff

/-- A finite derivative bound for the fixed bump. -/
noncomputable def unitBumpBound (j : ℕ) : NNReal :=
  ⟨SchwartzMap.seminorm ℝ 0 j unitBumpSchwartz, apply_nonneg _ _⟩

/-- The finite Leibniz coefficient for localizing an order `n` derivative. -/
noncomputable def unitBumpCoefficient (n : ℕ) : NNReal :=
  Finset.sum (Finset.range (n+1)) (fun j => (n.choose j : ℝ≥0) * unitBumpBound j)

/-- An actual smooth compact localization of an arbitrary smooth function about `x`. -/
noncomputable def localize (f : Domain 3 → F) (hf : ContDiff ℝ ∞ f) (x : Domain 3) : 𝓢(Domain 3, F) :=
  (unitBump.hasCompactSupport.smul_right (f' := fun z => f (x+z))).toSchwartzMap
    (unitBump.contDiff.smul (hf.comp (contDiff_const.add contDiff_id)))

omit [CompleteSpace F] in
@[simp] theorem localize_apply (f : Domain 3 → F) (hf : ContDiff ℝ ∞ f) (x z : Domain 3) :
    localize f hf x z = unitBump z • f (x+z) := rfl

omit [CompleteSpace F] in
theorem localize_zero (f : Domain 3 → F) (hf : ContDiff ℝ ∞ f) (x : Domain 3) :
    localize f hf x 0 = f x := by
  rw [localize_apply, unitBump.one_of_mem_closedBall (by simp [unitBump]), one_smul, add_zero]

omit [CompleteSpace F] in
/-- Localization obeys the actual tensor Leibniz estimate. -/
theorem localize_tensor_bound (n : ℕ) (f : Domain 3 → F) (hf : ContDiff ℝ ∞ f) (x z : Domain 3) :
    ‖iteratedFDeriv ℝ n (localize f hf x) z‖ ≤
      (unitBumpCoefficient n : ℝ) * derivativeMagnitude n f (x+z) := by
  have hshift : ContDiff ℝ ∞ (fun z => f (x+z)) := hf.comp (contDiff_const.add contDiff_id)
  have hA := norm_iteratedFDeriv_smul_le unitBump.contDiff
    hshift z (ENat.LEInfty.out : (n : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  apply hA.trans
  have hb (j : ℕ) : ‖iteratedFDeriv ℝ j unitBump z‖ ≤ unitBumpBound j :=
    SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ unitBumpSchwartz j z
  have hd (j : ℕ) (hj : j ∈ Finset.range (n+1)) :
      ‖iteratedFDeriv ℝ (n-j) (fun z => f (x+z)) z‖ ≤ derivativeMagnitude n f (x+z) := by
    rw [iteratedFDeriv_comp_add_left]
    exact Finset.single_le_sum (f := fun k => ‖iteratedFDeriv ℝ k f (x+z)‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_range.2 (by omega))
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), ((n.choose j : ℝ) * unitBumpBound j) * derivativeMagnitude n f (x+z) := by
      apply Finset.sum_le_sum
      intro j hj
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hb j) (Nat.cast_nonneg _)) (hd j hj)
        (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (unitBumpBound j).coe_nonneg)
    _ = _ := by simp only [unitBumpCoefficient, NNReal.coe_sum, NNReal.coe_mul, NNReal.coe_natCast, Finset.sum_mul]

omit [CompleteSpace F] in
/-- Each localized pure derivative is controlled by the global physical Sobolev norm. -/
theorem localize_pureDerivative_L2_le (n : ℕ) (i : Fin 3) (f : Domain 3 → F)
    (hf : ContDiff ℝ ∞ f) (hfL2 : ∀ j ≤ n, MemLp (iteratedFDeriv ℝ j f) 2 volume) (x : Domain 3) :
    ‖(pureDerivative 3 n (EuclideanSpace.single i 1) (localize f hf x)).toLp 2‖ ≤
      (unitBumpCoefficient n : ℝ) * tensorSobolevNorm n f := by
  have hq := derivativeMagnitude_memLp n f hfL2
  have htrans := measurePreserving_add_left (volume : Measure (Domain 3)) x
  have hqt : MemLp (fun z => derivativeMagnitude n f (x+z)) 2 volume := hq.comp_measurePreserving htrans
  have hb (z : Domain 3) :
      ‖pureDerivative 3 n (EuclideanSpace.single i 1) (localize f hf x) z‖ ≤
        (unitBumpCoefficient n : ℝ) * ‖derivativeMagnitude n f (x+z)‖ := by
    rw [pureDerivative, SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv,
      Real.norm_of_nonneg (derivativeMagnitude_nonneg n f (x+z))]
    have hA := (iteratedFDeriv ℝ n (localize f hf x) z).le_opNorm
      (fun _ : Fin n => EuclideanSpace.single i (1 : ℝ))
    simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at hA
    exact hA.trans (localize_tensor_bound n f hf x z)
  have hA := eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul (μ := (volume : Measure (Domain 3)))
    (Filter.Eventually.of_forall hb) 2
  have hfin : (unitBumpCoefficient n : ℝ≥0∞) *
      eLpNorm (fun z => derivativeMagnitude n f (x+z)) 2 volume ≠ ⊤ := by finiteness
  have hB := ENNReal.toReal_mono hfin hA
  have he : eLpNorm (fun z => derivativeMagnitude n f (x+z)) 2 volume =
      eLpNorm (derivativeMagnitude n f) 2 volume := by
    simpa only [Function.comp_def] using eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) hq.1 htrans
  rw [he] at hB
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal] at hB
  rw [SchwartzMap.norm_toLp]
  have hC := mul_le_mul_of_nonneg_left (derivativeMagnitude_L2_le n f hfL2) (unitBumpCoefficient n).coe_nonneg
  rw [Lp.norm_toLp] at hC
  exact hB.trans hC

/-- A fixed finite three-dimensional H² embedding constant. -/
noncomputable def smoothEmbeddingConstant : ℝ :=
  embeddingConstant 3 2 (by norm_num) *
    ((unitBumpCoefficient 0 : ℝ) + (2 * Real.pi)^(-2 : ℤ) * 3 * unitBumpCoefficient 2)

theorem smoothEmbeddingConstant_nonneg : 0 ≤ smoothEmbeddingConstant := by
  have h : 0 ≤ embeddingConstant 3 2 (by norm_num) := norm_nonneg _
  unfold smoothEmbeddingConstant
  positivity

/-- Genuine H² to L∞ embedding for every smooth Hilbert-valued function on R³. -/
theorem smooth_pointwise_le_H2 (f : Domain 3 → F) (hf : ContDiff ℝ ∞ f)
    (hfL2 : ∀ j ≤ 2, MemLp (iteratedFDeriv ℝ j f) 2 volume) (x : Domain 3) :
    ‖f x‖ ≤ smoothEmbeddingConstant * tensorSobolevNorm 2 f := by
  have hzero := localize_pureDerivative_L2_le 0 0 f hf (fun j hj => hfL2 j (by omega)) x
  have he : pureDerivative 3 0 (EuclideanSpace.single 0 1) (localize f hf x) = localize f hf x := by
    ext z
    simp [pureDerivative]
  rw [he] at hzero
  have hzero' := hzero.trans (mul_le_mul_of_nonneg_left (tensorSobolevNorm_mono (show 0 ≤ 2 by omega) f)
    (unitBumpCoefficient 0).coe_nonneg)
  have htwo : (∑ i : Fin 3, ‖(pureDerivative 3 2 (EuclideanSpace.single i 1) (localize f hf x)).toLp 2‖) ≤
      3 * ((unitBumpCoefficient 2 : ℝ) * tensorSobolevNorm 2 f) := by
    simpa using Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) =>
      localize_pureDerivative_L2_le 2 i f hf hfL2 x)
  have hA := pointwise_le_L2_second_derivatives (localize f hf x) 0
  rw [localize_zero] at hA
  have hB := add_le_add hzero' (mul_le_mul_of_nonneg_left htwo
    (zpow_nonneg (by positivity : (0 : ℝ) ≤ 2*Real.pi) (-2 : ℤ)))
  have hC := mul_le_mul_of_nonneg_left hB (show 0 ≤ embeddingConstant 3 2 (by norm_num) from norm_nonneg _)
  have harith (C A B p S : ℝ) : C * (A*S+p*(3*(B*S))) = (C*(A+p*3*B))*S := by ring
  exact hA.trans (hC.trans_eq (harith _ _ _ _ _))

/-- The actual derivative in one Euclidean coordinate direction. -/
noncomputable def coordinateDerivative (i : Fin 3) (f : Domain 3 → F) : Domain 3 → F :=
  fun x => fderiv ℝ f x (EuclideanSpace.single i 1)

omit [CompleteSpace F] in
theorem coordinateDerivative_smooth (i : Fin 3) (f : Domain 3 → F) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (coordinateDerivative i f) :=
  (hf.fderiv_right (by simp)).clm_apply contDiff_const

omit [CompleteSpace F] in
theorem coordinateDerivative_tensor_bound (j : ℕ) (i : Fin 3) (f : Domain 3 → F)
    (hf : ContDiff ℝ ∞ f) (x : Domain 3) :
    ‖iteratedFDeriv ℝ j (coordinateDerivative i f) x‖ ≤ ‖iteratedFDeriv ℝ (j+1) f x‖ := by
  let L : (Domain 3 →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F (EuclideanSpace.single i 1)
  have hL : ‖L‖ ≤ 1 := by
    apply L.opNorm_le_bound (by norm_num)
    intro A
    simpa only [L, ContinuousLinearMap.apply_apply, PiLp.norm_single, norm_one, one_mul, mul_one] using
      A.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  have hA := L.norm_iteratedFDeriv_comp_left (x := x)
    (hf.fderiv_right (by simp)).contDiffAt
    (ENat.LEInfty.out : (j : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  change ‖iteratedFDeriv ℝ j (coordinateDerivative i f) x‖ ≤ _ at hA
  have hB := mul_le_mul_of_nonneg_right hL (norm_nonneg (iteratedFDeriv ℝ j (fderiv ℝ f) x))
  rw [one_mul, norm_iteratedFDeriv_fderiv] at hB
  rw [norm_iteratedFDeriv_fderiv] at hA
  exact hA.trans hB

omit [CompleteSpace F] in
theorem coordinateDerivative_tensor_memLp {j : ℕ} (i : Fin 3) (f : Domain 3 → F)
    (hf : ContDiff ℝ ∞ f) (hfL2 : MemLp (iteratedFDeriv ℝ (j+1) f) 2 volume) :
    MemLp (iteratedFDeriv ℝ j (coordinateDerivative i f)) 2 volume :=
  hfL2.of_le ((coordinateDerivative_smooth i f hf).continuous_iteratedFDeriv ENat.LEInfty.out).aestronglyMeasurable
    (Filter.Eventually.of_forall (coordinateDerivative_tensor_bound j i f hf))

omit [CompleteSpace F] in
theorem coordinateDerivative_H2_le_H3 (i : Fin 3) (f : Domain 3 → F)
    (hf : ContDiff ℝ ∞ f) (hfL2 : ∀ j ≤ 3, MemLp (iteratedFDeriv ℝ j f) 2 volume) :
    tensorSobolevNorm 2 (coordinateDerivative i f) ≤ 3 * tensorSobolevNorm 3 f := by
  have hA : tensorSobolevNorm 2 (coordinateDerivative i f) ≤
      ∑ _j ∈ Finset.range 3, tensorSobolevNorm 3 f := by
    apply Finset.sum_le_sum
    intro j hj
    have hj3 : j+1 ≤ 3 := by have := Finset.mem_range.1 hj; omega
    have hB := ENNReal.toReal_mono (hfL2 (j+1) hj3).eLpNorm_ne_top
      (eLpNorm_mono (coordinateDerivative_tensor_bound j i f hf))
    have hC : (eLpNorm (iteratedFDeriv ℝ (j+1) f) 2 volume).toReal ≤ tensorSobolevNorm 3 f :=
      Finset.single_le_sum (f := fun k => (eLpNorm (iteratedFDeriv ℝ k f) 2 volume).toReal)
        (fun _ _ => ENNReal.toReal_nonneg) (Finset.mem_range.2 (by omega))
    exact hB.trans hC
  simpa using hA

omit [CompleteSpace F] in
/-- A linear map is controlled by the sum of its values on the coordinate basis. -/
theorem linear_norm_le_coordinate_sum (A : Domain 3 →L[ℝ] F) :
    ‖A‖ ≤ ∑ i : Fin 3, ‖A (EuclideanSpace.single i 1)‖ := by
  apply A.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro x
  have hx : (∑ i : Fin 3, (x i) • EuclideanSpace.single i (1 : ℝ)) = x := by
    ext i
    simp [Pi.single_apply, mul_ite]
  have hA : A x = ∑ i : Fin 3, (x i) • A (EuclideanSpace.single i (1 : ℝ)) := by
    simp_rw [← map_smul]
    rw [← map_sum, hx]
  rw [hA]
  calc
    _ ≤ ∑ i : Fin 3, ‖(x i) • A (EuclideanSpace.single i (1 : ℝ))‖ := norm_sum_le _ _
    _ = ∑ i : Fin 3, ‖x i‖ * ‖A (EuclideanSpace.single i (1 : ℝ))‖ := by simp only [norm_smul]
    _ ≤ ∑ i : Fin 3, ‖x‖ * ‖A (EuclideanSpace.single i (1 : ℝ))‖ := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (norm_nonneg _))
    _ = _ := by rw [← Finset.mul_sum]; ring

/-- The exact regularity needed in the limiting Euler contradiction: H³ controls the C¹ derivative. -/
theorem smooth_fderiv_le_H3 (f : Domain 3 → F) (hf : ContDiff ℝ ∞ f)
    (hfL2 : ∀ j ≤ 3, MemLp (iteratedFDeriv ℝ j f) 2 volume) (x : Domain 3) :
    ‖fderiv ℝ f x‖ ≤ (9 * smoothEmbeddingConstant) * tensorSobolevNorm 3 f := by
  have hA := linear_norm_le_coordinate_sum (fderiv ℝ f x)
  have hB (i : Fin 3) : ‖coordinateDerivative i f x‖ ≤
      smoothEmbeddingConstant * (3 * tensorSobolevNorm 3 f) := by
    have hC := smooth_pointwise_le_H2 (coordinateDerivative i f) (coordinateDerivative_smooth i f hf)
      (fun j hj => coordinateDerivative_tensor_memLp i f hf (hfL2 (j+1) (by omega))) x
    exact hC.trans (mul_le_mul_of_nonneg_left (coordinateDerivative_H2_le_H3 i f hf hfL2)
      smoothEmbeddingConstant_nonneg)
  have hC := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 3))) => hB i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hC
  have he (C A : ℝ) : (3 : ℝ)*(C*(3*A)) = (9*C)*A := by ring
  exact hA.trans (hC.trans_eq (he _ _))

/-- The physical tensor Sobolev norm for real Euclidean vector fields. -/
noncomputable def realTensorSobolevNorm (q s : ℕ) (f : Domain 3 → Domain q) : ℝ :=
  Finset.sum (Finset.range (s+1)) (fun j => (eLpNorm (iteratedFDeriv ℝ j f) 2 volume).toReal)

theorem complexification_tensor_norm (q j : ℕ) (f : Domain 3 → Domain q)
    (hf : ContDiff ℝ ∞ f) (x : Domain 3) :
    ‖iteratedFDeriv ℝ j (complexify q ∘ f) x‖ = ‖iteratedFDeriv ℝ j f x‖ :=
  (complexify q).norm_iteratedFDeriv_comp_left hf.contDiffAt ENat.LEInfty.out

theorem complexification_tensor_memLp (q j : ℕ) (f : Domain 3 → Domain q)
    (hf : ContDiff ℝ ∞ f) (hfL2 : MemLp (iteratedFDeriv ℝ j f) 2 volume) :
    MemLp (iteratedFDeriv ℝ j (complexify q ∘ f)) 2 volume := by
  have hc : Continuous (iteratedFDeriv ℝ j (complexify q ∘ f)) :=
    ((complexify q).contDiff.comp hf).continuous_iteratedFDeriv ENat.LEInfty.out
  apply hfL2.of_le hc.aestronglyMeasurable
  filter_upwards [] with x
  exact (complexification_tensor_norm q j f hf x).le

theorem complexification_sobolevNorm (q s : ℕ) (f : Domain 3 → Domain q)
    (hf : ContDiff ℝ ∞ f) :
    tensorSobolevNorm s (complexify q ∘ f) = realTensorSobolevNorm q s f := by
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  exact eLpNorm_congr_norm_ae (Filter.Eventually.of_forall (complexification_tensor_norm q j f hf))

/-- Real vector-valued H³ to C¹ on R³, for general smooth functions with actual L² derivatives. -/
theorem real_smooth_fderiv_le_H3 (q : ℕ) (f : Domain 3 → Domain q) (hf : ContDiff ℝ ∞ f)
    (hfL2 : ∀ j ≤ 3, MemLp (iteratedFDeriv ℝ j f) 2 volume) (x : Domain 3) :
    ‖fderiv ℝ f x‖ ≤ (9 * smoothEmbeddingConstant) * realTensorSobolevNorm q 3 f := by
  have h := smooth_fderiv_le_H3 (complexify q ∘ f) ((complexify q).contDiff.comp hf)
    (fun j hj => complexification_tensor_memLp q j f hf (hfL2 j hj)) x
  have he : ‖fderiv ℝ (complexify q ∘ f) x‖ = ‖fderiv ℝ f x‖ := by
    simpa only [norm_iteratedFDeriv_one] using complexification_tensor_norm q 1 f hf x
  rw [he, complexification_sobolevNorm q 3 f hf] at h
  exact h

end EulerSmoothSobolev

end

section

/-! Strong L² derivatives of smooth representatives are their actual classical derivatives. -/

namespace EulerStrongSmoothJet

open MeasureTheory Filter EulerCylinderSobolev EulerLiftedGradientSpace EulerMetricTransport
  EulerTransportDerivatives EulerLiftedWeakDerivative EulerSpatialSobolevInverse EulerPressureSpatialRegularity
open scoped ContDiff ENNReal Topology

section General
variable {X F : Type*} [MeasurableSpace X] (μ : Measure X)
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A strong L² derivative agrees almost everywhere with a pointwise derivative.
The proof extracts an almost-everywhere convergent subsequence of the difference quotients. -/
theorem lp_derivative_ae (U : ℝ → Lp F 2 μ) (V : Lp F 2 μ)
    (u : ℝ → X → F) (v : X → F) (hrep : ∀ t, (U t : X → F) =ᵐ[μ] u t)
    (hU : HasDerivAt U V 0) (hu : ∀ x, HasDerivAt (fun t => u t x) (v x) 0) :
    (V : X → F) =ᵐ[μ] v := by
  have hQ (t : ℝ) : (slope U 0 t : X → F) =ᵐ[μ] (fun x => slope (fun r => u r x) 0 t) := by
    filter_upwards [Lp.coeFn_smul (t-0)⁻¹ (U t-U 0), Lp.coeFn_sub (U t) (U 0), hrep t, hrep 0]
      with x hsm hsub ht hzero
    simp only [Pi.smul_apply, Pi.sub_apply] at hsm hsub
    simp only [slope, vsub_eq_sub]
    rw [hsm, hsub, ht, hzero]
  obtain ⟨ts, hts, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hU.tendsto_slope).exists_seq_tendsto_ae'
  have hrepseq : ∀ᵐ x ∂μ, ∀ n : ℕ,
      (slope U 0 (ts n)) x = slope (fun r => u r x) 0 (ts n) :=
    ae_all_iff.mpr (fun n => hQ (ts n))
  filter_upwards [hlim, hrepseq] with x hx hqx
  have hpoint := (hu x).tendsto_slope.comp hts
  have he : (fun n => (slope U 0 (ts n)) x) = (fun n => slope (fun r => u r x) 0 (ts n)) :=
    funext hqx
  rw [he] at hx
  exact tendsto_nhds_unique hx hpoint

end General

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
/-- The pointwise translation orbit of a smooth cylinder field has its actual directional derivative. -/
theorem pointwise_translation_hasDerivAt (a : LiftTangent)
    (f : LiftDomain period → Vector3) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (x : LiftDomain period) :
    HasDerivAt (fun t => f (x + translationPath period a t)) (fieldDerivative period a f x) 0 := by
  have hF := (((hf x).differentiable (by simp)) ((0 : ℝ) • a)).hasFDerivAt
  have h := hF.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const a)
  convert! h using 1
  simp [fieldDerivative]

/-- Any strong translation derivative of a smooth representative is its classical derivative,
without compactness or a priori integrability of that classical derivative. -/
theorem translation_derivative_ae (a : LiftTangent) (U V : LiftL2 period)
    (f : LiftDomain period → Vector3) (hrep : (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hD : HasDerivAt (fun t => translation period (translationPath period a t) U) V 0) :
    (V : LiftDomain period → Vector3) =ᵐ[liftMeasure period] fieldDerivative period a f := by
  apply lp_derivative_ae (liftMeasure period)
    (fun t => translation period (translationPath period a t) U) V
    (fun t x => f (x + translationPath period a t)) (fieldDerivative period a f)
    ?_ hD (pointwise_translation_hasDerivAt period a f hf)
  intro t
  filter_upwards [translation_ae period (translationPath period a t) U,
    (measurePreserving_translation period (translationPath period a t)).quasiMeasurePreserving.ae hrep]
    with x htrans hx
  exact htrans.trans hx

/-- Every word of a strong Sobolev jet agrees with the actual classical word of a smooth representative. -/
theorem jet_word_ae {s n : ℕ} (hn : n ≤ s) (U : LiftL2 period)
    (J : SpatialJet period standardDirection s U) (w : Fin n → Fin 4)
    (f : LiftDomain period → Vector3) (hrep : (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    (J.word w : LiftDomain period → Vector3) =ᵐ[liftMeasure period] iteratedFieldDerivative period w f := by
  induction n with
  | zero => simpa only [SpatialJet.word_zero, iteratedFieldDerivative_zero] using hrep
  | succ n ih =>
    have hbase := ih (by omega : n ≤ s) (Fin.tail w)
    have hD := J.word_hasDerivAt (by omega : n < s) (Fin.tail w) (w 0)
    have h := translation_derivative_ae period (standardDirection (w 0)) (J.word (Fin.tail w))
      (J.word (Fin.cons (w 0) (Fin.tail w))) (iteratedFieldDerivative period (Fin.tail w) f)
      hbase (iteratedFieldDerivative_smooth period (Fin.tail w) f hf) hD
    simpa only [Fin.cons_self_tail, iteratedFieldDerivative_succ] using h

/-- Strong jets force all actual classical derivatives through the corresponding order to lie in L². -/
theorem jet_classical_memLp {s n : ℕ} (hn : n ≤ s) (U : LiftL2 period)
    (J : SpatialJet period standardDirection s U) (w : Fin n → Fin 4)
    (f : LiftDomain period → Vector3) (hrep : (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period) :=
  (Lp.memLp (J.word w)).ae_eq (jet_word_ae period hn U J w f hrep hf)

/-- The strong Sobolev jet norm is exactly the classical derivative Sobolev norm for any smooth representative. -/
theorem jet_sobolevNorm_eq {s : ℕ} (U : LiftL2 period)
    (J : SpatialJet period standardDirection s U)
    (f : LiftDomain period → Vector3) (hrep : (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    J.sobolevNorm = liftSobolevNorm period s f := by
  rw [SpatialJet.sobolevNorm_eq_sum_words]
  apply Finset.sum_congr rfl
  intro n hn
  apply Finset.sum_congr rfl
  intro w _
  have h := eLpNorm_congr_ae (p := (2 : ℝ≥0∞))
    (jet_word_ae period (by have := Finset.mem_range.1 hn; omega) U J w f hrep hf)
  simpa only [Lp.norm_def] using congrArg ENNReal.toReal h

end EulerStrongSmoothJet

end

section

/-! Mixed coordinate transport commutators on the genuine cylinder. -/

namespace EulerMixedCylinderTransport

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderAlgebra EulerCylinderTransport
open EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
open scoped ENNReal NNReal ContDiff Topology

variable (period : ℝ)

/-- Ordered cylinder differentiation indexed by a list. -/
noncomputable def listDerivative : List (Fin 4) → (LiftDomain period → ℂ) → LiftDomain period → ℂ
  | [], f => f
  | i::l, f => fieldDerivative period (standardDirection i) (listDerivative l f)

/-- The same list as a finite derivative word. -/
def listWord : (l : List (Fin 4)) → Fin l.length → Fin 4
  | [], i => Fin.elim0 i
  | i::l, j => Fin.cases i (listWord l) j

@[simp] theorem listDerivative_nil (f : LiftDomain period → ℂ) : listDerivative period [] f = f := rfl
@[simp] theorem listDerivative_cons (i : Fin 4) (l : List (Fin 4)) (f : LiftDomain period → ℂ) :
    listDerivative period (i::l) f = fieldDerivative period (standardDirection i) (listDerivative period l f) := rfl

theorem listDerivative_eq_word (l : List (Fin 4)) (f : LiftDomain period → ℂ) :
    listDerivative period l f = iteratedFieldDerivative period (listWord l) f := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [listDerivative_cons, ih]
    rfl

theorem listDerivative_smooth (l : List (Fin 4)) (f : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (listDerivative period l f) x) := by
  rw [listDerivative_eq_word]
  exact iteratedFieldDerivative_smooth period _ f hf

theorem listDerivative_append (l m : List (Fin 4)) (f : LiftDomain period → ℂ) :
    listDerivative period (l++m) f = listDerivative period l (listDerivative period m f) := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append, listDerivative_cons, ih]

theorem fieldDerivative_add (a : LiftTangent) (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    fieldDerivative period a (f+g) = fieldDerivative period a f + fieldDerivative period a g := by
  funext x
  have h := (((hf x).differentiable (by simp)) 0).hasFDerivAt.add
    (((hg x).differentiable (by simp)) 0).hasFDerivAt
  exact congrArg (fun A : LiftTangent →L[ℝ] ℂ => A a) h.fderiv

theorem fieldDerivative_sub (a : LiftTangent) (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    fieldDerivative period a (f-g) = fieldDerivative period a f - fieldDerivative period a g := by
  funext x
  have h := (((hf x).differentiable (by simp)) 0).hasFDerivAt.sub
    (((hg x).differentiable (by simp)) 0).hasFDerivAt
  exact congrArg (fun A : LiftTangent →L[ℝ] ℂ => A a) h.fderiv

theorem fieldDerivative_mul (a : LiftTangent) (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    fieldDerivative period a (f*g) = fieldDerivative period a f * g + f * fieldDerivative period a g := by
  funext x
  have h := (((hf x).differentiable (by simp)) 0).hasFDerivAt.mul
    (((hg x).differentiable (by simp)) 0).hasFDerivAt
  have he := congrArg (fun A : LiftTangent →L[ℝ] ℂ => A a) h.fderiv
  have hfg : localFieldLift period (f*g) x = localFieldLift period f x * localFieldLift period g x := rfl
  change fderiv ℝ (localFieldLift period (f*g) x) 0 a = _
  rw [hfg]
  have hzf : localFieldLift period f x 0 = f x := by simp [localFieldLift]
  have hzg : localFieldLift period g x 0 = g x := by simp [localFieldLift]
  rw [hzf, hzg] at he
  simpa [fieldDerivative, add_comm, mul_comm] using he

theorem listDerivative_add (l : List (Fin 4)) (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    listDerivative period l (f+g) = listDerivative period l f + listDerivative period l g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [listDerivative_cons, ih, fieldDerivative_add period _ _ _
      (listDerivative_smooth period l f hf) (listDerivative_smooth period l g hg)]
    rfl

theorem listDerivative_zero (l : List (Fin 4)) : listDerivative period l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [listDerivative_cons, ih]
    ext x
    change fderiv ℝ (fun _ : LiftTangent => (0 : ℂ)) 0 (standardDirection i) = 0
    simp

/-- The commutator of an arbitrary coordinate word and multiplication. -/
noncomputable def mixedCommutator (l : List (Fin 4)) (b h : LiftDomain period → ℂ) :=
  listDerivative period l (b*h) - b * listDerivative period l h

theorem mixedCommutator_smooth (l : List (Fin 4)) (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (mixedCommutator period l b h) x) :=
  fun x => (listDerivative_smooth period l (b*h) (product_smooth period b h hb hh) x).sub
    ((hb x).mul (listDerivative_smooth period l h hh x))

/-- Exact telescoping step; the top derivative on the transported field cancels. -/
theorem mixedCommutator_cons (i : Fin 4) (l : List (Fin 4)) (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x)) :
    mixedCommutator period (i::l) b h =
      fieldDerivative period (standardDirection i) b * listDerivative period l h +
      fieldDerivative period (standardDirection i) (mixedCommutator period l b h) := by
  unfold mixedCommutator
  rw [fieldDerivative_sub period _ _ _
    (listDerivative_smooth period l (b*h) (product_smooth period b h hb hh))
    (product_smooth period b _ hb (listDerivative_smooth period l h hh)),
    fieldDerivative_mul period _ _ _ hb (listDerivative_smooth period l h hh)]
  simp only [listDerivative_cons]
  ext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
  ring

variable [Fact (0 < period)]

theorem word_pointwise_le_H5 {m : ℕ} (hm : m ≤ 2) (w : Fin m → Fin 4)
    (f : LiftDomain period → ℂ) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 5, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w f x‖ ≤
      (85 * cylinderEmbeddingConstant period) * liftSobolevNorm period 5 f := by
  have hA := cylinder_pointwise_le_H3 period (iteratedFieldDerivative period w f)
    (iteratedFieldDerivative_smooth period w f hf)
    (fun j hj v => word_memLp period (by omega : m+j ≤ 5) v w f hfL2) x
  have hB := mul_le_mul_of_nonneg_left (word_H3_le_H5 period hm w f) (cylinderEmbeddingConstant_nonneg period)
  have he (C A : ℝ) : C*(85*A) = (85*C)*A := by ring
  exact hA.trans (hB.trans_eq (he _ _))

omit [Fact (0 < period)] in
theorem tensor_list_le_total {j : ℕ} (l : List (Fin 4)) (hjl : l.length+j ≤ 5)
    (f : LiftDomain period → ℂ) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ j (euclideanLift period (listDerivative period l f) x) 0‖ ≤
      1024 * totalMagnitude period 5 f x := by
  have hA := euclideanLift_tensor_norm_le period j (listDerivative period l f)
    (listDerivative_smooth period l f hf) x 0
  simp only [euclideanLift_zero] at hA
  have hB : (∑ w : Fin j → Fin 4, ‖iteratedFieldDerivative period w (listDerivative period l f) x‖) ≤
      (4 : ℝ)^j * totalMagnitude period 5 f x := by
    have hb (w : Fin j → Fin 4) : ‖iteratedFieldDerivative period w (listDerivative period l f) x‖ ≤
        totalMagnitude period 5 f x := by
      rw [listDerivative_eq_word]
      obtain ⟨u, hu⟩ := iteratedFieldDerivative_comp_exists period w (listWord l) f
      rw [hu]
      exact (Finset.single_le_sum (f := fun v : Fin (l.length+j) → Fin 4 => ‖iteratedFieldDerivative period v f x‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_univ u)).trans
          (wordMagnitude_le_total period 5 (l.length+j) hjl f x)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] using Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin j → Fin 4))) => hb w)
  have hp : (4 : ℝ)^j ≤ 1024 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show j ≤ 5 by omega)
    norm_num at h ⊢
    exact h
  exact hA.trans (hB.trans (mul_le_mul_of_nonneg_right hp (totalMagnitude_nonneg period 5 f x)))

theorem tensor_list_low_le_H5 {j : ℕ} (l : List (Fin 4)) (hjl : l.length+j ≤ 2)
    (f : LiftDomain period → ℂ) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ k ≤ 5, ∀ v : Fin k → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ j (euclideanLift period (listDerivative period l f) x) 0‖ ≤
      1024 * ((85 * cylinderEmbeddingConstant period) * liftSobolevNorm period 5 f) := by
  have hA := euclideanLift_tensor_norm_le period j (listDerivative period l f)
    (listDerivative_smooth period l f hf) x 0
  simp only [euclideanLift_zero] at hA
  have hb (w : Fin j → Fin 4) : ‖iteratedFieldDerivative period w (listDerivative period l f) x‖ ≤
      (85 * cylinderEmbeddingConstant period) * liftSobolevNorm period 5 f := by
    rw [listDerivative_eq_word]
    obtain ⟨u, hu⟩ := iteratedFieldDerivative_comp_exists period w (listWord l) f
    rw [hu]
    exact word_pointwise_le_H5 period hjl u f hf hfL2 x
  have hB := Finset.sum_le_sum (fun w (_ : w ∈ (Finset.univ : Finset (Fin j → Fin 4))) => hb w)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat] at hB
  have hp : (4 : ℝ)^j ≤ 1024 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (show j ≤ 5 by omega)
    norm_num at h ⊢
    exact h
  exact hA.trans (hB.trans (mul_le_mul_of_nonneg_right hp
    (mul_nonneg (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period)) (liftSobolevNorm_nonneg period 5 f))))

/-- A fixed finite constant for differentiated products of total order at most five. -/
noncomputable def mixedProductConstant : ℝ :=
  32 * (1024 * 1024 * (85 * cylinderEmbeddingConstant period))

theorem mixedProductConstant_nonneg : 0 ≤ mixedProductConstant period := by
  unfold mixedProductConstant
  exact mul_nonneg (by norm_num) (mul_nonneg (by norm_num)
    (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period)))

theorem tensor_list_product_term_le (l m : List (Fin 4)) {j k : ℕ}
    (horder : (l.length+j)+(m.length+k) ≤ 5) (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFDeriv ℝ j (euclideanLift period (listDerivative period l f) x) 0‖ *
      ‖iteratedFDeriv ℝ k (euclideanLift period (listDerivative period m g) x) 0‖ ≤
        (1024 * 1024 * (85 * cylinderEmbeddingConstant period)) * commutatorEnvelope period f g x := by
  have hc : 0 ≤ 85 * cylinderEmbeddingConstant period :=
    mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period)
  have hK : 0 ≤ 1024 * 1024 * (85 * cylinderEmbeddingConstant period) := mul_nonneg (by norm_num) hc
  by_cases hl : l.length+j ≤ 2
  · have hA := mul_le_mul (tensor_list_low_le_H5 period l hl f hf hfL2 x)
      (tensor_list_le_total period m (by omega : m.length+k ≤ 5) g hg x) (norm_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg hc (liftSobolevNorm_nonneg period 5 f)))
    have he (C A M : ℝ) : (1024*(C*A))*(1024*M) = (1024*1024*C)*(A*M) := by ring
    have hB : liftSobolevNorm period 5 f * totalMagnitude period 5 g x ≤ commutatorEnvelope period f g x :=
      le_add_of_nonneg_right (mul_nonneg (liftSobolevNorm_nonneg period 5 g) (totalMagnitude_nonneg period 5 f x))
    exact hA.trans ((he _ _ _).trans_le (mul_le_mul_of_nonneg_left hB hK))
  · have hA := mul_le_mul (tensor_list_le_total period l (by omega : l.length+j ≤ 5) f hf x)
      (tensor_list_low_le_H5 period m (by omega : m.length+k ≤ 2) g hg hgL2 x) (norm_nonneg _)
      (mul_nonneg (by norm_num) (totalMagnitude_nonneg period 5 f x))
    have he (C A M : ℝ) : (1024*M)*(1024*(C*A)) = (1024*1024*C)*(A*M) := by ring
    have hB : liftSobolevNorm period 5 g * totalMagnitude period 5 f x ≤ commutatorEnvelope period f g x :=
      le_add_of_nonneg_left (mul_nonneg (liftSobolevNorm_nonneg period 5 f) (totalMagnitude_nonneg period 5 g x))
    exact hA.trans ((he _ _ _).trans_le (mul_le_mul_of_nonneg_left hB hK))

/-- Every prefixed product occurring in the telescoping commutator has a uniform H⁵ envelope. -/
theorem list_product_pointwise_le (l m : List (Fin 4)) (horder : l.length+m.length ≤ 5)
    (f g : LiftDomain period → ℂ)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (hfL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4, MemLp (iteratedFieldDerivative period w f) 2 (liftMeasure period))
    (hgL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4, MemLp (iteratedFieldDerivative period w g) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖listDerivative period l (f * listDerivative period m g) x‖ ≤
      mixedProductConstant period * commutatorEnvelope period f g x := by
  have hmg := listDerivative_smooth period m g hg
  have hprod := product_smooth period f (listDerivative period m g) hf hmg
  have he := euclideanLift_iteratedFieldDerivative period (listWord l) (f * listDerivative period m g) hprod x 0
  rw [euclideanLift_zero] at he
  rw [listDerivative_eq_word, he]
  have hA := (iteratedFDeriv ℝ l.length (euclideanLift period (f * listDerivative period m g) x) 0).le_opNorm
    (fun j => EuclideanSpace.single (listWord l j) (1 : ℝ))
  simp only [PiLp.norm_single, norm_one, Finset.prod_const_one, mul_one] at hA
  have hB := norm_iteratedFDeriv_mul_le (euclideanLift_smooth period f hf x)
    (euclideanLift_smooth period (listDerivative period m g) hmg x) 0
    (ENat.LEInfty.out : (l.length : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hC : (∑ j ∈ Finset.range (l.length+1), (l.length.choose j : ℝ) *
      ‖iteratedFDeriv ℝ j (euclideanLift period f x) 0‖ *
      ‖iteratedFDeriv ℝ (l.length-j) (euclideanLift period (listDerivative period m g) x) 0‖) ≤
      2^l.length * ((1024*1024*(85*cylinderEmbeddingConstant period)) * commutatorEnvelope period f g x) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (l.length+1), (l.length.choose j : ℝ) *
          ((1024*1024*(85*cylinderEmbeddingConstant period)) * commutatorEnvelope period f g x) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (tensor_list_product_term_le period [] m
          (by have := Finset.mem_range.1 hj; omega : (0+j)+(m.length+(l.length-j)) ≤ 5)
          f g hf hg hfL2 hgL2 x) (Nat.cast_nonneg _)
      _ = _ := by
        rw [← Finset.sum_mul]
        congr 1
        exact_mod_cast Nat.sum_range_choose l.length
  have hp : (2 : ℝ)^l.length ≤ 32 := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show l.length ≤ 5 by omega)
    norm_num at h ⊢
    exact h
  have hD := mul_le_mul_of_nonneg_right hp (mul_nonneg
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1024*1024)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 85) (cylinderEmbeddingConstant_nonneg period)))
    (commutatorEnvelope_nonneg period f g x))
  exact hA.trans (hB.trans (hC.trans (hD.trans_eq (mul_assoc _ _ _).symm)))

/-- Sum of the H⁵ norms of all four actual first derivatives of the coefficient. -/
noncomputable def gradientSobolevNorm (b : LiftDomain period → ℂ) : ℝ :=
  ∑ i : Fin 4, liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) b)

/-- Pointwise sum of all words of order at most five applied to the first coefficient derivatives. -/
noncomputable def gradientMagnitude (b : LiftDomain period → ℂ) (x : LiftDomain period) : ℝ :=
  ∑ i : Fin 4, totalMagnitude period 5 (fieldDerivative period (standardDirection i) b) x

theorem gradientSobolevNorm_nonneg (b : LiftDomain period → ℂ) : 0 ≤ gradientSobolevNorm period b :=
  Finset.sum_nonneg (fun _ _ => liftSobolevNorm_nonneg period 5 _)

omit [Fact (0 < period)] in
theorem gradientMagnitude_nonneg (b : LiftDomain period → ℂ) (x : LiftDomain period) :
    0 ≤ gradientMagnitude period b x := Finset.sum_nonneg (fun _ _ => totalMagnitude_nonneg period 5 _ x)

/-- One square-integrable envelope controls every mixed transport commutator through order six. -/
noncomputable def mixedEnvelope (b h : LiftDomain period → ℂ) : LiftDomain period → ℝ :=
  gradientSobolevNorm period b • totalMagnitude period 5 h + liftSobolevNorm period 5 h • gradientMagnitude period b

theorem mixedEnvelope_nonneg (b h : LiftDomain period → ℂ) (x : LiftDomain period) :
    0 ≤ mixedEnvelope period b h x :=
  add_nonneg (mul_nonneg (gradientSobolevNorm_nonneg period b) (totalMagnitude_nonneg period 5 h x))
    (mul_nonneg (liftSobolevNorm_nonneg period 5 h) (gradientMagnitude_nonneg period b x))

theorem commutatorEnvelope_le_mixed (i : Fin 4) (b h : LiftDomain period → ℂ) (x : LiftDomain period) :
    commutatorEnvelope period (fieldDerivative period (standardDirection i) b) h x ≤ mixedEnvelope period b h x := by
  have hS : liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) b) ≤ gradientSobolevNorm period b :=
    Finset.single_le_sum (f := fun i : Fin 4 => liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) b))
      (fun _ _ => liftSobolevNorm_nonneg period 5 _) (Finset.mem_univ i)
  have hM : totalMagnitude period 5 (fieldDerivative period (standardDirection i) b) x ≤ gradientMagnitude period b x :=
    Finset.single_le_sum (f := fun i : Fin 4 => totalMagnitude period 5 (fieldDerivative period (standardDirection i) b) x)
      (fun _ _ => totalMagnitude_nonneg period 5 _ x) (Finset.mem_univ i)
  exact add_le_add (mul_le_mul_of_nonneg_right hS (totalMagnitude_nonneg period 5 h x))
    (mul_le_mul_of_nonneg_left hM (liftSobolevNorm_nonneg period 5 h))

/-- The telescoping estimate remains valid under an arbitrary derivative prefix. -/
theorem prefixed_commutator_pointwise_le (outer inner : List (Fin 4))
    (horder : outer.length+inner.length ≤ 6) (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ w : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period w h) 2 (liftMeasure period)) (x : LiftDomain period) :
    ‖listDerivative period outer (mixedCommutator period inner b h) x‖ ≤
      (inner.length : ℝ) * mixedProductConstant period * mixedEnvelope period b h x := by
  induction inner generalizing outer with
  | nil =>
    have he : mixedCommutator period [] b h = 0 := by simp [mixedCommutator]
    rw [he, listDerivative_zero]
    simp
  | cons i inner ih =>
    rw [mixedCommutator_cons period i inner b h hb hh,
      listDerivative_add period outer _ _
        (product_smooth period _ _ (fieldDerivative_smooth period _ b hb) (listDerivative_smooth period inner h hh))
        (fieldDerivative_smooth period _ _ (mixedCommutator_smooth period inner b h hb hh))]
    have hA := norm_add_le
      (listDerivative period outer (fieldDerivative period (standardDirection i) b * listDerivative period inner h) x)
      (listDerivative period outer (fieldDerivative period (standardDirection i) (mixedCommutator period inner b h)) x)
    have hfirst := list_product_pointwise_le period outer inner
      (by simp only [List.length_cons] at horder; omega)
      (fieldDerivative period (standardDirection i) b) h (fieldDerivative_smooth period _ b hb) hh (hbL2 i) hhL2 x
    have hfirst' := hfirst.trans (mul_le_mul_of_nonneg_left (commutatorEnvelope_le_mixed period i b h x)
      (mixedProductConstant_nonneg period))
    have hsecond := ih (outer ++ [i]) (by simp only [List.length_append, List.length_cons, List.length_nil] at *; omega)
    rw [listDerivative_append] at hsecond
    have hB := add_le_add hfirst' hsecond
    have he (n B Q : ℝ) : B*Q+n*B*Q=(n+1)*B*Q := by ring
    have hC := hA.trans (hB.trans_eq (he _ _ _))
    simpa only [List.length_cons, Nat.cast_add, Nat.cast_one, Pi.add_apply] using hC

theorem gradientMagnitude_memLp (b : LiftDomain period → ℂ)
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ w : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period)) :
    MemLp (gradientMagnitude period b) 2 (liftMeasure period) :=
  memLp_finsetSum _ (fun i _ => totalMagnitude_memLp period 5 _ (hbL2 i))

theorem gradientMagnitude_L2_le (b : LiftDomain period → ℂ)
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ w : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period)) :
    ‖(gradientMagnitude_memLp period b hbL2).toLp (gradientMagnitude period b)‖ ≤ gradientSobolevNorm period b := by
  have he : gradientMagnitude period b = ∑ i : Fin 4,
      totalMagnitude period 5 (fieldDerivative period (standardDirection i) b) := by
    funext x
    simp [gradientMagnitude]
  have hA : eLpNorm (gradientMagnitude period b) 2 (liftMeasure period) ≤
      ∑ i : Fin 4, eLpNorm (totalMagnitude period 5 (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period) := by
    rw [he]
    exact eLpNorm_sum_le (fun i _ => (totalMagnitude_memLp period 5 _ (hbL2 i)).1) (by norm_num)
  have hfin (i : Fin 4) (_hi : i ∈ (Finset.univ : Finset (Fin 4))) :
      eLpNorm (totalMagnitude period 5 (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period) ≠ ⊤ :=
    (totalMagnitude_memLp period 5 _ (hbL2 i)).eLpNorm_ne_top
  have hB := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 hfin) hA
  rw [ENNReal.toReal_sum hfin] at hB
  rw [Lp.norm_toLp]
  apply hB.trans
  apply Finset.sum_le_sum
  intro i _
  have h := totalMagnitude_L2_le period 5 (fieldDerivative period (standardDirection i) b) (hbL2 i)
  rw [Lp.norm_toLp] at h
  exact h

theorem mixedEnvelope_memLp (b h : LiftDomain period → ℂ)
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ w : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4, MemLp (iteratedFieldDerivative period w h) 2 (liftMeasure period)) :
    MemLp (mixedEnvelope period b h) 2 (liftMeasure period) :=
  ((totalMagnitude_memLp period 5 h hhL2).const_smul (gradientSobolevNorm period b)).add
    ((gradientMagnitude_memLp period b hbL2).const_smul (liftSobolevNorm period 5 h))

theorem mixedEnvelope_L2_le (b h : LiftDomain period → ℂ)
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ w : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4, MemLp (iteratedFieldDerivative period w h) 2 (liftMeasure period)) :
    ‖(mixedEnvelope_memLp period b h hbL2 hhL2).toLp (mixedEnvelope period b h)‖ ≤
      2 * gradientSobolevNorm period b * liftSobolevNorm period 5 h := by
  change ‖gradientSobolevNorm period b • (totalMagnitude_memLp period 5 h hhL2).toLp _ +
    liftSobolevNorm period 5 h • (gradientMagnitude_memLp period b hbL2).toLp _‖ ≤ _
  have hA := norm_add_le
    (gradientSobolevNorm period b • (totalMagnitude_memLp period 5 h hhL2).toLp (totalMagnitude period 5 h))
    (liftSobolevNorm period 5 h • (gradientMagnitude_memLp period b hbL2).toLp (gradientMagnitude period b))
  simp only [norm_smul, Real.norm_of_nonneg (gradientSobolevNorm_nonneg period b),
    Real.norm_of_nonneg (liftSobolevNorm_nonneg period 5 h)] at hA
  have hB := add_le_add
    (mul_le_mul_of_nonneg_left (totalMagnitude_L2_le period 5 h hhL2) (gradientSobolevNorm_nonneg period b))
    (mul_le_mul_of_nonneg_left (gradientMagnitude_L2_le period b hbL2) (liftSobolevNorm_nonneg period 5 h))
  have he (A B : ℝ) : A*B+B*A = 2*A*B := by ring
  exact hA.trans (hB.trans_eq (he _ _))

theorem mixedCommutator_pointwise_le (l : List (Fin 4)) (hl : l.length ≤ 6)
    (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ w : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4, MemLp (iteratedFieldDerivative period w h) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖mixedCommutator period l b h x‖ ≤ (6 * mixedProductConstant period) * mixedEnvelope period b h x := by
  have hA := prefixed_commutator_pointwise_le period [] l (by simpa using hl) b h hb hh hbL2 hhL2 x
  have hB := mul_le_mul_of_nonneg_right (show (l.length : ℝ) ≤ 6 by exact_mod_cast hl)
    (mul_nonneg (mixedProductConstant_nonneg period) (mixedEnvelope_nonneg period b h x))
  rw [← mul_assoc, ← mul_assoc] at hB
  exact hA.trans hB

/-- Every mixed commutator through order six is a genuine L² function. -/
theorem mixedCommutator_memLp (l : List (Fin 4)) (hl : l.length ≤ 6)
    (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ w : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4, MemLp (iteratedFieldDerivative period w h) 2 (liftMeasure period)) :
    MemLp (mixedCommutator period l b h) 2 (liftMeasure period) := by
  apply (mixedEnvelope_memLp period b h hbL2 hhL2).of_le_mul
    ((smoothField_continuous period _ (mixedCommutator_smooth period l b h hb hh)).aestronglyMeasurable)
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (mixedEnvelope_nonneg period b h x)]
  exact mixedCommutator_pointwise_le period l hl b h hb hh hbL2 hhL2 x

/-- The full mixed coordinate commutator bound, with no derivative loss. -/
theorem mixed_transport_commutator_L2 (l : List (Fin 4)) (hl : l.length ≤ 6)
    (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ w : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period w (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ w : Fin r → Fin 4, MemLp (iteratedFieldDerivative period w h) 2 (liftMeasure period)) :
    (eLpNorm (mixedCommutator period l b h) 2 (liftMeasure period)).toReal ≤
      (12 * mixedProductConstant period) * gradientSobolevNorm period b * liftSobolevNorm period 5 h := by
  have hq := mixedEnvelope_memLp period b h hbL2 hhL2
  have hA := eLpNorm_le_mul_eLpNorm_of_ae_le_mul (μ := liftMeasure period)
    (Filter.Eventually.of_forall (fun x => show ‖mixedCommutator period l b h x‖ ≤
      (6 * mixedProductConstant period) * ‖mixedEnvelope period b h x‖ by
      rw [Real.norm_of_nonneg (mixedEnvelope_nonneg period b h x)]
      exact mixedCommutator_pointwise_le period l hl b h hb hh hbL2 hhL2 x)) (2 : ℝ≥0∞)
  have hc : 0 ≤ 6 * mixedProductConstant period := mul_nonneg (by norm_num) (mixedProductConstant_nonneg period)
  have hfin : ENNReal.ofReal (6 * mixedProductConstant period) *
      eLpNorm (mixedEnvelope period b h) 2 (liftMeasure period) ≠ ⊤ := by finiteness
  have hB := ENNReal.toReal_mono hfin hA
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc] at hB
  have hC := mul_le_mul_of_nonneg_left (mixedEnvelope_L2_le period b h hbL2 hhL2) hc
  rw [Lp.norm_toLp] at hC
  have he (C A B : ℝ) : (6*C)*(2*A*B)=(12*C)*A*B := by ring
  exact hB.trans (hC.trans_eq (he _ _ _))

omit [Fact (0 < period)] in
theorem listDerivative_ofFn {n : ℕ} (w : Fin n → Fin 4) (f : LiftDomain period → ℂ) :
    listDerivative period (List.ofFn w) f = iteratedFieldDerivative period w f := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, listDerivative_cons, ih]
    rfl

/-- The same no-loss estimate in the finite-word convention used by the Sobolev jets. -/
theorem word_transport_commutator_L2 {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (b h : LiftDomain period → ℂ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ v : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period v (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ v : Fin r → Fin 4, MemLp (iteratedFieldDerivative period v h) 2 (liftMeasure period)) :
    (eLpNorm (iteratedFieldDerivative period w (b*h) - b*iteratedFieldDerivative period w h) 2 (liftMeasure period)).toReal ≤
      (12 * mixedProductConstant period) * gradientSobolevNorm period b * liftSobolevNorm period 5 h := by
  have hA := mixed_transport_commutator_L2 period (List.ofFn w) (by simpa using hn) b h hb hh hbL2 hhL2
  simpa only [mixedCommutator, listDerivative_ofFn] using hA

end EulerMixedCylinderTransport

end

section

/-! Actual full cylinder gradients from the coordinate derivative Sobolev norms. -/

namespace EulerCylinderGradient

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderCoordinates EulerVectorCylinder
open EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives EulerLiftedWeakDerivative
open scoped ENNReal ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- All low-order real vector derivative words are bounded by the actual H⁶ norm. -/
theorem vector_word_pointwise_le_H6 (q : ℕ) {m : ℕ} (hm : m ≤ 3) (w : Fin m → Fin 4)
    (f : LiftDomain period → Domain q) (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hfL2 : ∀ j ≤ 6, ∀ v : Fin j → Fin 4, MemLp (iteratedFieldDerivative period v f) 2 (liftMeasure period))
    (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w f x‖ ≤
      ((q : ℝ) * cylinderEmbeddingConstant period) * (85 * liftSobolevNorm period 6 f) := by
  have hA := vector_cylinder_pointwise_le_H3 period q (iteratedFieldDerivative period w f)
    (iteratedFieldDerivative_smooth period w f hf)
    (fun j hj v => word_memLp period (by omega : m+j ≤ 6) v w f hfL2) x
  exact hA.trans (mul_le_mul_of_nonneg_left (word_H3_le_H6 period hm w f)
    (mul_nonneg (Nat.cast_nonneg _) (cylinderEmbeddingConstant_nonneg period)))

section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [Fact (0 < period)] in
theorem tangent_coordinate_norm_le (v : LiftTangent) (i : Fin 4) :
    ‖coordinateEquiv.symm v i‖ ≤ ‖v‖ := by
  cases i using Fin.cases with
  | zero => simpa using norm_snd_le v
  | succ i => exact (PiLp.norm_apply_le v.1 i).trans (norm_fst_le v)

omit [Fact (0 < period)] in
/-- The full product-tangent operator norm is bounded by its four coordinate values. -/
theorem linear_norm_le_standard_sum (A : LiftTangent →L[ℝ] F) :
    ‖A‖ ≤ ∑ i : Fin 4, ‖A (standardDirection i)‖ := by
  apply A.opNorm_le_bound (Finset.sum_nonneg (fun _ _ => norm_nonneg _))
  intro v
  have he : (∑ i : Fin 4, (coordinateEquiv.symm v i) • EuclideanSpace.single i (1 : ℝ)) = coordinateEquiv.symm v := by
    ext i
    simp [Pi.single_apply, mul_ite]
  have hv : (∑ i : Fin 4, (coordinateEquiv.symm v i) • standardDirection i) = v := by
    change (∑ i : Fin 4, (coordinateEquiv.symm v i) • coordinateEquiv (EuclideanSpace.single i (1 : ℝ))) = v
    simp_rw [← map_smul]
    rw [← map_sum, he, ContinuousLinearEquiv.apply_symm_apply]
  have hA : A v = ∑ i : Fin 4, (coordinateEquiv.symm v i) • A (standardDirection i) := by
    simp_rw [← map_smul]
    rw [← map_sum, hv]
  rw [hA]
  calc
    _ ≤ ∑ i : Fin 4, ‖(coordinateEquiv.symm v i) • A (standardDirection i)‖ := norm_sum_le _ _
    _ = ∑ i : Fin 4, ‖coordinateEquiv.symm v i‖ * ‖A (standardDirection i)‖ := by simp only [norm_smul]
    _ ≤ ∑ i : Fin 4, ‖v‖ * ‖A (standardDirection i)‖ := by
      exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (tangent_coordinate_norm_le v i) (norm_nonneg _))
    _ = _ := by rw [← Finset.mul_sum]; ring

omit [Fact (0 < period)] in
theorem fieldFDeriv_norm_le_standard_sum (f : LiftDomain period → F) (x : LiftDomain period) :
    ‖fieldFDeriv period f x‖ ≤ ∑ i : Fin 4, ‖fieldDerivative period (standardDirection i) f x‖ :=
  linear_norm_le_standard_sum (fieldFDeriv period f x)

/-- Actual full gradient integrability follows from the four genuine coordinate derivatives. -/
theorem fieldFDeriv_memLp_of_coordinates (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hD : ∀ i : Fin 4, MemLp (fieldDerivative period (standardDirection i) f) 2 (liftMeasure period)) :
    MemLp (fieldFDeriv period f) 2 (liftMeasure period) := by
  have hsum : MemLp (fun x => ∑ i : Fin 4, ‖fieldDerivative period (standardDirection i) f x‖) 2 (liftMeasure period) :=
    memLp_finsetSum _ (fun i _ => (hD i).norm)
  have hc : Continuous (fieldFDeriv period f) := smoothField_continuous period _ (fieldFDeriv_smooth period f hf)
  apply hsum.of_le hc.aestronglyMeasurable
  filter_upwards [] with x
  rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
  exact fieldFDeriv_norm_le_standard_sum period f x

/-- The full-gradient L² norm is quantitatively bounded by the coordinate-gradient L² sum. -/
theorem fieldFDeriv_L2_le_coordinate_sum (f : LiftDomain period → F)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hD : ∀ i : Fin 4, MemLp (fieldDerivative period (standardDirection i) f) 2 (liftMeasure period)) :
    ‖(fieldFDeriv_memLp_of_coordinates period f hf hD).toLp (fieldFDeriv period f)‖ ≤
      ∑ i : Fin 4, (eLpNorm (fieldDerivative period (standardDirection i) f) 2 (liftMeasure period)).toReal := by
  have hA : eLpNorm (fieldFDeriv period f) 2 (liftMeasure period) ≤
      eLpNorm (fun x => ∑ i : Fin 4, ‖fieldDerivative period (standardDirection i) f x‖) 2 (liftMeasure period) := by
    apply eLpNorm_mono
    intro x
    rw [Real.norm_of_nonneg (Finset.sum_nonneg (fun _ _ => norm_nonneg _))]
    exact fieldFDeriv_norm_le_standard_sum period f x
  have he : (fun x => ∑ i : Fin 4, ‖fieldDerivative period (standardDirection i) f x‖) =
      ∑ i : Fin 4, (fun x => ‖fieldDerivative period (standardDirection i) f x‖) := by funext x; simp
  rw [he] at hA
  have hB := eLpNorm_sum_le (fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => (hD i).1.norm)
    (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  simp only [eLpNorm_norm] at hB
  have hC := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun i _ => (hD i).eLpNorm_ne_top)) (hA.trans hB)
  rw [ENNReal.toReal_sum (fun i _ => (hD i).eLpNorm_ne_top)] at hC
  rw [Lp.norm_toLp]
  exact hC

end General
end EulerCylinderGradient

end

section

/-! Real scalar and vector forms of the full mixed cylinder commutator estimate. -/

namespace EulerRealMixedTransport

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderAlgebra EulerMixedCylinderTransport
open EulerRealCylinder EulerVectorCylinder EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives
open scoped ENNReal ContDiff

variable (period : ℝ) [Fact (0 < period)]

/-- The sum of H⁵ norms of the four real coordinate derivatives of a scalar coefficient. -/
noncomputable def realGradientSobolevNorm (b : LiftDomain period → ℝ) : ℝ :=
  ∑ i : Fin 4, liftSobolevNorm period 5 (fieldDerivative period (standardDirection i) b)

theorem realGradientSobolevNorm_nonneg (b : LiftDomain period → ℝ) : 0 ≤ realGradientSobolevNorm period b :=
  Finset.sum_nonneg (fun _ _ => liftSobolevNorm_nonneg period 5 _)

omit [Fact (0 < period)] in
theorem complexField_fieldDerivative (i : Fin 4) (b : LiftDomain period → ℝ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x)) :
    fieldDerivative period (standardDirection i) (complexField period b) =
      complexField period (fieldDerivative period (standardDirection i) b) :=
  fieldDerivative_postcomp period Complex.ofRealCLM (standardDirection i) b hb

theorem complexField_gradientSobolevNorm (b : LiftDomain period → ℝ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x)) :
    gradientSobolevNorm period (complexField period b) = realGradientSobolevNorm period b := by
  apply Finset.sum_congr rfl
  intro i _
  rw [complexField_fieldDerivative period i b hb,
    complexField_sobolevNorm period 5 _ (fieldDerivative_smooth period _ b hb)]

omit [Fact (0 < period)] in
theorem complexField_mul (f g : LiftDomain period → ℝ) :
    complexField period f * complexField period g = complexField period (f*g) := by
  funext x
  exact (Complex.ofReal_mul _ _).symm

omit [Fact (0 < period)] in
theorem complexField_sub (f g : LiftDomain period → ℝ) :
    complexField period f - complexField period g = complexField period (f-g) := by
  funext x
  exact (Complex.ofReal_sub _ _).symm

omit [Fact (0 < period)] in
theorem complexField_commutator {n : ℕ} (w : Fin n → Fin 4) (b h : LiftDomain period → ℝ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x)) :
    iteratedFieldDerivative period w (complexField period b * complexField period h) -
      complexField period b * iteratedFieldDerivative period w (complexField period h) =
        complexField period (iteratedFieldDerivative period w (b*h)-b*iteratedFieldDerivative period w h) := by
  rw [complexField_mul, complexField_word period w (b*h) (fun x => (hb x).mul (hh x)),
    complexField_word period w h hh, complexField_mul, complexField_sub]

/-- The full real scalar mixed-word transport commutator bound. -/
theorem real_word_transport_commutator_L2 {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (b h : LiftDomain period → ℝ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ v : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period v (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ v : Fin r → Fin 4, MemLp (iteratedFieldDerivative period v h) 2 (liftMeasure period)) :
    (eLpNorm (iteratedFieldDerivative period w (b*h)-b*iteratedFieldDerivative period w h) 2 (liftMeasure period)).toReal ≤
      (12*mixedProductConstant period) * realGradientSobolevNorm period b * liftSobolevNorm period 5 h := by
  have hbC : ∀ i : Fin 4, ∀ r ≤ 5, ∀ v : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period v (fieldDerivative period (standardDirection i) (complexField period b)))
        2 (liftMeasure period) := by
    intro i r hr v
    rw [complexField_fieldDerivative period i b hb,
      complexField_word period v _ (fieldDerivative_smooth period _ b hb)]
    exact complexField_memLp period _ (hbL2 i r hr v)
  have hhC : ∀ r ≤ 5, ∀ v : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period v (complexField period h)) 2 (liftMeasure period) := by
    intro r hr v
    rw [complexField_word period v h hh]
    exact complexField_memLp period _ (hhL2 r hr v)
  have hA := word_transport_commutator_L2 period hn w (complexField period b) (complexField period h)
    (complexField_smooth period b hb) (complexField_smooth period h hh) hbC hhC
  rw [complexField_commutator period w b h hb hh, complexField_eLpNorm,
    complexField_gradientSobolevNorm period b hb, complexField_sobolevNorm period 5 h hh] at hA
  exact hA

/-- The corresponding real commutator is in L², not merely assigned an extended seminorm. -/
theorem real_word_commutator_memLp {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4)
    (b h : LiftDomain period → ℝ)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ v : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period v (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ v : Fin r → Fin 4, MemLp (iteratedFieldDerivative period v h) 2 (liftMeasure period)) :
    MemLp (iteratedFieldDerivative period w (b*h)-b*iteratedFieldDerivative period w h) 2 (liftMeasure period) := by
  have hbC : ∀ i : Fin 4, ∀ r ≤ 5, ∀ v : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period v (fieldDerivative period (standardDirection i) (complexField period b)))
        2 (liftMeasure period) := by
    intro i r hr v
    rw [complexField_fieldDerivative period i b hb,
      complexField_word period v _ (fieldDerivative_smooth period _ b hb)]
    exact complexField_memLp period _ (hbL2 i r hr v)
  have hhC : ∀ r ≤ 5, ∀ v : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period v (complexField period h)) 2 (liftMeasure period) := by
    intro r hr v
    rw [complexField_word period v h hh]
    exact complexField_memLp period _ (hhL2 r hr v)
  have hA := mixedCommutator_memLp period (List.ofFn w) (by simpa using hn)
    (complexField period b) (complexField period h) (complexField_smooth period b hb) (complexField_smooth period h hh) hbC hhC
  simp only [mixedCommutator, listDerivative_ofFn] at hA
  rw [complexField_commutator period w b h hb hh] at hA
  have hs : ∀ x, ContDiff ℝ ∞ (localFieldLift period
      (iteratedFieldDerivative period w (b*h)-b*iteratedFieldDerivative period w h) x) :=
    fun x => (iteratedFieldDerivative_smooth period w (b*h) (fun y => (hb y).mul (hh y)) x).sub
      ((hb x).mul (iteratedFieldDerivative_smooth period w h hh x))
  apply hA.of_le (smoothField_continuous period _ hs).aestronglyMeasurable
  filter_upwards [] with x
  exact (Complex.norm_real _).ge

/-- The actual scalar-coefficient commutator acting on a real vector field. -/
noncomputable def vectorCommutator {n : ℕ} (w : Fin n → Fin 4) (q : ℕ)
    (b : LiftDomain period → ℝ) (h : LiftDomain period → Domain q) : LiftDomain period → Domain q :=
  iteratedFieldDerivative period w (fun x => b x • h x) -
    (fun x => b x • iteratedFieldDerivative period w h x)

omit [Fact (0 < period)] in
theorem coordinate_vectorCommutator {n : ℕ} (w : Fin n → Fin 4) (q : ℕ) (i : Fin q)
    (b : LiftDomain period → ℝ) (h : LiftDomain period → Domain q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x)) :
    coordinate q i ∘ vectorCommutator period w q b h =
      iteratedFieldDerivative period w (b*(coordinate q i ∘ h)) -
        b*iteratedFieldDerivative period w (coordinate q i ∘ h) := by
  rw [← coordinate_smul]
  have hs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (fun y => b y • h y) x) := fun x => (hb x).smul (hh x)
  rw [iteratedFieldDerivative_postcomp period (coordinate q i) w (fun x => b x • h x) hs,
    iteratedFieldDerivative_postcomp period (coordinate q i) w h hh]
  funext x
  simp [vectorCommutator, Function.comp_def, map_sub, map_smul, smul_eq_mul]

/-- The full mixed transport commutator for real vector fields on the cylinder. -/
theorem vector_word_transport_commutator_L2 {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4) (q : ℕ)
    (b : LiftDomain period → ℝ) (h : LiftDomain period → Domain q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ v : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period v (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ v : Fin r → Fin 4, MemLp (iteratedFieldDerivative period v h) 2 (liftMeasure period)) :
    (eLpNorm (vectorCommutator period w q b h) 2 (liftMeasure period)).toReal ≤
      ((q : ℝ) * (12*mixedProductConstant period)) * realGradientSobolevNorm period b * liftSobolevNorm period 5 h := by
  have hcoords (i : Fin q) : MemLp (fun x => vectorCommutator period w q b h x i) 2 (liftMeasure period) := by
    have hA := real_word_commutator_memLp period hn w b (coordinate q i ∘ h) hb (postcomp_smooth period _ h hh)
      hbL2 (fun r hr v => postcomp_word_memLp period hr _ h hh hhL2 v)
    rw [← coordinate_vectorCommutator period w q i b h hb hh] at hA
    exact hA
  have hA := vector_eLpNorm_le_sum_coordinates period q (vectorCommutator period w q b h) hcoords
  have hB := ENNReal.toReal_mono (ENNReal.sum_ne_top.2 (fun i _ => (hcoords i).eLpNorm_ne_top)) hA
  rw [ENNReal.toReal_sum (fun i _ => (hcoords i).eLpNorm_ne_top)] at hB
  have hC (i : Fin q) : (eLpNorm (fun x => vectorCommutator period w q b h x i) 2 (liftMeasure period)).toReal ≤
      (12*mixedProductConstant period) * realGradientSobolevNorm period b * liftSobolevNorm period 5 h := by
    change (eLpNorm (coordinate q i ∘ vectorCommutator period w q b h) 2 (liftMeasure period)).toReal ≤ _
    rw [coordinate_vectorCommutator period w q i b h hb hh]
    have hbound := real_word_transport_commutator_L2 period hn w b (coordinate q i ∘ h) hb
      (postcomp_smooth period _ h hh) hbL2 (fun r hr v => postcomp_word_memLp period hr _ h hh hhL2 v)
    exact hbound.trans (mul_le_mul_of_nonneg_left
      (postcomp_sobolevNorm_le period 5 _ (coordinate_norm_le q i) h hh hhL2)
      (mul_nonneg (mul_nonneg (by norm_num) (mixedProductConstant_nonneg period)) (realGradientSobolevNorm_nonneg period b)))
  have hD := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin q))) => hC i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hD
  have he (q C A B : ℝ) : q*(C*A*B)=(q*C)*A*B := by ring
  exact hB.trans (hD.trans_eq (he _ _ _ _))

/-- The full real vector transport commutator belongs to L² under the same derivative hypotheses. -/
theorem vector_word_commutator_memLp {n : ℕ} (hn : n ≤ 6) (w : Fin n → Fin 4) (q : ℕ)
    (b : LiftDomain period → ℝ) (h : LiftDomain period → Domain q)
    (hb : ∀ x, ContDiff ℝ ∞ (localFieldLift period b x))
    (hh : ∀ x, ContDiff ℝ ∞ (localFieldLift period h x))
    (hbL2 : ∀ i : Fin 4, ∀ r ≤ 5, ∀ v : Fin r → Fin 4,
      MemLp (iteratedFieldDerivative period v (fieldDerivative period (standardDirection i) b)) 2 (liftMeasure period))
    (hhL2 : ∀ r ≤ 5, ∀ v : Fin r → Fin 4, MemLp (iteratedFieldDerivative period v h) 2 (liftMeasure period)) :
    MemLp (vectorCommutator period w q b h) 2 (liftMeasure period) := by
  have hcoords (i : Fin q) : MemLp (fun x => vectorCommutator period w q b h x i) 2 (liftMeasure period) := by
    have hA := real_word_commutator_memLp period hn w b (coordinate q i ∘ h) hb (postcomp_smooth period _ h hh)
      hbL2 (fun r hr v => postcomp_word_memLp period hr _ h hh hhL2 v)
    rw [← coordinate_vectorCommutator period w q i b h hb hh] at hA
    exact hA
  have hs : ∀ x, ContDiff ℝ ∞ (localFieldLift period (vectorCommutator period w q b h) x) := by
    intro x
    exact (iteratedFieldDerivative_smooth period w (fun y => b y • h y) (fun y => (hb y).smul (hh y)) x).sub
      ((hb x).smul (iteratedFieldDerivative_smooth period w h hh x))
  refine ⟨(smoothField_continuous period _ hs).aestronglyMeasurable, ?_⟩
  exact (vector_eLpNorm_le_sum_coordinates period q _ hcoords).trans_lt
    (ENNReal.sum_lt_top.2 (fun i _ => (hcoords i).eLpNorm_lt_top))

end EulerRealMixedTransport

end

section

/-! Genuine approximate identities for the lifted L² translation representation. -/


namespace EulerCylinderMollifier

open MeasureTheory InnerProductSpace EulerLiftedGradientSpace EulerCylinderCoordinates
  EulerSobolev EulerNoncompactTransport EulerSpatialSobolevInverse
open scoped ContDiff ENNReal NNReal Topology Convolution

variable (period : ℝ) [Fact (0 < period)]

/-- Actual cylinder translations act strongly continuously on L². -/
theorem translation_continuous (f : LiftL2 period) :
    Continuous (fun a : LiftDomain period => translation period a f) := by
  let g : LiftDomain period → C(LiftDomain period, LiftDomain period) :=
    fun a => ⟨fun x => x + a, continuous_id.add_const a⟩
  have hg : Continuous g := ContinuousMap.continuous_of_continuous_uncurry g
    (continuous_snd.add continuous_fst)
  have h := (continuous_const : Continuous (fun _ : LiftDomain period => f)).compMeasurePreservingLp
    hg (fun a => measurePreserving_translation period a) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
  convert h using 1
  funext a
  rfl

omit [Fact (0 < period)] in
theorem euclideanCover_continuous : Continuous (euclideanCover period) := by
  exact ((continuous_fst).prodMk ((AddCircle.continuous_mk' period).comp continuous_snd)).comp coordinateEquiv.continuous

omit [Fact (0 < period)] in
theorem euclideanCover_add (x y : Domain 4) :
    euclideanCover period (x + y) = euclideanCover period x + euclideanCover period y := by
  simp [euclideanCover, coveringMap, map_add]

omit [Fact (0 < period)] in
theorem euclideanCover_zero : euclideanCover period 0 = 0 := by
  ext i <;> simp [euclideanCover, coveringMap]

/-- The actual L² translation orbit in Euclidean covering coordinates. -/
def orbit (f : LiftL2 period) (x : Domain 4) : LiftL2 period :=
  translation period (euclideanCover period x) f

theorem orbit_continuous (f : LiftL2 period) : Continuous (orbit period f) :=
  (translation_continuous period f).comp (euclideanCover_continuous period)

@[simp]
theorem orbit_zero (f : LiftL2 period) : orbit period f 0 = f := by
  simp [orbit, euclideanCover_zero, translation_zero]

theorem orbit_norm (f : LiftL2 period) (x : Domain 4) : ‖orbit period f x‖ = ‖f‖ :=
  translation_norm period _ f

/-- A normalized approximate-identity bump with radii tending to zero. -/
def mollifierBump (n : ℕ) : ContDiffBump (0 : Domain 4) where
  rIn := cutoffScale n
  rOut := 2 * cutoffScale n
  rIn_pos := cutoffScale_pos n
  rIn_lt_rOut := by have h := cutoffScale_pos n; linarith

/-- The real smooth compact approximate-identity kernel. -/
def mollifierKernel (n : ℕ) : Domain 4 → ℝ := (mollifierBump n).normed volume

theorem mollifierKernel_smooth (n : ℕ) : ContDiff ℝ ∞ (mollifierKernel n) :=
  (mollifierBump n).contDiff_normed

theorem mollifierKernel_compact (n : ℕ) : HasCompactSupport (mollifierKernel n) :=
  (mollifierBump n).hasCompactSupport_normed

theorem mollifierKernel_nonneg (n : ℕ) (x : Domain 4) : 0 ≤ mollifierKernel n x :=
  (mollifierBump n).nonneg_normed x

theorem mollifierKernel_integral (n : ℕ) : ∫ x, mollifierKernel n x = 1 :=
  (mollifierBump n).integral_normed

/-- Bochner convolution of the actual L² orbit with the smooth approximate identity. -/
def smoothOrbit (n : ℕ) (f : LiftL2 period) : Domain 4 → LiftL2 period :=
  convolution (mollifierKernel n) (orbit period f) (ContinuousLinearMap.lsmul ℝ ℝ) volume

/-- The actual L² mollification; its expected representative is the classical periodic convolution. -/
def mollify (n : ℕ) (f : LiftL2 period) : LiftL2 period := smoothOrbit period n f 0

theorem smoothOrbit_contDiff (n : ℕ) (f : LiftL2 period) : ContDiff ℝ ∞ (smoothOrbit period n f) :=
  (mollifierKernel_compact n).contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (mollifierKernel_smooth n) (orbit_continuous period f).locallyIntegrable

/-- These actual smoothings converge strongly in the genuine cylinder L² space. -/
theorem mollify_tendsto (f : LiftL2 period) :
    Filter.Tendsto (fun n => mollify period n f) Filter.atTop (𝓝 f) := by
  have hr : Filter.Tendsto (fun n => (mollifierBump n).rOut) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [mollifierBump, mul_zero] using cutoffScale_tendsto.const_mul 2
  have h := ContDiffBump.convolution_tendsto_right_of_continuous (μ := (volume : Measure (Domain 4)))
    hr (orbit_continuous period f) 0
  simpa only [orbit_zero, mollify, smoothOrbit, mollifierKernel] using h

theorem mollify_eq_integral (n : ℕ) (f : LiftL2 period) :
    mollify period n f = ∫ y : Domain 4, mollifierKernel n y • orbit period f (-y) := by
  simp only [mollify, smoothOrbit, convolution_def, ContinuousLinearMap.lsmul_apply, zero_sub]

theorem kernel_orbit_integrable (n : ℕ) (f : LiftL2 period) :
    Integrable (fun y : Domain 4 => mollifierKernel n y • orbit period f (-y)) :=
  ((mollifierKernel_smooth n).continuous.smul ((orbit_continuous period f).comp continuous_neg)).integrable_of_hasCompactSupport
    (mollifierKernel_compact n).smul_right

/-- Smoothing is contractive in the actual cylinder L² norm. -/
theorem mollify_norm_le (n : ℕ) (f : LiftL2 period) : ‖mollify period n f‖ ≤ ‖f‖ := by
  rw [mollify_eq_integral]
  have h := norm_integral_le_of_norm_le
    (((mollifierBump n).integrable_normed (μ := (volume : Measure (Domain 4)))).mul_const ‖f‖)
    (f := fun y : Domain 4 => mollifierKernel n y • orbit period f (-y)) ?_
  · simpa only [integral_mul_const, mollifierKernel, (mollifierBump n).integral_normed, one_mul] using h
  apply Filter.Eventually.of_forall
  intro y
  rw [norm_smul, orbit_norm, Real.norm_eq_abs, abs_of_nonneg (mollifierKernel_nonneg n y)]
  exact le_rfl

theorem mollify_add (n : ℕ) (f g : LiftL2 period) :
    mollify period n (f + g) = mollify period n f + mollify period n g := by
  simp only [mollify_eq_integral, orbit, map_add, smul_add]
  exact integral_add (kernel_orbit_integrable period n f) (kernel_orbit_integrable period n g)

theorem mollify_smul (n : ℕ) (c : ℝ) (f : LiftL2 period) :
    mollify period n (c • f) = c • mollify period n f := by
  simp only [mollify_eq_integral, orbit, map_smul]
  simp_rw [smul_comm (mollifierKernel n _) c]
  exact integral_smul c _

/-- The actual linear averaging map associated with a smooth compact kernel. -/
def mollifierLinearMap (n : ℕ) : LiftL2 period →ₗ[ℝ] LiftL2 period where
  toFun := mollify period n
  map_add' := mollify_add period n
  map_smul' := mollify_smul period n

/-- The bounded L² approximate-identity operator, with operator norm at most one. -/
def mollifierOperator (n : ℕ) : LiftL2 period →L[ℝ] LiftL2 period :=
  (mollifierLinearMap period n).mkContinuous 1 (fun f => by
    change ‖mollify period n f‖ ≤ 1 * ‖f‖
    simpa using mollify_norm_le period n f)

theorem mollifierOperator_apply (n : ℕ) (f : LiftL2 period) :
    mollifierOperator period n f = mollify period n f := rfl

theorem mollifierOperator_norm_le (n : ℕ) : ‖mollifierOperator period n‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun f => by
    change ‖mollify period n f‖ ≤ 1 * ‖f‖
    simpa using mollify_norm_le period n f)

/-- The averaging operator commutes with every actual spatial or angular translation. -/
theorem mollify_translation (n : ℕ) (a : LiftDomain period) (f : LiftL2 period) :
    translation period a (mollify period n f) = mollify period n (translation period a f) := by
  rw [mollify_eq_integral, mollify_eq_integral]
  change (translation period a).toContinuousLinearMap
    (∫ y : Domain 4, mollifierKernel n y • orbit period f (-y)) = _
  rw [← (translation period a).toContinuousLinearMap.integral_comp_comm (kernel_orbit_integrable period n f)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [map_smul, orbit]
  change mollifierKernel n y • translation period a (translation period (euclideanCover period (-y)) f) = _
  rw [translation_add, translation_add, add_comm a]

/-- Smoothing produces actual strong Sobolev jets and commutes with every derivative word. -/
def mollifyJet {directions : Fin 4 → LiftTangent} {s : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions s f) (n : ℕ) :
    SpatialJet period directions s (mollify period n f) :=
  EulerPressureJetIdentities.SpatialJet.map (mollifierOperator period n)
    (mollify_translation period n) J

theorem mollifyJet_word {directions : Fin 4 → LiftTangent} {s k : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions s f) (n : ℕ) (w : Fin k → Fin 4) :
    (mollifyJet period J n).word w = mollify period n (J.word w) :=
  EulerPressureJetIdentities.SpatialJet.map_word J (mollifierOperator period n)
    (mollify_translation period n) w

/-- Every finite actual derivative word converges strongly under the same mollification. -/
theorem mollifyJet_word_tendsto {directions : Fin 4 → LiftTangent} {s k : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions s f) (w : Fin k → Fin 4) :
    Filter.Tendsto (fun n => (mollifyJet period J n).word w) Filter.atTop (𝓝 (J.word w)) := by
  simp only [mollifyJet_word]
  exact mollify_tendsto period (J.word w)

theorem sub_word {directions : Fin 4 → LiftTangent} {s k : ℕ} {f g : LiftL2 period}
    (J : SpatialJet period directions s f) (K : SpatialJet period directions s g)
    (w : Fin k → Fin 4) : (J.sub K).word w = J.word w - K.word w := by
  induction s generalizing f g k with
  | zero => cases J; cases K; cases k <;> simp [SpatialJet.sub, SpatialJet.word]
  | succ s ih =>
    cases J with
    | succ df lower hd =>
      cases K with
      | succ dg lowerG hG =>
        cases k with
        | zero => simp
        | succ k =>
          simp only [SpatialJet.sub, SpatialJet.word_succ]
          exact ih (lower _) (lowerG _) _

/-- The same genuine mollifiers converge in every finite Sobolev jet norm. -/
theorem mollifyJet_sobolevNorm_tendsto {directions : Fin 4 → LiftTangent} {s : ℕ} {f : LiftL2 period}
    (J : SpatialJet period directions s f) :
    Filter.Tendsto (fun n => ((mollifyJet period J n).sub J).sobolevNorm) Filter.atTop (𝓝 0) := by
  have hword : ∀ k (w : Fin k → Fin 4), Filter.Tendsto
      (fun n => ‖mollify period n (J.word w) - J.word w‖) Filter.atTop (𝓝 (0 : ℝ)) := by
    intro k w
    simpa using ((mollify_tendsto period (J.word w)).sub_const (J.word w)).norm
  have hlevel : ∀ k, Filter.Tendsto (fun n => ∑ w : Fin k → Fin 4,
      ‖mollify period n (J.word w) - J.word w‖) Filter.atTop (𝓝 (0 : ℝ)) := by
    intro k
    simpa using tendsto_finsetSum (s := (Finset.univ : Finset (Fin k → Fin 4))) (fun w _ => hword k w)
  have h := tendsto_finsetSum (s := Finset.range (s + 1)) (fun k _ => hlevel k)
  simpa only [SpatialJet.sobolevNorm_eq_sum_words, sub_word, mollifyJet_word, Finset.sum_const_zero] using h

/-- The smooth Hilbert-valued convolution is exactly the translation orbit of the mollified field. -/
theorem smoothOrbit_eq_orbit_mollify (n : ℕ) (f : LiftL2 period) (x : Domain 4) :
    smoothOrbit period n f x = orbit period (mollify period n f) x := by
  rw [orbit, mollify_eq_integral]
  change _ = (translation period (euclideanCover period x)).toContinuousLinearMap
    (∫ y : Domain 4, mollifierKernel n y • orbit period f (-y))
  rw [← (translation period (euclideanCover period x)).toContinuousLinearMap.integral_comp_comm
    (kernel_orbit_integrable period n f)]
  simp only [smoothOrbit, convolution_def, ContinuousLinearMap.lsmul_apply]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  simp only [map_smul, orbit]
  change mollifierKernel n y • translation period (euclideanCover period (x - y)) f =
    mollifierKernel n y • translation period (euclideanCover period x)
      (translation period (euclideanCover period (-y)) f)
  rw [translation_add, ← euclideanCover_add, sub_eq_add_neg]

/-- Mollification produces C∞ vectors for the genuine L² translation representation. -/
theorem mollify_orbit_contDiff (n : ℕ) (f : LiftL2 period) :
    ContDiff ℝ ∞ (orbit period (mollify period n f)) := by
  have heq : orbit period (mollify period n f) = smoothOrbit period n f := by
    funext x
    exact (smoothOrbit_eq_orbit_mollify period n f x).symm
  rw [heq]
  exact smoothOrbit_contDiff period n f

/-- A single sequence of genuine mollifiers approximates every derivative order with
geometrically small errors once that order has entered the diagonal. -/
theorem mollify_diagonal_sequence {directions : Fin 4 → LiftTangent} {f : LiftL2 period}
    (J : ∀ s : ℕ, SpatialJet period directions s f) :
    ∃ index : ℕ → ℕ, (∀ n, n ≤ index n) ∧
      ∀ n s, s ≤ n → ((mollifyJet period (J s) (index n)).sub (J s)).sobolevNorm ≤ (1 / 2 : ℝ) ^ n := by
  have hex : ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧
      ∀ s ≤ n, ((mollifyJet period (J s) k).sub (J s)).sobolevNorm ≤ (1 / 2 : ℝ) ^ n := by
    intro n
    have hsum := tendsto_finsetSum (s := Finset.range (n + 1))
      (fun s _ => mollifyJet_sobolevNorm_tendsto period (J s))
    have heps : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
    have hsmall : ∀ᶠ k in Filter.atTop,
        (∑ s ∈ Finset.range (n + 1), ((mollifyJet period (J s) k).sub (J s)).sobolevNorm) <
          (1 / 2 : ℝ) ^ n := by
      have hsum0 : Filter.Tendsto (fun k => ∑ s ∈ Finset.range (n + 1),
          ((mollifyJet period (J s) k).sub (J s)).sobolevNorm) Filter.atTop (𝓝 (0 : ℝ)) := by
        simpa only [Finset.sum_const_zero] using hsum
      exact hsum0.eventually (gt_mem_nhds heps)
    obtain ⟨k, hkn, hk⟩ := ((Filter.eventually_ge_atTop n).and hsmall).exists
    refine ⟨k, hkn, fun s hs => ?_⟩
    have hs' : s ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
    exact (Finset.single_le_sum (fun j _ => ((mollifyJet period (J j) k).sub (J j)).nonneg) hs').trans hk.le
  choose index hindex using hex
  exact ⟨index, fun n => (hindex n).1, fun n s hs => (hindex n).2 s hs⟩

end EulerCylinderMollifier

end

section

/-! Set integration as a bounded functional on L², and its commutation with Bochner averages. -/


namespace EulerSetIntegralL2

open MeasureTheory
open scoped ENNReal NNReal Topology

variable {X V : Type*} [MeasurableSpace X] {μ : Measure X}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Integration on a finite-measure set as a genuine bounded linear map on L². -/
def setIntegralL2 (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤) : Lp V 2 μ →L[ℝ] V :=
  (ContinuousLinearMap.lsmul ℝ ℝ).lpPairing μ 2 2
    (indicatorConstLp 2 hs hμs (1 : ℝ))

theorem setIntegralL2_apply (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (f : Lp V 2 μ) : setIntegralL2 s hs hμs f = ∫ x in s, f x ∂μ := by
  rw [setIntegralL2, ContinuousLinearMap.lpPairing_eq_integral]
  calc
    _ = ∫ x, s.indicator (fun y => f y) x ∂μ := by
      apply integral_congr_ae
      filter_upwards [indicatorConstLp_coeFn (p := 2) (hs := hs) (hμs := hμs) (c := (1 : ℝ))] with x hx
      rw [hx]
      by_cases hxs : x ∈ s
      · simp [hxs]
      · simp [hxs]
    _ = _ := integral_indicator hs

/-- Bochner averaging of L² elements commutes with integration on every finite-measure set. -/
theorem setIntegral_integral_L2 {Y : Type*} [MeasurableSpace Y] {ν : Measure Y}
    (s : Set X) (hs : MeasurableSet s) (hμs : μ s ≠ ⊤)
    (F : Y → Lp V 2 μ) (hF : Integrable F ν) :
    (∫ x in s, (∫ y, F y ∂ν) x ∂μ) = ∫ y, ∫ x in s, F y x ∂μ ∂ν := by
  rw [← setIntegralL2_apply s hs hμs,
    ← (setIntegralL2 s hs hμs).integral_comp_comm hF]
  simp_rw [setIntegralL2_apply]

section Cylinder

open EulerLiftedGradientSpace EulerCylinderCoordinates EulerCylinderMollifier EulerSobolev

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
theorem euclideanCover_neg (y : Domain 4) : euclideanCover period (-y) = -euclideanCover period y := by
  simp [euclideanCover, coveringMap, map_neg]

/-- The Bochner L² mollifier and the classical convolution have the same iterated finite-set integrals. -/
theorem mollify_setIntegral (n : ℕ) (f : LiftL2 period) (s : Set (LiftDomain period))
    (hs : MeasurableSet s) (hμs : liftMeasure period s ≠ ⊤) :
    (∫ x in s, mollify period n f x ∂liftMeasure period) =
      ∫ y : Domain 4, ∫ x in s, mollifierKernel n y • f (x - euclideanCover period y)
        ∂liftMeasure period := by
  rw [mollify_eq_integral, setIntegral_integral_L2 s hs hμs _ (kernel_orbit_integrable period n f)]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul (mollifierKernel n y) (orbit period f (-y))),
    ae_restrict_of_ae (translation_ae period (euclideanCover period (-y)) f)] with x hx hy
  rw [hx]
  change mollifierKernel n y • (translation period (euclideanCover period (-y)) f) x = _
  rw [hy, euclideanCover_neg, sub_eq_add_neg]

end Cylinder

end EulerSetIntegralL2

end

section

/-! Classical smooth cylinder representatives obtained by Euclidean mollification. -/

namespace EulerCoverMollification

open MeasureTheory EulerSobolev EulerCylinderCoordinates EulerLiftedGradientSpace EulerMetricTransport
open scoped ContDiff ENNReal Convolution Topology

variable (period : ℝ) [Fact (0 < period)]

omit [Fact (0 < period)] in
theorem euclideanCover_add (z w : Domain 4) :
    euclideanCover period (z+w) = euclideanCover period z + euclideanCover period w := by
  simp [euclideanCover, coveringMap, map_add]

omit [Fact (0 < period)] in
theorem euclideanCover_sub (z w : Domain 4) :
    euclideanCover period (z-w) = euclideanCover period z - euclideanCover period w := by
  simp [euclideanCover, coveringMap, map_sub]

omit [Fact (0 < period)] in
theorem euclideanCover_surjective : Function.Surjective (euclideanCover period) := by
  intro x
  obtain ⟨v, hv⟩ := (coveringMap_isOpenQuotient period).surjective x
  refine ⟨coordinateEquiv.symm v, ?_⟩
  simpa only [euclideanCover, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hv

section Integrability
variable {F : Type*} [NormedAddCommGroup F]

/-- L² cylinder fields have locally integrable periodic lifts to the Euclidean covering space. -/
theorem locallyIntegrable_cover (f : LiftDomain period → F) (hf : MemLp f 2 (liftMeasure period)) :
    LocallyIntegrable (f ∘ euclideanCover period) (volume : Measure (Domain 4)) := by
  intro x
  have hT : 0 < period := Fact.out
  let a : ℝ := x 0 - period/2
  have hsubset : Metric.ball x (period/4) ⊆ {z : Domain 4 | z 0 ∈ Set.Ioc a (a+period)} := by
    intro z hz
    have hd : ‖z-x‖ < period/4 := by simpa only [Metric.mem_ball, dist_eq_norm] using hz
    have hc : |z 0-x 0| ≤ ‖z-x‖ := PiLp.norm_apply_le (z-x) 0
    have hh := abs_le.mp (hc.trans hd.le)
    change a < z 0 ∧ z 0 ≤ a+period
    dsimp [a]
    constructor <;> linarith
  have hmeasure : (volume : Measure (Domain 4)).restrict (Metric.ball x (period/4)) ≤ stripMeasure period a :=
    Measure.restrict_mono hsubset le_rfl
  have hb : MemLp (f ∘ euclideanCover period) 2
      ((volume : Measure (Domain 4)).restrict (Metric.ball x (period/4))) :=
    MemLp.mono_measure hmeasure (memLp_cover period f hf a)
  have : Fact ((volume : Measure (Domain 4)) (Metric.ball x (period/4)) < ⊤) := ⟨measure_ball_lt_top⟩
  exact ⟨Metric.ball x (period/4), Metric.ball_mem_nhds x (by positivity), hb.integrable (by norm_num)⟩

end Integrability

section Convolution
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Euclidean convolution of the periodic lift with a normalized compact bump. -/
noncomputable def coverConvolution (φ : ContDiffBump (0 : Domain 4)) (f : LiftDomain period → F) : Domain 4 → F :=
  φ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f ∘ euclideanCover period)

/-- The same convolution defined directly on the cylinder, with the usual negative translation. -/
noncomputable def cylinderConvolution (φ : ContDiffBump (0 : Domain 4))
    (f : LiftDomain period → F) (x : LiftDomain period) : F :=
  ∫ y : Domain 4, φ.normed volume y • f (x - euclideanCover period y)

omit [Fact (0 < period)] [CompleteSpace F] in
theorem cylinderConvolution_cover (φ : ContDiffBump (0 : Domain 4)) (f : LiftDomain period → F)
    (z : Domain 4) :
    cylinderConvolution period φ f (euclideanCover period z) = coverConvolution period φ f z := by
  rw [coverConvolution, convolution_def]
  apply integral_congr_ae
  filter_upwards [] with y
  simp only [ContinuousLinearMap.lsmul_apply, Function.comp_apply, euclideanCover_sub]

omit [CompleteSpace F] in
/-- The classical covering-space convolution is genuinely C∞. -/
theorem coverConvolution_smooth (φ : ContDiffBump (0 : Domain 4)) (f : LiftDomain period → F)
    (hf : MemLp f 2 (liftMeasure period)) : ContDiff ℝ ∞ (coverConvolution period φ f) :=
  φ.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
    (φ.contDiff_normed (n := (⊤ : ℕ∞))) (locallyIntegrable_cover period f hf)

omit [CompleteSpace F] in
/-- The convolution descends to a C∞ cylinder field in the actual local covering coordinates. -/
theorem cylinderConvolution_smooth (φ : ContDiffBump (0 : Domain 4)) (f : LiftDomain period → F)
    (hf : MemLp f 2 (liftMeasure period)) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (cylinderConvolution period φ f) x) := by
  intro x
  obtain ⟨z, hz⟩ := euclideanCover_surjective period x
  have he : localFieldLift period (cylinderConvolution period φ f) x =
      fun v => coverConvolution period φ f (z + coordinateEquiv.symm v) := by
    funext v
    rw [← cylinderConvolution_cover, euclideanCover_add, hz]
    congr 1
  rw [he]
  exact (coverConvolution_smooth period φ f hf).comp (contDiff_const.add coordinateEquiv.symm.contDiff)

omit [Fact (0 < period)] [CompleteSpace F] in
/-- The covering-space convolution is periodic in the angular direction. -/
theorem coverConvolution_periodic (φ : ContDiffBump (0 : Domain 4)) (f : LiftDomain period → F) :
    Function.Periodic (coverConvolution period φ f) (EuclideanSpace.single 0 period) := by
  intro z
  rw [← cylinderConvolution_cover, ← cylinderConvolution_cover, euclideanCover_add]
  have hz : euclideanCover period (EuclideanSpace.single 0 period) = 0 := by
    apply Prod.ext
    · ext i
      simp [euclideanCover, coveringMap]
    · simp [euclideanCover, coveringMap]
  rw [hz, add_zero]

/-- Normalized shrinking bump convolutions recover the original covering-space function almost everywhere. -/
theorem ae_coverConvolution_tendsto {φ : ℕ → ContDiffBump (0 : Domain 4)}
    (hφ : Filter.Tendsto (fun n => (φ n).rOut) Filter.atTop (𝓝 0))
    (hshape : ∀ᶠ n in Filter.atTop, (φ n).rOut ≤ 2*(φ n).rIn)
    (f : LiftDomain period → F) (hf : MemLp f 2 (liftMeasure period)) :
    ∀ᵐ z ∂(volume : Measure (Domain 4)), Filter.Tendsto (fun n => coverConvolution period (φ n) f z)
      Filter.atTop (𝓝 (f (euclideanCover period z))) :=
  ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable hφ hshape (locallyIntegrable_cover period f hf)

end Convolution
end EulerCoverMollification

end

section

/-! The finite-set Fubini bridge identifying classical and L² cylinder mollification. -/

namespace EulerCoverMollificationFubini

open MeasureTheory EulerSobolev EulerCylinderCoordinates EulerCoverMollification EulerLiftedGradientSpace
open scoped ENNReal ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- The elementary L²-to-L¹ bound on an arbitrary finite-measure set. -/
theorem finite_set_integral_norm_le (f : LiftDomain period → Vector3)
    (hf : MemLp f 2 (liftMeasure period)) (K : Set (LiftDomain period))
    (hK : liftMeasure period K < ⊤) :
    (∫ x in K, ‖f x‖ ∂liftMeasure period) ≤
      (eLpNorm f 2 (liftMeasure period)).toReal * (liftMeasure period K).toReal ^ (1/2 : ℝ) := by
  have hA := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ℝ≥0∞)) (q := 2)
    (by norm_num) (hf.restrict K).1
  norm_num only [ENNReal.toReal_one, ENNReal.toReal_ofNat, one_div, inv_one, Measure.restrict_apply_univ] at hA
  have hB : eLpNorm f 2 ((liftMeasure period).restrict K) * (liftMeasure period K)^(1/2 : ℝ) ≤
      eLpNorm f 2 (liftMeasure period) * (liftMeasure period K)^(1/2 : ℝ) :=
    mul_le_mul' (eLpNorm_mono_measure f (Measure.restrict_le_self (s := K))) le_rfl
  have hfin : eLpNorm f 2 (liftMeasure period) * (liftMeasure period K) ^ (1/2 : ℝ) ≠ ⊤ := by finiteness
  have hC := ENNReal.toReal_mono hfin (hA.trans hB)
  rw [integral_norm_eq_lintegral_enorm (hf.restrict K).1, ← eLpNorm_one_eq_lintegral_enorm]
  convert hC using 1
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow]

omit [Fact (0 < period)] in
/-- The Euclidean covering map is continuous. -/
theorem euclideanCover_continuous : Continuous (euclideanCover period) :=
  (coveringMap_isOpenQuotient period).isQuotientMap.continuous.comp coordinateEquiv.continuous

/-- The convolution kernel is jointly integrable over the kernel variable and any finite cylinder set. -/
theorem kernel_integrable_prod (φ : ContDiffBump (0 : Domain 4)) (U : LiftL2 period)
    (K : Set (LiftDomain period)) (hK : liftMeasure period K < ⊤) :
    Integrable (fun p : Domain 4 × LiftDomain period =>
      φ.normed volume p.1 • U (p.2 - euclideanCover period p.1))
      ((volume : Measure (Domain 4)).prod ((liftMeasure period).restrict K)) := by
  have : Fact (liftMeasure period K < ⊤) := ⟨hK⟩
  have hmap : Measurable (fun p : Domain 4 × LiftDomain period => p.2 - euclideanCover period p.1) :=
    (continuous_snd.sub ((euclideanCover_continuous period).comp continuous_fst)).measurable
  have hsm : StronglyMeasurable (fun p : Domain 4 × LiftDomain period =>
      φ.normed volume p.1 • U (p.2 - euclideanCover period p.1)) :=
    ((φ.contDiff_normed (n := (⊤ : ℕ∞))).continuous.comp continuous_fst).stronglyMeasurable.smul
      ((Lp.stronglyMeasurable U).comp_measurable hmap)
  have hshift (y : Domain 4) : MemLp (fun x => U (x - euclideanCover period y)) 2 (liftMeasure period) := by
    convert! (Lp.memLp U).comp_measurePreserving
      (measurePreserving_translation period (-euclideanCover period y)) using 1
  apply (integrable_prod_iff hsm.aestronglyMeasurable).2
  constructor
  · filter_upwards [] with y
    have hint : Integrable (fun x => U (x-euclideanCover period y)) ((liftMeasure period).restrict K) :=
      ((hshift y).restrict K).integrable (by norm_num)
    exact hint.smul (φ.normed volume y)
  · have hbound (y : Domain 4) : (∫ x in K, ‖φ.normed volume y • U (x - euclideanCover period y)‖ ∂liftMeasure period) ≤
        ‖φ.normed volume y‖ * (‖U‖ * (liftMeasure period K).toReal ^ (1/2 : ℝ)) := by
      simp only [norm_smul, integral_const_mul]
      have he : eLpNorm (fun x => U (x - euclideanCover period y)) 2 (liftMeasure period) =
          eLpNorm U 2 (liftMeasure period) := by
        simpa only [Function.comp_def, sub_eq_add_neg] using
          eLpNorm_comp_measurePreserving (p := (2 : ℝ≥0∞)) (Lp.aestronglyMeasurable U)
            (measurePreserving_translation period (-euclideanCover period y))
      have h := finite_set_integral_norm_le period _ (hshift y) K hK
      rw [he, ← Lp.norm_def] at h
      exact mul_le_mul_of_nonneg_left h (norm_nonneg _)
    exact (φ.integrable_normed.norm.mul_const (‖U‖ * (liftMeasure period K).toReal ^ (1/2 : ℝ))).mono'
      hsm.norm.integral_prod_right'.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun y => by
        rw [Real.norm_of_nonneg (integral_nonneg (fun _ => norm_nonneg _))]
        exact hbound y))

/-- The classical cylinder convolution is integrable on each finite-measure set. -/
theorem cylinderConvolution_integrableOn (φ : ContDiffBump (0 : Domain 4)) (U : LiftL2 period)
    (K : Set (LiftDomain period)) (hK : liftMeasure period K < ⊤) :
    IntegrableOn (cylinderConvolution period φ U) K (liftMeasure period) := by
  exact (kernel_integrable_prod period φ U K hK).integral_prod_right

/-- Exact Fubini identity for every finite cylinder set. -/
theorem setIntegral_cylinderConvolution (φ : ContDiffBump (0 : Domain 4)) (U : LiftL2 period)
    (K : Set (LiftDomain period)) (hK : liftMeasure period K < ⊤) :
    (∫ x in K, cylinderConvolution period φ U x ∂liftMeasure period) =
      ∫ y : Domain 4, φ.normed volume y • (∫ x in K, U (x-euclideanCover period y) ∂liftMeasure period) := by
  have h := integral_integral_swap (f := fun (y : Domain 4) (x : LiftDomain period) =>
      φ.normed volume y • U (x-euclideanCover period y))
    (μ := (volume : Measure (Domain 4))) (ν := (liftMeasure period).restrict K)
    (kernel_integrable_prod period φ U K hK)
  change (∫ x in K, ∫ y : Domain 4, φ.normed volume y • U (x-euclideanCover period y) ∂volume ∂liftMeasure period) = _
  rw [← h]
  simp only [integral_smul]

/-- Equality of finite-set integrals identifies a Bochner L² mollifier with the classical smooth field. -/
theorem ae_eq_cylinderConvolution_of_setIntegrals (φ : ContDiffBump (0 : Domain 4)) (U V : LiftL2 period)
    (hV : ∀ K : Set (LiftDomain period), MeasurableSet K → liftMeasure period K < ⊤ →
      (∫ x in K, V x ∂liftMeasure period) =
        ∫ y : Domain 4, φ.normed volume y • (∫ x in K, U (x-euclideanCover period y) ∂liftMeasure period)) :
    (V : LiftDomain period → Vector3) =ᵐ[liftMeasure period] cylinderConvolution period φ U := by
  apply ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
  · intro K _ hK
    have : Fact (liftMeasure period K < ⊤) := ⟨hK⟩
    exact ((Lp.memLp V).restrict K).integrable (by norm_num)
  · intro K _ hK
    exact cylinderConvolution_integrableOn period φ U K hK
  · intro K hK hfin
    exact (hV K hK hfin).trans (setIntegral_cylinderConvolution period φ U K hfin).symm

end EulerCoverMollificationFubini

end

section

/-! Actual classical smooth representatives of the strong L² cylinder mollifiers. -/

namespace EulerMollifierRepresentative

open MeasureTheory EulerSobolev EulerCylinderCoordinates EulerCylinderSobolev
open EulerLiftedGradientSpace EulerMetricTransport EulerCoverMollification
open EulerCoverMollificationFubini EulerCylinderMollifier EulerSpatialSobolevInverse EulerStrongSmoothJet
open scoped ContDiff ENNReal

variable (period : ℝ) [Fact (0 < period)]

/-- The concrete classical convolution representing the Bochner L² mollifier. -/
noncomputable def smoothMollifier (n : ℕ) (U : LiftL2 period) : LiftDomain period → Vector3 :=
  cylinderConvolution period (mollifierBump n) U

/-- The smooth convolution and the Bochner convolution are the same almost everywhere. -/
theorem mollify_ae_smoothMollifier (n : ℕ) (U : LiftL2 period) :
    (mollify period n U : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      smoothMollifier period n U := by
  apply ae_eq_cylinderConvolution_of_setIntegrals period (mollifierBump n) U (mollify period n U)
  intro K hK hfin
  simpa only [mollifierKernel, integral_smul] using
    EulerSetIntegralL2.mollify_setIntegral period n U K hK hfin.ne

/-- Every strong L² mollifier has an actual C∞ representative on the cylinder. -/
theorem smoothMollifier_smooth (n : ℕ) (U : LiftL2 period) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period (smoothMollifier period n U) x) :=
  cylinderConvolution_smooth period (mollifierBump n) U (Lp.memLp U)

/-- Strong mollified jets are precisely the classical derivatives of the smooth convolution. -/
theorem smoothMollifier_word_ae {s k : ℕ} (hk : k ≤ s) (U : LiftL2 period)
    (J : SpatialJet period standardDirection s U) (n : ℕ) (w : Fin k → Fin 4) :
    (mollify period n (J.word w) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      iteratedFieldDerivative period w (smoothMollifier period n U) := by
  rw [← mollifyJet_word period J n w]
  exact jet_word_ae period hk _ (mollifyJet period J n) w _
    (mollify_ae_smoothMollifier period n U) (smoothMollifier_smooth period n U)

/-- All available classical derivatives of the smooth mollifier are genuinely in L². -/
theorem smoothMollifier_word_memLp {s k : ℕ} (hk : k ≤ s) (U : LiftL2 period)
    (J : SpatialJet period standardDirection s U) (n : ℕ) (w : Fin k → Fin 4) :
    MemLp (iteratedFieldDerivative period w (smoothMollifier period n U)) 2 (liftMeasure period) :=
  (Lp.memLp _).ae_eq (smoothMollifier_word_ae period hk U J n w)

/-- The strong and classical Sobolev norms of each mollifier agree exactly. -/
theorem smoothMollifier_sobolevNorm {s : ℕ} (U : LiftL2 period)
    (J : SpatialJet period standardDirection s U) (n : ℕ) :
    (mollifyJet period J n).sobolevNorm = liftSobolevNorm period s (smoothMollifier period n U) :=
  jet_sobolevNorm_eq period _ (mollifyJet period J n) _
    (mollify_ae_smoothMollifier period n U) (smoothMollifier_smooth period n U)

end EulerMollifierRepresentative

end

section

/-! Uniform control of every classical derivative word by actual strong Sobolev jets. -/


namespace EulerMollifierUniform

open MeasureTheory EulerSobolev EulerCylinderSobolev EulerCylinderCoordinates EulerVectorCylinder
  EulerLiftedGradientSpace EulerMetricTransport EulerTransportDerivatives EulerSpatialSobolevInverse
  EulerStrongSmoothJet EulerCylinderMollifier EulerMollifierRepresentative
open scoped ContDiff ENNReal Topology

variable (period : ℝ) [Fact (0 < period)]

/-- An arbitrary derivative word has H³ norm controlled by the full norm three orders higher. -/
theorem word_H3_le_higher {m : ℕ} (w : Fin m → Fin 4) (f : LiftDomain period → Vector3) :
    liftSobolevNorm period 3 (iteratedFieldDerivative period w f) ≤
      85 * liftSobolevNorm period (m + 3) f := by
  have hA : (∑ n ∈ Finset.range (3+1), ∑ v : Fin n → Fin 4,
      (eLpNorm (iteratedFieldDerivative period v (iteratedFieldDerivative period w f)) 2
        (liftMeasure period)).toReal) ≤
      ∑ n ∈ Finset.range (3+1), ∑ _v : Fin n → Fin 4, liftSobolevNorm period (m + 3) f := by
    apply Finset.sum_le_sum
    intro n hn
    apply Finset.sum_le_sum
    intro v _
    obtain ⟨u, hu⟩ := iteratedFieldDerivative_comp_exists period v w f
    rw [hu]
    exact word_L2_le_liftSobolevNorm period (by have := Finset.mem_range.1 hn; omega) u f
  apply hA.trans_eq
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  norm_num [Finset.sum_range_succ]
  ring

/-- Every actual smooth derivative word is uniformly controlled by its genuine strong jet. -/
theorem jet_word_pointwise_bound {m : ℕ} (U : LiftL2 period)
    (J : SpatialJet period standardDirection (m + 3) U) (w : Fin m → Fin 4)
    (f : LiftDomain period → Vector3)
    (hrep : (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x)) (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w f x‖ ≤
      (3 * cylinderEmbeddingConstant period) * (85 * J.sobolevNorm) := by
  have hLp : ∀ j ≤ m + 3, ∀ u : Fin j → Fin 4,
      MemLp (iteratedFieldDerivative period u f) 2 (liftMeasure period) :=
    fun j hj u => jet_classical_memLp period hj U J u f hrep hf
  have hA := vector_cylinder_pointwise_le_H3 period 3 (iteratedFieldDerivative period w f)
    (iteratedFieldDerivative_smooth period w f hf)
    (fun j hj v => word_memLp period (by omega : m+j ≤ m+3) v w f hLp) x
  have hB := word_H3_le_higher period w f
  rw [← jet_sobolevNorm_eq period U J f hrep hf] at hB
  exact hA.trans (mul_le_mul_of_nonneg_left hB
    (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period)))

omit [Fact (0 < period)] in
theorem fieldDerivative_sub (a : LiftTangent) (f g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) (x : LiftDomain period) :
    fieldDerivative period a (fun y => f y - g y) x =
      fieldDerivative period a f x - fieldDerivative period a g x := by
  have h := ((((hf x).differentiable (by simp)).differentiableAt.hasFDerivAt (x := 0)).sub
    (((hg x).differentiable (by simp)).differentiableAt.hasFDerivAt (x := 0))).fderiv
  have h' := congrArg (fun L : LiftTangent →L[ℝ] Vector3 => L a) h
  simpa +unfoldPartialApp [fieldDerivative, localFieldLift, Pi.sub_def] using h'

omit [Fact (0 < period)] in
theorem word_sub {m : ℕ} (w : Fin m → Fin 4) (f g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) :
    iteratedFieldDerivative period w (fun y => f y - g y) =
      fun x => iteratedFieldDerivative period w f x - iteratedFieldDerivative period w g x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedFieldDerivative_succ, ih (Fin.tail w)]
    funext x
    exact fieldDerivative_sub period (standardDirection (w 0)) _ _
      (iteratedFieldDerivative_smooth period (Fin.tail w) f hf)
      (iteratedFieldDerivative_smooth period (Fin.tail w) g hg) x

/-- Uniform derivative differences are controlled by the actual L² Sobolev difference jet. -/
theorem jet_word_difference_bound {m : ℕ} (U V : LiftL2 period)
    (J : SpatialJet period standardDirection (m + 3) U)
    (K : SpatialJet period standardDirection (m + 3) V) (w : Fin m → Fin 4)
    (f g : LiftDomain period → Vector3)
    (hrep : (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] f)
    (hrepG : (V : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) (x : LiftDomain period) :
    ‖iteratedFieldDerivative period w f x - iteratedFieldDerivative period w g x‖ ≤
      (3 * cylinderEmbeddingConstant period) * (85 * (J.sub K).sobolevNorm) := by
  have hrepD : ((U - V : LiftL2 period) : LiftDomain period → Vector3) =ᵐ[liftMeasure period]
      fun x => f x - g x := by
    filter_upwards [Lp.coeFn_sub U V, hrep, hrepG] with y hy hfy hgy
    simpa [hfy, hgy] using hy
  have h := jet_word_pointwise_bound period (U - V) (J.sub K) w (fun x => f x - g x)
    hrepD (fun x => (hf x).sub (hg x)) x
  simpa only [word_sub period w f g hf hg] using h

/-- A genuine Sobolev difference is bounded through any third jet at the same order. -/
theorem jet_sub_triangle {s : ℕ} {U V W : LiftL2 period}
    (J : SpatialJet period standardDirection s U) (K : SpatialJet period standardDirection s V)
    (L : SpatialJet period standardDirection s W) :
    (J.sub K).sobolevNorm ≤ (J.sub L).sobolevNorm + (K.sub L).sobolevNorm := by
  simp only [SpatialJet.sobolevNorm_eq_sum_words, sub_word]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro k _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro w _
  calc
    ‖J.word w - K.word w‖ = ‖(J.word w - L.word w) + (L.word w - K.word w)‖ := by congr 1; abel
    _ ≤ ‖J.word w - L.word w‖ + ‖L.word w - K.word w‖ := norm_add_le _ _
    _ = _ := by rw [norm_sub_rev (L.word w) (K.word w)]

/-- Every actual classical derivative word of the mollifiers is uniformly Cauchy. -/
theorem smoothMollifier_word_uniformCauchy {m : ℕ} (U : LiftL2 period)
    (J : SpatialJet period standardDirection (m + 3) U) (w : Fin m → Fin 4) :
    UniformCauchySeqOn (fun n x => iteratedFieldDerivative period w (smoothMollifier period n U) x)
      Filter.atTop Set.univ := by
  let C : ℝ := (3 * cylinderEmbeddingConstant period) * 85
  have hC : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg (mul_nonneg (by norm_num) (cylinderEmbeddingConstant_nonneg period)) (by norm_num)
  have hlim : Filter.Tendsto (fun n => C * ((mollifyJet period J n).sub J).sobolevNorm)
      Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa only [mul_zero] using (mollifyJet_sobolevNorm_tendsto period J).const_mul C
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hsmall := hlim.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 2))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hsmall
  refine ⟨N, fun a ha b hb x _ => ?_⟩
  have hab := jet_word_difference_bound period (mollify period a U) (mollify period b U)
    (mollifyJet period J a) (mollifyJet period J b) w
    (smoothMollifier period a U) (smoothMollifier period b U)
    (mollify_ae_smoothMollifier period a U) (mollify_ae_smoothMollifier period b U)
    (smoothMollifier_smooth period a U) (smoothMollifier_smooth period b U) x
  have htri := jet_sub_triangle period (mollifyJet period J a) (mollifyJet period J b) J
  have hna := hN a ha
  have hnb := hN b hb
  calc
    _ = ‖iteratedFieldDerivative period w (smoothMollifier period a U) x -
        iteratedFieldDerivative period w (smoothMollifier period b U) x‖ := dist_eq_norm _ _
    _ ≤ (3 * cylinderEmbeddingConstant period) *
        (85 * ((mollifyJet period J a).sub (mollifyJet period J b)).sobolevNorm) := hab
    _ = C * ((mollifyJet period J a).sub (mollifyJet period J b)).sobolevNorm := by dsimp [C]; ring
    _ ≤ C * (((mollifyJet period J a).sub J).sobolevNorm +
        ((mollifyJet period J b).sub J).sobolevNorm) := mul_le_mul_of_nonneg_left htri hC
    _ < ε := by linarith

/-- Completeness produces a uniform limit for every actual derivative word. -/
theorem exists_smoothMollifier_word_uniform_limit {m : ℕ} (U : LiftL2 period)
    (J : SpatialJet period standardDirection (m + 3) U) (w : Fin m → Fin 4) :
    ∃ g : LiftDomain period → Vector3,
      TendstoUniformly (fun n => iteratedFieldDerivative period w (smoothMollifier period n U))
        g Filter.atTop := by
  have hC := smoothMollifier_word_uniformCauchy period U J w
  have hex : ∀ x : LiftDomain period, ∃ v : Vector3,
      Filter.Tendsto (fun n => iteratedFieldDerivative period w (smoothMollifier period n U) x)
        Filter.atTop (𝓝 v) := fun x => cauchySeq_tendsto_of_complete (hC.cauchySeq (Set.mem_univ x))
  choose g hg using hex
  exact ⟨g, tendstoUniformlyOn_univ.mp (hC.tendstoUniformlyOn_of_tendsto (fun x _ => hg x))⟩

/-- The uniform classical word limit represents the actual strong L² derivative word. -/
theorem smoothMollifier_word_limit_ae {m : ℕ} (U : LiftL2 period)
    (J : SpatialJet period standardDirection (m + 3) U) (w : Fin m → Fin 4)
    (g : LiftDomain period → Vector3)
    (hlim : TendstoUniformly (fun n => iteratedFieldDerivative period w (smoothMollifier period n U))
      g Filter.atTop) : (J.word w : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g := by
  obtain ⟨index, hindex, hsub⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (mollify_tendsto period (J.word w))).exists_seq_tendsto_ae'
  have hrep : ∀ᵐ x ∂liftMeasure period, ∀ n : ℕ,
      mollify period (index n) (J.word w) x =
        iteratedFieldDerivative period w (smoothMollifier period (index n) U) x :=
    ae_all_iff.mpr (fun n => smoothMollifier_word_ae period (by omega) U J (index n) w)
  filter_upwards [hsub, hrep] with x hx hxr
  have heq : (fun n => mollify period (index n) (J.word w) x) =
      fun n => iteratedFieldDerivative period w (smoothMollifier period (index n) U) x := funext hxr
  rw [heq] at hx
  exact tendsto_nhds_unique hx ((hlim.tendsto_at x).comp hindex)

/-- Strong H³ cylinder jets have genuine continuous representatives. -/
theorem exists_continuous_representative (U : LiftL2 period)
    (J : SpatialJet period standardDirection 3 U) :
    ∃ g : LiftDomain period → Vector3, Continuous g ∧
      (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g := by
  let w : Fin 0 → Fin 4 := Fin.elim0
  obtain ⟨g, hg⟩ := exists_smoothMollifier_word_uniform_limit period U J w
  refine ⟨g, ?_, ?_⟩
  · apply hg.continuous
    apply Filter.Eventually.frequently
    exact Filter.Eventually.of_forall fun n =>
      smoothField_continuous period _ (smoothMollifier_smooth period n U)
  · simpa only [SpatialJet.word_zero] using smoothMollifier_word_limit_ae period U J w g hg

end EulerMollifierUniform

end

section

/-! Full Fréchet tensor convergence from the genuine cylinder derivative words. -/

namespace EulerMollifierTensors

open MeasureTheory Filter EulerSobolev EulerCylinderSobolev EulerCylinderCoordinates
open EulerLiftedGradientSpace EulerMetricTransport EulerSobolevDerivativeNorm
open scoped ContDiff Topology

variable (period : ℝ)

/-- The operator norm of a difference of derivative tensors is controlled by the finite coordinate sum. -/
theorem tensor_difference_le_word_sum (m : ℕ) (f g : LiftDomain period → Vector3)
    (hf : ∀ x, ContDiff ℝ ∞ (localFieldLift period f x))
    (hg : ∀ x, ContDiff ℝ ∞ (localFieldLift period g x))
    (x : LiftDomain period) (z : Domain 4) :
    ‖iteratedFDeriv ℝ m (euclideanLift period f x) z -
      iteratedFDeriv ℝ m (euclideanLift period g x) z‖ ≤
    ∑ w : Fin m → Fin 4,
      ‖iteratedFieldDerivative period w f (euclideanCover period z + x) -
        iteratedFieldDerivative period w g (euclideanCover period z + x)‖ := by
  have h := multilinear_norm_le_coordinate_sum 4 m
    (iteratedFDeriv ℝ m (euclideanLift period f x) z -
      iteratedFDeriv ℝ m (euclideanLift period g x) z)
  simpa only [sub_apply,
    ← euclideanLift_iteratedFieldDerivative period _ f hf,
    ← euclideanLift_iteratedFieldDerivative period _ g hg,
    euclideanLift_eq_translated_cover, translated] using h

/-- Uniform Cauchy convergence of every coordinate word gives uniform Cauchy convergence of the full tensor. -/
theorem tensor_uniformCauchy_of_words (m : ℕ) (f : ℕ → LiftDomain period → Vector3)
    (hf : ∀ k x, ContDiff ℝ ∞ (localFieldLift period (f k) x))
    (hC : ∀ w : Fin m → Fin 4,
      UniformCauchySeqOn (fun k => iteratedFieldDerivative period w (f k)) atTop Set.univ)
    (x : LiftDomain period) :
    UniformCauchySeqOn
      (fun k => iteratedFDeriv ℝ m (euclideanLift period (f k) x)) atTop Set.univ := by
  classical
  rw [Metric.uniformCauchySeqOn_iff]
  intro ε hε
  have hc : 0 < (4 : ℝ)^m := pow_pos (by norm_num) _
  have hsmall := fun w : Fin m → Fin 4 =>
    Metric.uniformCauchySeqOn_iff.mp (hC w) (ε / (4 : ℝ)^m) (div_pos hε hc)
  choose N hN using hsmall
  refine ⟨Finset.univ.sup N, ?_⟩
  intro k hk l hl z _
  have hword (w : Fin m → Fin 4) :
      ‖iteratedFieldDerivative period w (f k) (euclideanCover period z + x) -
        iteratedFieldDerivative period w (f l) (euclideanCover period z + x)‖ < ε / (4 : ℝ)^m := by
    simpa only [dist_eq_norm] using hN w k
      ((Finset.le_sup (f := N) (Finset.mem_univ w)).trans hk) l
      ((Finset.le_sup (f := N) (Finset.mem_univ w)).trans hl)
      (euclideanCover period z + x) (Set.mem_univ _)
  rw [dist_eq_norm]
  apply (tensor_difference_le_word_sum period m (f k) (f l) (hf k) (hf l) x z).trans_lt
  calc
    _ < ∑ _w : Fin m → Fin 4, ε / (4 : ℝ)^m := by
      apply Finset.sum_lt_sum (fun w _ => (hword w).le)
      exact ⟨fun _ => 0, Finset.mem_univ _, hword _⟩
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      exact mul_div_cancel₀ ε hc.ne'

end EulerMollifierTensors

end

section

/-! Smoothness of uniform limits of complete Fréchet derivative towers. -/

namespace EulerSmoothTensorLimit

open Filter
open scoped ContDiff Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- A uniformly Cauchy sequence at every actual Fréchet derivative order has a genuine smooth limit. -/
theorem exists_smooth_limit (f : ℕ → E → F) (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hC : ∀ m, UniformCauchySeqOn (fun k => iteratedFDeriv ℝ m (f k)) atTop Set.univ) :
    ∃ g : E → F, TendstoUniformly f g atTop ∧ ContDiff ℝ ∞ g := by
  let L (m : ℕ) : (E [×(m+1)]→L[ℝ] F) →L[ℝ] (E →L[ℝ] (E [×m]→L[ℝ] F)) :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m+1) => E) F).toContinuousLinearEquiv.toContinuousLinearMap
  have hD (m k : ℕ) (x : E) : HasFDerivAt (iteratedFDeriv ℝ m (f k))
      (L m (iteratedFDeriv ℝ (m+1) (f k) x)) x := by
    have hd := (hf k).differentiable_iteratedFDeriv
      (show (m : ℕ∞ω) < (∞ : ℕ∞ω) by exact_mod_cast ENat.natCast_lt_top m) x
    exact hd.hasFDerivAt
  obtain ⟨J, hJ, hJs⟩ := EulerSmoothUniformLimit.exists_smooth_limit_of_uniform_cauchy_tower
    (fun m k => iteratedFDeriv ℝ m (f k)) L hD hC
  let A := (continuousMultilinearCurryFin0 ℝ E F).toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨fun x => A (J 0 x), ?_, A.contDiff.comp (hJs 0)⟩
  have h := A.uniformContinuous.comp_tendstoUniformly (hJ 0)
  simpa only [A, Function.comp_def, ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    continuousMultilinearCurryFin0_apply, iteratedFDeriv_zero_apply] using h

section Cylinder

open EulerSobolev EulerCylinderCoordinates EulerCylinderSobolev EulerLiftedGradientSpace
open EulerMetricTransport EulerMollifierTensors

/-- A pointwise cylinder limit is C∞ when every coordinate derivative word is uniformly Cauchy. -/
theorem cylinder_smooth_of_uniformCauchy_words (period : ℝ)
    (f : ℕ → LiftDomain period → Vector3)
    (hf : ∀ k x, ContDiff ℝ ∞ (localFieldLift period (f k) x))
    (hC : ∀ m (w : Fin m → Fin 4),
      UniformCauchySeqOn (fun k => iteratedFieldDerivative period w (f k)) atTop Set.univ)
    (g : LiftDomain period → Vector3)
    (hpoint : ∀ y, Tendsto (fun k => f k y) atTop (𝓝 (g y))) :
    ∀ x, ContDiff ℝ ∞ (localFieldLift period g x) := by
  intro x
  obtain ⟨G, hG, hGs⟩ := exists_smooth_limit
    (fun k => euclideanLift period (f k) x)
    (fun k => euclideanLift_smooth period (f k) (hf k) x)
    (fun m => tensor_uniformCauchy_of_words period m f hf (hC m) x)
  have he : euclideanLift period g x = G := by
    funext z
    have hp : Tendsto (fun k => euclideanLift period (f k) x z) atTop
        (𝓝 (euclideanLift period g x z)) := by
      simpa only [euclideanLift_eq_translated_cover, translated] using
        hpoint (euclideanCover period z + x)
    exact tendsto_nhds_unique hp (hG.tendsto_at z)
  have hlocal : localFieldLift period g x = G ∘ coordinateEquiv.symm := by
    rw [← he]
    funext v
    simp only [euclideanLift, Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [hlocal]
  exact hGs.comp coordinateEquiv.symm.contDiff

end Cylinder

end EulerSmoothTensorLimit

end

section

/-! Actual C∞ representatives obtained from all-order strong cylinder jets. -/


namespace EulerSmoothPressureRepresentative

open MeasureTheory EulerLiftedGradientSpace EulerMetricTransport EulerCylinderSobolev
  EulerSpatialSobolevInverse EulerMollifierRepresentative EulerMollifierUniform
open scoped ContDiff Topology

variable (period : ℝ) [Fact (0 < period)]

/-- All-order strong cylinder jets produce an actual C∞ representative of the L² field. -/
theorem exists_smooth_representative (U : LiftL2 period)
    (J : ∀ s : ℕ, SpatialJet period standardDirection s U) :
    ∃ g : LiftDomain period → Vector3,
      (∀ x, ContDiff ℝ ∞ (localFieldLift period g x)) ∧
      (U : LiftDomain period → Vector3) =ᵐ[liftMeasure period] g := by
  let w : Fin 0 → Fin 4 := Fin.elim0
  obtain ⟨g, hg⟩ := exists_smoothMollifier_word_uniform_limit period U (J 3) w
  have hpoint : ∀ x, Filter.Tendsto (fun n => smoothMollifier period n U x)
      Filter.atTop (𝓝 (g x)) := fun x => hg.tendsto_at x
  have hC : ∀ m (v : Fin m → Fin 4), UniformCauchySeqOn
      (fun n => iteratedFieldDerivative period v (smoothMollifier period n U)) Filter.atTop Set.univ :=
    fun m v => smoothMollifier_word_uniformCauchy period U (J (m + 3)) v
  refine ⟨g, ?_, ?_⟩
  · exact EulerSmoothTensorLimit.cylinder_smooth_of_uniformCauchy_words period
      (fun n => smoothMollifier period n U) (fun n => smoothMollifier_smooth period n U) hC g hpoint
  · simpa only [SpatialJet.word_zero] using smoothMollifier_word_limit_ae period U (J 3) w g hg

/-- The genuine coercive pressure inverse has a C∞ representative when its actual coefficients
and forcing possess strong derivative jets at every finite order. -/
theorem exists_smooth_pressure (A : SmoothCoefficient period) (f : LiftL2 period)
    (K : ∀ s : ℕ, CoefficientJet period standardDirection s A)
    (J : ∀ s : ℕ, SpatialJet period standardDirection s f)
    (κ : ℝ) (m : Vector3) (c : ℝ) (hc : 0 < c)
    (hpos : ∀ x v, c * ‖v‖ ^ 2 ≤ inner ℝ (A.coefficient x v) v) :
    ∃ p : LiftDomain period → Vector3,
      (∀ x, ContDiff ℝ ∞ (localFieldLift period p x)) ∧
      (A.pressure κ m c hc hpos f : LiftDomain period → Vector3) =ᵐ[liftMeasure period] p :=
  exists_smooth_representative period (A.pressure κ m c hc hpos f)
    (fun s => (J s).solvePressure (K s) κ m c hc hpos)

end EulerSmoothPressureRepresentative

end

section

open Set MeasureTheory

end
end


