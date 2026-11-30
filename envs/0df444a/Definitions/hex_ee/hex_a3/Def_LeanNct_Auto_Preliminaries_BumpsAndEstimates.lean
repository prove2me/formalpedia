-- Prove2me | Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
-- name    : LeanNct_Auto_Preliminaries_BumpsAndEstimates
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T14:21:35.693359+00:00
-- url     : https://prove2.me/theorems/eea3f867-dc89-520a-9a15-65f426088918
-- title:
--   Bumps And Estimates
-- statement:
--   Definitions and structural lemmas for Bumps And Estimates, from Floris van Doorn, Polona Durcik, Joris Roos, Lenka Slavíková, Christoph Thiele (roos-j/lean-nct; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Norm-variation of multiple ergodic averages for commuting transformations development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Preliminaries/BumpsAndEstimates.lean

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
set_option autoImplicit true
@[expose] public section
@[expose] public section
namespace Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
def aux_intervalIndicatorFourier (r x : ℝ) : ℝ :=
  if x = 0 then 2 * r else Real.sin (2 * Real.pi * r * x) / (Real.pi * x)
def standardBumpFinite (l : ℕ) : ℝ → ℝ := fun x =>
  aux_intervalIndicatorFourier (3 / 4) x *
    ∏ i ∈ Finset.range l,
      (2 : ℝ) ^ (i + 2) *
        aux_intervalIndicatorFourier ((2 : ℝ) ^ (-(i : ℤ) - 3)) x
def standardBump : ℝ → ℝ := fun x =>
  Filter.limUnder (Filter.atTop : Filter ℕ) (fun l => standardBumpFinite l x)
def aux_standardBumpRadius (i : ℕ) : ℝ :=
  (1 / 8 : ℝ) * (1 / 2 : ℝ) ^ i
def aux_standardBumpRadiusSum (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, aux_standardBumpRadius i
def aux_standardBumpBaseDensity : ℝ → ℝ :=
  Set.indicator (Set.Icc (-(3 / 4 : ℝ)) (3 / 4)) (fun _ : ℝ => 1)
def aux_standardBumpIntervalDensity (r : ℝ) : ℝ → ℝ := fun t =>
  (2 * r)⁻¹ * Set.indicator (Set.Icc (-r) r) (fun _ : ℝ => 1) t
def aux_standardBumpFiniteDensity : ℕ → ℝ → ℝ
  | 0 => aux_standardBumpBaseDensity
  | n + 1 => aux_standardBumpFiniteDensity n ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
      aux_standardBumpIntervalDensity (aux_standardBumpRadius n)
def aux_standardBumpComplexIntervalIndicator (r : ℝ) : ℝ → ℂ :=
  Set.indicator (Set.Icc (-r) r) (fun _ : ℝ => (1 : ℂ))
def aux_standardBumpComplexFiniteDensity : ℕ → ℝ → ℂ
  | 0 => aux_standardBumpComplexIntervalIndicator (3 / 4)
  | n + 1 => aux_standardBumpComplexFiniteDensity n ⋆[ContinuousLinearMap.mul ℂ ℂ, volume]
    (fun t => (2 * aux_standardBumpRadius n : ℂ)⁻¹ *
      aux_standardBumpComplexIntervalIndicator (aux_standardBumpRadius n) t)
def standardBumpRescale (t : ℝ) : ℝ → ℝ := fun x =>
  t⁻¹ * standardBump (t⁻¹ * x)
def C_standardBumpPropertiesTilde (m N : ℕ) : ℝ :=
  (2 : ℝ) ^ (4 * m + 2 * N ^ 2 + 5 * N)
def C_standardBumpProperties (m N : ℕ) : ℝ :=
  (2 : ℝ) ^ (4 * m + 2 * N ^ 2 + 6 * N + 2)
def C_smoothDecay2 (N : ℕ) : ℝ := (2 : ℝ) ^ N
def C_meanValueBumpEstimate (N : ℕ) : ℝ :=
  (2 : ℝ) ^ N * max 2 ((1 + (2 * Real.pi)⁻¹) ^ N)
noncomputable def aux_maxUpTo (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  ((Finset.range (N + 1)).image f).max' (by
    refine ⟨f 0, Finset.mem_image.mpr ⟨0, ?_, rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.succ_pos _))
def C_gaussianDomination : ℝ := Real.exp Real.pi
def C_twoBumpEstimate (n₀ n₁ : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 + min n₀ n₁) * (1 + (min n₀ n₁ - 1)⁻¹)
def C_orthogonalDecay (α₀ α₁ : EuclideanSpace ℝ (Fin 2)) (n₀ n₁ : ℝ) : ℝ :=
  max
    (Real.rpow
      (2 * |inner ℝ α₀
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|⁻¹) n₀)
    (Real.rpow
      (2 * |inner ℝ α₀
        ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.orientation.rightAngleRotation α₁)|⁻¹) n₁)
def C_bumpTriangleTilde (c₀ c₁ : ℝ) : ℝ :=
  max (max (2 * |c₀|) (2 * |c₀|)⁻¹) (max (2 * |c₁|) (2 * |c₁|)⁻¹)
def C_bumpTriangle (c₀ c₁ n₀ n₁ : ℝ) : ℝ :=
  max (Real.rpow (C_bumpTriangleTilde c₀ c₁) n₀)
    (Real.rpow (C_bumpTriangleTilde c₀ c₁) n₁)
def aux_C_bumpTriangleNat (c₀ c₁ : ℝ) (n₀ n₁ : ℕ) : ℝ :=
  max (C_bumpTriangleTilde c₀ c₁ ^ n₀)
    (C_bumpTriangleTilde c₀ c₁ ^ n₁)
def diagonalSquareRootFrequency (t₀ t₁ ξ : ℝ) : ℝ :=
  Real.sqrt (Auto.gaussian (t₀ * ξ) - Auto.gaussian (t₁ * ξ))
def diagonalSquareRoot (t₀ t₁ : ℝ) : ℝ → ℝ := fun x =>
  (FourierTransformInv.fourierInv
    (fun ξ : ℝ => (diagonalSquareRootFrequency t₀ t₁ ξ : ℂ)) x).re
def aux_diagonalSquareRoot_rhoScale (r : ℝ) : ℝ → ℝ :=
  fun x => r⁻¹ * aux_sqrtGaussianDecayKernel (r⁻¹ * x)
def C_diagonalSquareRoot (N : ℕ) : ℝ :=
  Real.sqrt 2 * max (C_gaussianBumpDecay 0 N)
    (C_gaussianBumpDecay 0 2 * C_squareRootGaussianDecay * C_twoBumpEstimate 2 2)
def C_derivativeDiagonalSquareRoot (N : ℕ) : ℝ :=
  2 * max (C_gaussianBumpDecay 1 N)
    (C_gaussianBumpDecay 0 2 * C_gaussianBumpDecay 1 2 * C_twoBumpEstimate 2 2)
def C_gaussianEstimate (N : ℕ) : ℝ :=
  Real.exp Real.pi *
    ∑ l ∈ Finset.range (N / 2 + 1),
      (N.factorial : ℝ) / ((l.factorial : ℝ) * ((N - 2 * l).factorial : ℝ)) *
        (2 : ℝ) ^ (N - 2 * l) * Real.pi ^ (N - l)
noncomputable def aux_gaussianEstimate_coeff (n l : ℕ) : ℝ :=
  (n.factorial : ℝ) / ((l.factorial : ℝ) * ((n - 2 * l).factorial : ℝ)) *
    (2 : ℝ) ^ (n - 2 * l) * Real.pi ^ (n - l)
noncomputable def aux_gaussianEstimate_polynomial (n : ℕ) : ℝ → ℝ :=
  ∑ l ∈ Finset.range (n / 2 + 1), fun x =>
    aux_gaussianEstimate_coeff n l * x ^ (n - 2 * l)
def C_gaussianBumpEstimate (N : ℕ) : ℝ :=
  Real.rpow (2 * Real.pi) (-(N : ℝ)) *
    ∑ l ∈ Finset.range (N + 1), (Nat.choose N l : ℝ) * C_gaussianEstimate l
def gaussianBumpQuotient (mu : ℝ) (phiHat : ℝ → ℂ) : ℝ → ℂ := fun xi =>
  (((Auto.gaussian (mu * xi))⁻¹ : ℝ) : ℂ) * phiHat xi
def C_derivativeEstimateForG (N : ℕ) : ℝ :=
  (N.factorial : ℝ) *
    Real.rpow (1 - Real.exp (-3 * Real.pi / 16)) (-((N + 1 : ℕ) : ℝ))
noncomputable def C_faaDiBruno (N : ℕ) : ℝ :=
  if N = 0 then
    2 * C_derivativeEstimateForG 0 * C_gaussianBumpDecay 0 2
  else
    (2 : ℝ) ^ (N + 1) *
      ∑ c : OrderedFinpartition N,
        C_derivativeEstimateForG c.length *
          ∏ j, C_gaussianBumpDecay (c.partSize j) (N + 2)
def aux_faaAtomicOneIndex : Fin (OrderedFinpartition.atomic 1).length :=
  ⟨0, by change 0 < 1; norm_num⟩
def aux_faaAtomicOneMiddleIndex :
    Fin ((OrderedFinpartition.atomic 1).extendMiddle aux_faaAtomicOneIndex).length :=
  ⟨0, by
    rw [OrderedFinpartition.extendMiddle_length,
      OrderedFinpartition.atomic_length]
    norm_num⟩
noncomputable def C_secondGaussianEstimate (N : ℕ) : ℝ :=
  8 * ∑ l ∈ Finset.range (N + 1),
    (Nat.choose N l : ℝ) * Real.rpow (2 * Real.pi) ((l : ℝ) - N) *
      C_gaussianBumpEstimate l * C_faaDiBruno (N - l)
def aux_secondGaussianQ (phiHat : ℝ → ℂ) (mu lambda : ℝ) : ℝ → ℂ := fun xi =>
  (((Auto.gaussian (mu * xi))⁻¹ : ℝ) : ℂ) *
    (phiHat (lambda * xi) - phiHat xi)
def aux_secondGaussianS (t nu : ℝ) : ℝ → ℂ := fun xi =>
  (((1 - Auto.gaussian (t * xi)) ^ nu - 1 : ℝ) : ℂ)
def secondGaussianMultiplier (phiHat : ℝ → ℂ) (mu lambda t nu : ℝ) : ℝ → ℂ :=
  aux_secondGaussianQ phiHat mu lambda * aux_secondGaussianS t nu
def fourScaleGaussianRhoFrequency (phiHat : ℝ → ℂ)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ) : ℝ → ℂ := fun xi =>
  (phiHat (lambdaMinus * xi) - phiHat (lambdaPlus * xi)) *
    (Real.rpow (Auto.gaussian (muMinus * xi) - Auto.gaussian (muPlus * xi)) nu : ℂ)
def fourScaleGaussianRho (phiHat : ℝ → ℂ)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ) : ℝ → ℂ :=
  FourierTransformInv.fourierInv
    (fourScaleGaussianRhoFrequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu)
def fourScaleGaussianVarRho0Frequency (phiHat : ℝ → ℂ)
    (muMinus lambdaMinus nu : ℝ) : ℝ → ℂ := fun xi =>
  (Auto.gaussian (muMinus * Real.sqrt |nu| * xi) : ℂ)⁻¹ *
    phiHat (lambdaMinus * xi)
def fourScaleGaussianVarRho1Frequency (phiHat : ℝ → ℂ)
    (muMinus lambdaPlus nu : ℝ) : ℝ → ℂ := fun xi =>
  -((Auto.gaussian (muMinus * Real.sqrt |nu| * xi) : ℂ)⁻¹ *
    phiHat (lambdaPlus * xi))
def fourScaleGaussianVarRho2Frequency (phiHat : ℝ → ℂ)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ) : ℝ → ℂ := fun xi =>
  (Auto.gaussian (muMinus * Real.sqrt |nu| * xi) : ℂ)⁻¹ *
    (phiHat (lambdaMinus * xi) - phiHat (lambdaPlus * xi)) *
      ((Real.rpow
        (1 - Auto.gaussian (Real.sqrt (muPlus ^ 2 - muMinus ^ 2) * xi)) nu - 1 : ℝ) : ℂ)
def fourScaleGaussianVarRho0 (phiHat : ℝ → ℂ)
    (muMinus lambdaMinus nu : ℝ) : ℝ → ℂ :=
  FourierTransformInv.fourierInv
    (fourScaleGaussianVarRho0Frequency phiHat muMinus lambdaMinus nu)
def fourScaleGaussianVarRho1 (phiHat : ℝ → ℂ)
    (muMinus lambdaPlus nu : ℝ) : ℝ → ℂ :=
  FourierTransformInv.fourierInv
    (fourScaleGaussianVarRho1Frequency phiHat muMinus lambdaPlus nu)
def fourScaleGaussianVarRho2 (phiHat : ℝ → ℂ)
    (muMinus muPlus lambdaMinus lambdaPlus nu : ℝ) : ℝ → ℂ :=
  FourierTransformInv.fourierInv
    (fourScaleGaussianVarRho2Frequency phiHat muMinus muPlus lambdaMinus lambdaPlus nu)
noncomputable def C_fourScaleGaussianKernel (N : ℕ) : ℝ :=
  2 * C_smoothDecay2 N * max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate N) +
    (2 : ℝ) ^ N * max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate N)
noncomputable def C_meanFourScaleGaussianKernel (N : ℕ) : ℝ :=
  5 * C_meanValueBumpEstimate N * aux_maxUpTo C_gaussianBumpEstimate N +
    4 * C_meanValueBumpEstimate N *
      aux_maxUpTo (fun l => (2 : ℝ) ^ l * C_secondGaussianEstimate l) N
end
end Auto


