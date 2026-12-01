-- Prove2me | Definitions.hex_e5.hex_10.Def_OAIQ533NLS000
-- name    : OAIQ533NLS000
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-01T04:54:54.11883+00:00
-- url     : https://prove2.me/theorems/e510fd97-fbb0-55cd-9f10-e3c51eacec1f
-- title:
--   Definitions bundle OAIQ533NLS000 of the split of OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.DefocusingNLS.stable_blowup`, carved from OpenAI's openai/math development (OpenAI, *Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus*, OpenAI Math Release, September 24, 2026, result family 371, [github.com/openai/math](https://github.com/openai/math) at commit 3344da5, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 426 declarations of OpenAI's Lean: 168 definitions, 1 inductive type or structure, 4 instances and 253 theorems. The definitions and types are `OAI.DefocusingNLS.BoundaryCertificate.EnclosesState`, `OAI.DefocusingNLS.BoundaryCertificate.EnclosurePolynomial`, `OAI.DefocusingNLS.BoundaryCertificate.PolynomialState`, `OAI.DefocusingNLS.BoundaryCertificate.Row`, `OAI.DefocusingNLS.BoundaryCertificate.State`, `OAI.DefocusingNLS.BoundaryCertificate.boundaryQ`, `OAI.DefocusingNLS.BoundaryCertificate.chartDenominator`, `OAI.DefocusingNLS.BoundaryCertificate.chartNumerator`, `OAI.DefocusingNLS.BoundaryCertificate.coefficient`, `OAI.DefocusingNLS.BoundaryCertificate.coefficientPolynomial`, `OAI.DefocusingNLS.BoundaryCertificate.coefficientPositive`, `OAI.DefocusingNLS.BoundaryCertificate.constant`, `OAI.DefocusingNLS.BoundaryCertificate.determinant`, `OAI.DefocusingNLS.BoundaryCertificate.evenCoefficients`, `OAI.DefocusingNLS.BoundaryCertificate.evenValues`, `OAI.DefocusingNLS.BoundaryCertificate.firstDiagonal`, `OAI.DefocusingNLS.BoundaryCertificate.hermitian`, `OAI.DefocusingNLS.BoundaryCertificate.homogeneousHorner`, `OAI.DefocusingNLS.BoundaryCertificate.inputReal`, `OAI.DefocusingNLS.BoundaryCertificate.inputS`, `OAI.DefocusingNLS.BoundaryCertificate.inputT`, `OAI.DefocusingNLS.BoundaryCertificate.polynomialState`, `OAI.DefocusingNLS.BoundaryCertificate.polynomialStep`, `OAI.DefocusingNLS.BoundaryCertificate.polynomialTransformAux`, `OAI.DefocusingNLS.BoundaryCertificate.positiveFirst16`, `OAI.DefocusingNLS.BoundaryCertificate.rawBoundaryEntry`, `OAI.DefocusingNLS.BoundaryCertificate.rawDeterminant`, `OAI.DefocusingNLS.BoundaryCertificate.rawFirstDiagonal`, `OAI.DefocusingNLS.BoundaryCertificate.scaledConstant`, `OAI.DefocusingNLS.BoundaryCertificate.scaledMass`, `OAI.DefocusingNLS.BoundaryCertificate.scaledShift`, `OAI.DefocusingNLS.BoundaryCertificate.sharp`, `OAI.DefocusingNLS.BoundaryCertificate.sharpAux`, `OAI.DefocusingNLS.BoundaryCertificate.state`, `OAI.DefocusingNLS.BoundaryCertificate.stateMatrix`, `OAI.DefocusingNLS.BoundaryCertificate.step`, `OAI.DefocusingNLS.BoundaryCertificate.symmetrize`, `OAI.DefocusingNLS.BoundaryCertificate.transformAux`, `OAI.DefocusingNLS.BoundaryCertificate.transformed`, `OAI.DefocusingNLS.BoundaryCertificate.variableScale` and 129 more.
--
--   **Sources.** They come from these modules of lean/OAI/MathematicalPhysics, in whole or in part: `DefocusingNLS_Certificates_BoundaryCertificateArithmetic`, `DefocusingNLS_Certificates_BoundaryCertificateSemantics`, `DefocusingNLS_Certificates_BoundaryDiagonalCertificate`, `DefocusingNLS_Certificates_BoundaryEnclosureDeterminant`, `DefocusingNLS_Certificates_BoundaryEnclosureInputs`, `DefocusingNLS_Certificates_BoundaryEnclosureState`, `DefocusingNLS_Certificates_BoundaryEnclosureStateLink`, `DefocusingNLS_Certificates_BoundaryEvenCoefficients`, `DefocusingNLS_Certificates_BoundaryForwardScaling`, `DefocusingNLS_Certificates_BoundaryHermitianPolynomial`, `DefocusingNLS_Certificates_BoundaryHornerEvaluation`, `DefocusingNLS_Certificates_BoundaryHornerTransform`, `DefocusingNLS_Certificates_BoundaryPositiveForm`, `DefocusingNLS_Certificates_MixedFourierLocalization`, `DefocusingNLS_Certificates_PolynomialEnclosure`, `DefocusingNLS_Certificates_ScaledLatticeKernel`, `DefocusingNLS_Linear_ExpandingBielecki`, `DefocusingNLS_Linear_ExpandingConvolution`, `DefocusingNLS_Linear_ExpandingDerivativeBounds`, `DefocusingNLS_Linear_ExpandingDuhamel`, `DefocusingNLS_Linear_ExpandingDuhamelContinuity`, `DefocusingNLS_Linear_ExpandingDuhamelFamily`, `DefocusingNLS_Linear_ExpandingDuhamelLinear`, `DefocusingNLS_Linear_ExpandingEnergyComponents`, `DefocusingNLS_Linear_ExpandingFiniteSlab`, `DefocusingNLS_Linear_ExpandingFourier`, `DefocusingNLS_Linear_ExpandingFourierTest`, `DefocusingNLS_Linear_ExpandingFreeContinuity`, `DefocusingNLS_Linear_ExpandingFreeInverse`, `DefocusingNLS_Linear_ExpandingFreeStep`, `DefocusingNLS_Linear_ExpandingFrequencyCutoff`, `DefocusingNLS_Linear_ExpandingInversePath`, `DefocusingNLS_Linear_ExpandingMildContraction`, `DefocusingNLS_Linear_ExpandingModeDuhamel`, `DefocusingNLS_Linear_ExpandingMultiplication`, `DefocusingNLS_Linear_ExpandingNonlinearity`, `DefocusingNLS_Linear_ExpandingNonlinearityTransport`, `DefocusingNLS_Linear_ExpandingOneDimensional`, `DefocusingNLS_Linear_ExpandingOrderedEnergy`, `DefocusingNLS_Linear_ExpandingPhysicalFourier`, `DefocusingNLS_Linear_ExpandingPhysicalLocalization`, `DefocusingNLS_Linear_ExpandingPhysicalPath`, `DefocusingNLS_Linear_ExpandingPolynomial`, `DefocusingNLS_Linear_ExpandingPotentialContinuity`, `DefocusingNLS_Linear_ExpandingProfilePropagator`, `DefocusingNLS_Linear_ExpandingResidualStability`, `DefocusingNLS_Linear_ExpandingScaleTransfer`, `DefocusingNLS_Linear_ExpandingSobolevWeights`, `DefocusingNLS_Linear_ExpandingTaylorRemainder`, `DefocusingNLS_Linear_ExpandingTorus`, `DefocusingNLS_Linear_ExpandingTransferContinuity`, `DefocusingNLS_Linear_ExpandingWeightAddition`, `DefocusingNLS_Linear_ExpandingWeightContinuity`, `DefocusingNLS_Linear_ExpandingWeightIdentification`, `DefocusingNLS_Linear_ExpandingWeightProduct`, `DefocusingNLS_Linear_ExpandingWeightedDuhamel`, `DefocusingNLS_Linear_FourierAbsolute`, `DefocusingNLS_Linear_FourierBoundedMultiplier`, `DefocusingNLS_Linear_FourierConvolution`, `DefocusingNLS_Linear_HomogeneousCommutatorSymbol`, `DefocusingNLS_Linear_HomogeneousDyadicPartition`, `DefocusingNLS_Linear_HomogeneousFourierMeasure`, `DefocusingNLS_Linear_HomogeneousYSpace`, `DefocusingNLS_Linear_LocalizationFourierEnergy`, `DefocusingNLS_Linear_SchrodingerFlow`, `DefocusingNLS_Linear_SchrodingerGenerator`, `DefocusingNLS_Linear_SchrodingerTorus`, `DefocusingNLS_Linear_SchwartzDyadicCutoff`, `DefocusingNLS_Linear_SchwartzLatticeSampling`, `DefocusingNLS_Linear_SchwartzLocalizationKernel`, `DefocusingNLS_Linear_SchwartzPeriodization`, `DefocusingNLS_Linear_SchwartzPeriodizationFunction`, `DefocusingNLS_Linear_SchwartzSamplingSum`, `DefocusingNLS_Linear_SchwartzSobolevLocalization`, `DefocusingNLS_Linear_SchwartzTorusSampling`, `DefocusingNLS_Linear_SobolevConjugation`, `DefocusingNLS_Linear_SobolevConvolution`, `DefocusingNLS_Linear_SobolevEmbedding`, `DefocusingNLS_Linear_SobolevMultiplication`, `DefocusingNLS_Linear_SobolevNonlinearity`, `DefocusingNLS_Linear_SobolevProductWeights`, `DefocusingNLS_Linear_SobolevTorus`, `DefocusingNLS_Linear_SobolevTranslation`, `DefocusingNLS_Linear_SobolevWeights`, `DefocusingNLS_Linear_TorusDerivatives`, `DefocusingNLS_Linear_TorusFourierIsometry`, `DefocusingNLS_Nonlinear_GaussianEnclosure`, `DefocusingNLS_Nonlinear_GaussianRealization`, `DefocusingNLS_Profile_RadianFourierLocalization`, `DefocusingNLS_Profile_RadianFourierSeries`, `DefocusingNLS_Spectrum_SpectralCircularTail`.
--
--   **Imports.** It imports the published bundle `Def_DefocusingNLSTorus`.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ533NLS005`, `OAIQ533NLS006` and `OAIQ533NLS007`; the statements `OAI.DefocusingNLS.BoundaryCertificate.certificate_first` and `OAI.DefocusingNLS.BoundaryCertificate.evaluated_boundary_cones_pos`; the proof of `OAI.DefocusingNLS.BoundaryCertificate.certificate_first`.
-- source:
--   OpenAI, Stable self-similar blowup for a supercritical defocusing Schrödinger equation on the torus, OpenAI Math Release, September 24, 2026, https://github.com/openai/math (result family 371; paper: https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Stable-Self-Similar-Blowup-for-a-Supercritical-Defocusing-Schrodinger-Equation-on-the-Torus-September-24-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/MathematicalPhysics at commit 3344da5

import Mathlib
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.Asymptotics
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Fourier.AddCircleMulti
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Extend
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Star
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Order.ProjIcc
import Definitions.hex_92.hex_98.Def_DefocusingNLSTorus

section
-- module Solutions.OAIQ533NLS.Compat
namespace OAI

/-! Compatibility with the newer Lean core OpenAI's code was written against: lemmas it uses by
names this environment (Lean 4.33.1, Mathlib 0df444a) does not have yet. Each is the
corresponding `if_pos` / `if_neg` / `dif_pos` / `dif_neg`. The `dite` forms are stated as
`dite p a b`, not with the `if hp : p then …` notation: its eta-expanded lambdas form is a higher-order pattern
that `rw` cannot find (DepthThree, PeriodicTiling 2026-10-25). -/
section OAICompat434
theorem dite_eq_left {α : Sort _} {c : Prop} {_ : Decidable c} {a : c → α} {b : ¬c → α} (h : c) :
    dite c a b = a h := dif_pos h
/-- Mathlib d13f23b's `MeasurableSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean): the product structure
(InvariantIsing, q251). Explicitly named: the platform's `Def_InvariantIsing` declares an anonymous copy of the same
instance. -/
instance _root_.Matrix.compatMeasurableSpace {m n α : Type*} [MeasurableSpace α] :
    MeasurableSpace (Matrix m n α) :=
  inferInstanceAs <| MeasurableSpace (m → n → α)
/-- Mathlib d13f23b's `BorelSpace (Matrix m n α)` (Mathlib/Analysis/Matrix/MeasurableSpace.lean; InvariantIsing, q258). -/
instance _root_.Matrix.compatBorelSpace {m n α : Type*} [Countable m] [Countable n] [MeasurableSpace α]
    [TopologicalSpace α] [SecondCountableTopology α] [BorelSpace α] : BorelSpace (Matrix m n α) :=
  inferInstanceAs <| BorelSpace (m → n → α)
end OAICompat434

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianEnclosure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sound Gaussian-integer error balls

The center is a Gaussian integer and the radius is an integer. The product
radius bounds the error arising from both factors.
-/

namespace DefocusingNLS

structure GaussianEnclosure where
  center : GaussianInt
  error : ℤ
  deriving DecidableEq

namespace GaussianEnclosure

def magnitude (z : GaussianInt) : ℤ := |z.re| + |z.im|

noncomputable def Encloses (a : GaussianEnclosure) (z : ℂ) : Prop :=
  ‖z - (a.center : ℂ)‖ ≤ (a.error : ℝ)

def add (a b : GaussianEnclosure) : GaussianEnclosure :=
  ⟨a.center + b.center, a.error + b.error⟩

def neg (a : GaussianEnclosure) : GaussianEnclosure := ⟨-a.center, a.error⟩

def mul (a b : GaussianEnclosure) : GaussianEnclosure :=
  ⟨a.center * b.center, a.error * (magnitude b.center + b.error) + magnitude a.center * b.error⟩

def conj (a : GaussianEnclosure) : GaussianEnclosure := ⟨star a.center, a.error⟩

end GaussianEnclosure

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_PolynomialEnclosure
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial semantics for integer coefficient enclosures

Lists are in ascending coefficient order. The recursive semantics keeps all
roundoff radii, including those of coefficients whose centers cancel.
-/

open Polynomial

namespace DefocusingNLS
namespace GaussianEnclosure

def zero : GaussianEnclosure := ⟨0, 0⟩

/-- An enclosure for every coefficient, with exact zero beyond the list. -/
def EnclosesPolynomial : List GaussianEnclosure → Polynomial ℂ → Prop
  | [], p => p = 0
  | a :: as, p => ∃ z q, a.Encloses z ∧ EnclosesPolynomial as q ∧ p = C z + X * q

def addPolynomial : List GaussianEnclosure → List GaussianEnclosure → List GaussianEnclosure
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => add a b :: addPolynomial as bs

def scalePolynomial (a : GaussianEnclosure) (bs : List GaussianEnclosure) : List GaussianEnclosure :=
  bs.map (mul a)

def mulPolynomial : List GaussianEnclosure → List GaussianEnclosure → List GaussianEnclosure
  | [], _ => []
  | a :: as, bs => addPolynomial (scalePolynomial a bs) (zero :: mulPolynomial as bs)

def negPolynomial (as : List GaussianEnclosure) : List GaussianEnclosure := as.map neg

def subPolynomial (as bs : List GaussianEnclosure) : List GaussianEnclosure :=
  addPolynomial as (negPolynomial bs)

def conjPolynomial (as : List GaussianEnclosure) : List GaussianEnclosure := as.map conj

end GaussianEnclosure
end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryCertificateArithmetic
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The integer boundary certificate recipe

The depth-eight forward recurrence gives coefficient enclosures for the
boundary determinant and its homogeneous chart transforms.
-/

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

abbrev EnclosurePolynomial := List GaussianEnclosure

def coefficient (r i e : ℤ) : GaussianEnclosure := ⟨⟨r, i⟩, e⟩
def constant (r : ℤ) : EnclosurePolynomial := [coefficient r 0 0]

def sharpAux : Bool → EnclosurePolynomial → EnclosurePolynomial
  | _, [] => []
  | false, a :: as => conj a :: sharpAux true as
  | true, a :: as => neg (conj a) :: sharpAux false as

def sharp (as : EnclosurePolynomial) : EnclosurePolynomial := sharpAux false as

abbrev Row := EnclosurePolynomial × EnclosurePolynomial
abbrev State := Row × Row

def step (ell n : ℕ) (xy : State) : State :=
  let M := constant (100000000 * (ell + 5))
  let s := [coefficient 0 270506819 2]
  let t := [coefficient ((50000000 : ℤ) * ((ell : ℤ) + 2 * (n : ℤ)) - 3125000) (-33477607) 2,
    coefficient 0 100000000 0]
  let d := subPolynomial t M
  let x₀ := addPolynomial (mulPolynomial t xy.1.1) (mulPolynomial s xy.2.1)
  let x₁ := addPolynomial (mulPolynomial t xy.1.2) (mulPolynomial s xy.2.2)
  ((x₀, x₁), (subPolynomial (mulPolynomial d xy.2.1) x₀,
    subPolynomial (mulPolynomial d xy.2.2) x₁))

def state (ell : ℕ) : ℕ → State
  | 0 => ((constant 1, constant 0), (constant 0, constant 1))
  | n + 1 => step ell n (state ell n)

def hermitian (ell : ℕ) (x y z w : EnclosurePolynomial) : EnclosurePolynomial :=
  addPolynomial
    (mulPolynomial (mulPolynomial (constant (100000000 * (ell + 5))) (conjPolynomial x)) z)
    (mulPolynomial [coefficient 0 270506819 2]
      (subPolynomial (mulPolynomial (conjPolynomial x) w) (mulPolynomial (conjPolynomial y) z)))

def symmetrize (p : EnclosurePolynomial) : EnclosurePolynomial := addPolynomial p (sharp p)

def determinant (ell : ℕ) : EnclosurePolynomial :=
  let xy := state ell 8
  let A := symmetrize (hermitian ell xy.1.1 xy.2.1 xy.1.1 xy.2.1)
  let D := symmetrize (hermitian ell xy.1.2 xy.2.2 xy.1.2 xy.2.2)
  let C := symmetrize (hermitian ell xy.1.1 xy.2.1 xy.1.2 xy.2.2)
  subPolynomial (mulPolynomial A D) (mulPolynomial C (conjPolynomial C))

/-- The degree-30 real-even truncation. Its use requires the structural proof. -/
def evenCoefficients (ell : ℕ) : List GaussianEnclosure :=
  (List.range 16).map fun j =>
    let a := (determinant ell)[2 * j]?.getD zero
    coefficient a.center.re 0 a.error

def transformAux (U V J : ℤ) : List GaussianEnclosure →
    EnclosurePolynomial × EnclosurePolynomial → EnclosurePolynomial × EnclosurePolynomial
  | [], qm => qm
  | a :: as, qm =>
    let q := addPolynomial (mulPolynomial qm.1 [coefficient U 0 0, coefficient V 0 0])
      (mulPolynomial qm.2 [a])
    let m := mulPolynomial qm.2 [coefficient 1 0 0, coefficient J 0 0]
    transformAux U V J as (q, m)

def transformed (ell : ℕ) (U V J : ℤ) : EnclosurePolynomial :=
  (transformAux U V J (evenCoefficients ell).reverse (constant 0, constant 1)).1

def coefficientPositive (a : GaussianEnclosure) : Bool :=
  decide (a.error < a.center.re)

def positiveFirst16 (p : EnclosurePolynomial) : Bool :=
  ((List.range 16).map fun n => coefficientPositive (p[n]?.getD zero)).all id

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHermitianPolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Hermitian polynomial and its reflected boundary sum -/

open Polynomial Matrix

namespace DefocusingNLS

noncomputable def conjugatePolynomial (p : Polynomial ℂ) : Polynomial ℂ :=
  p.map (starRingEnd ℂ)

noncomputable def sharpPolynomial (p : Polynomial ℂ) : Polynomial ℂ :=
  (conjugatePolynomial p).comp (C (-1) * X)

noncomputable def hermitianPolynomial (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) : Polynomial ℂ :=
  C (M : ℂ) * conjugatePolynomial (T 0 i) * T 0 j +
    C s * (conjugatePolynomial (T 0 i) * T 1 j - conjugatePolynomial (T 1 i) * T 0 j)

noncomputable def reflectedHermitianPolynomial (M : ℝ) (s : ℂ)
    (T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) (i j : Fin 2) : Polynomial ℂ :=
  hermitianPolynomial M s T i j + sharpPolynomial (hermitianPolynomial M s T i j)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryCertificateSemantics
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Soundness of the boundary coefficient recipe -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

theorem constant_sound (n : ℤ) : EnclosesPolynomial (constant n) (C (n : ℂ)) := by
  refine ⟨(n : ℂ), 0, ?_, rfl, by simp⟩
  simp [coefficient, Encloses, GaussianInt.toComplex_def]

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureInputs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Parameter-box inputs to the exact boundary enclosure -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

def inputReal (ell n : ℕ) : ℤ := 50000000 * ((ell : ℤ) + 2 * (n : ℤ)) - 3125000

noncomputable def inputS (Z : ℝ) : Polynomial ℂ := C (Complex.I * (100000000 * Z : ℝ))

noncomputable def inputT (ell n : ℕ) (b : ℝ) : Polynomial ℂ :=
  C ((inputReal ell n : ℂ) - Complex.I * (100000000 * b : ℝ)) +
    X * C (Complex.I * (100000000 : ℝ))

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureState
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Soundness of the complete uncertain forward recurrence -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

abbrev PolynomialState := ((Polynomial ℂ × Polynomial ℂ) × (Polynomial ℂ × Polynomial ℂ))

noncomputable def polynomialStep (M s t : Polynomial ℂ) (xy : PolynomialState) : PolynomialState :=
  let x₀ := t * xy.1.1 + s * xy.2.1
  let x₁ := t * xy.1.2 + s * xy.2.2
  ((x₀, x₁), ((t - M) * xy.2.1 - x₀, (t - M) * xy.2.2 - x₁))

noncomputable def polynomialState (ell : ℕ) (b Z : ℝ) : ℕ → PolynomialState
  | 0 => ((1, 0), (0, 1))
  | n + 1 => polynomialStep (C ((100000000 * (ell + 5) : ℤ) : ℂ))
      (inputS Z) (inputT ell n b) (polynomialState ell b Z n)

def EnclosesState (xy : State) (pq : PolynomialState) : Prop :=
  EnclosesPolynomial xy.1.1 pq.1.1 ∧ EnclosesPolynomial xy.1.2 pq.1.2 ∧
    EnclosesPolynomial xy.2.1 pq.2.1 ∧ EnclosesPolynomial xy.2.2 pq.2.2

attribute [local irreducible] state polynomialState

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureStateLink
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The coherent enclosure state is the polynomial forward matrix -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] polynomialState

noncomputable def stateMatrix (pq : PolynomialState) : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) :=
  !![pq.1.1, pq.1.2; pq.2.1, pq.2.2]

noncomputable def scaledConstant (ell n : ℕ) (b : ℝ) : ℂ :=
  (inputReal ell n : ℂ) - Complex.I * (100000000 * b : ℝ)

noncomputable def scaledMass (ell : ℕ) : ℝ := (100000000 * (ell + 5) : ℤ)

noncomputable def scaledShift (Z : ℝ) : ℂ := Complex.I * (100000000 * Z : ℝ)

noncomputable def variableScale : Polynomial ℂ := C (100000000 : ℂ) * X

theorem polynomialStep_matrix (M s t : Polynomial ℂ) (pq : PolynomialState) :
    stateMatrix (polynomialStep M s t pq) =
      (!![t, s; -t, t - M - s] : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)) * stateMatrix pq := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [stateMatrix, polynomialStep, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEnclosureDeterminant
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Structural identities for the determinant enclosed by the certificate -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

attribute [local irreducible] polynomialState state

noncomputable def rawDeterminant (ell : ℕ) (b Z : ℝ) : Polynomial ℂ :=
  let T := stateMatrix (polynomialState ell b Z 8)
  let S := reflectedHermitianPolynomial (scaledMass ell) (scaledShift Z) T
  S 0 0 * S 1 1 - S 0 1 * conjugatePolynomial (S 0 1)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHornerTransform
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sound homogeneous Horner transforms for the three certificate charts -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

noncomputable def chartNumerator (U V : ℤ) : Polynomial ℂ := C (U : ℂ) + X * C (V : ℂ)
noncomputable def chartDenominator (J : ℤ) : Polynomial ℂ := 1 + X * C (J : ℂ)

noncomputable def polynomialTransformAux (U V J : ℤ) : List ℂ →
    Polynomial ℂ × Polynomial ℂ → Polynomial ℂ × Polynomial ℂ
  | [], qm => qm
  | a :: as, qm => polynomialTransformAux U V J as
      (qm.1 * chartNumerator U V + qm.2 * C a, qm.2 * chartDenominator J)

noncomputable def homogeneousHorner (U V J : ℤ) : List ℂ → Polynomial ℂ
  | [] => 0
  | a :: as => C a * chartDenominator J ^ as.length + chartNumerator U V * homogeneousHorner U V J as

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryEvenCoefficients
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Extracting the coherent determinant's even coefficients -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

attribute [local irreducible] rawDeterminant determinant state polynomialState

noncomputable def evenValues (ell : ℕ) (b Z : ℝ) : List ℂ :=
  (List.range 16).map fun j => (rawDeterminant ell b Z).coeff (2 * j)

attribute [local irreducible] transformAux polynomialTransformAux evenCoefficients evenValues

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryHornerEvaluation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Degree and rational-substitution identity for the chart transform -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate

noncomputable def coefficientPolynomial : List ℂ → Polynomial ℂ
  | [] => 0
  | a :: as => C a + X * coefficientPolynomial as

attribute [local irreducible] GaussianEnclosure.EnclosesPolynomial
  homogeneousHorner evenValues transformed

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryDiagonalCertificate
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A positive first diagonal value for the boundary Hermitian matrix -/

open Polynomial

namespace DefocusingNLS.BoundaryCertificate
open GaussianEnclosure

def firstDiagonal (ell : ℕ) : EnclosurePolynomial :=
  let xy := state ell 8
  symmetrize (hermitian ell xy.1.1 xy.2.1 xy.1.1 xy.2.1)

noncomputable def rawFirstDiagonal (ell : ℕ) (b Z : ℝ) : Polynomial ℂ :=
  reflectedHermitianPolynomial (scaledMass ell) (scaledShift Z)
    (stateMatrix (polynomialState ell b Z 8)) 0 0

attribute [local irreducible] state polynomialState

attribute [local irreducible] EnclosesPolynomial firstDiagonal rawFirstDiagonal

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryPositiveForm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The certified boundary matrix is positive definite -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

attribute [local irreducible] polynomialState state

noncomputable def rawBoundaryEntry (ell : ℕ) (b Z v : ℝ) (i j : Fin 2) : ℂ :=
  (reflectedHermitianPolynomial (scaledMass ell) (scaledShift Z)
    (stateMatrix (polynomialState ell b Z 8)) i j).eval (v : ℂ)

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_BoundaryForwardScaling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Removal of the integer scaling in the boundary certificate -/

open Polynomial Matrix

namespace DefocusingNLS.BoundaryCertificate

noncomputable def boundaryQ (ell : ℕ) (b v : ℝ) : ℂ :=
  (((ell : ℝ) / 2 - 1 / 32 : ℝ) : ℂ) + Complex.I * (v - b : ℝ)

attribute [local irreducible] polynomialState

end DefocusingNLS.BoundaryCertificate

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevWeights
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Summability of the twelve-dimensional Gaussian Sobolev variances

The exponent restriction in Corollary 1.2 is exactly `α > k + 6`.
We use the Euclidean integer lattice, defined as the integer span of the
standard orthonormal basis, and the existing lattice p-series theorem.
-/

namespace DefocusingNLS

/-- The frequency lattice has integer rank twelve. -/
theorem frequencyLattice_rank : Module.finrank ℤ frequencyLattice = 12 := by
  rw [ZLattice.rank ℝ frequencyLattice]
  exact finrank_euclideanSpace_fin

/-- The square Sobolev weights of the Gaussian coefficients are summable.
The lattice norm here is the Euclidean norm, as in the manuscript. -/
theorem summable_sobolev_variances (k α : ℝ) (hα : k + 6 < α) :
    Summable (fun n : frequencyLattice => (1 + ‖n‖ ^ 2) ^ (k - α)) := by
  classical
  have hexp : k - α < 0 := by linarith
  have hlattice : Summable (fun n : frequencyLattice => ‖n‖ ^ (2 * (k - α))) := by
    apply ZLattice.summable_norm_rpow frequencyLattice
    rw [frequencyLattice_rank]
    norm_num
    linarith
  have hsingle : Summable (fun n : frequencyLattice => if n = 0 then (1 : ℝ) else 0) :=
    (hasSum_ite_eq 0 1).summable
  apply Summable.of_nonneg_of_le (fun n => Real.rpow_nonneg (by positivity) _) _
    (hsingle.add hlattice)
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow (by linarith : 2 * (k - α) ≠ 0)]
  · have hnorm : 0 < ‖n‖ := norm_pos_iff.mpr hn
    simp only [hn, ↓reduceIte, zero_add]
    calc
      (1 + ‖n‖ ^ 2) ^ (k - α) ≤ (‖n‖ ^ 2) ^ (k - α) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) hexp.le
      _ = ‖n‖ ^ (2 * (k - α)) := by
        rw [Real.rpow_mul (norm_nonneg n)]
        norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_MixedFourierLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The mixed Fourier estimate used by torus localization

The localization kernel sends lattice coefficients to a continuous Fourier
variable. A finite Schur estimate gives the required ℓ²-to-L² bound; its
constants are the uniform periodized L¹ bound and the ordinary L¹ norm of
the kernel. No localization bound is assumed.
-/

open MeasureTheory

namespace DefocusingNLS

/-- Weighted Cauchy--Schwarz for the finite mixed Fourier sum. -/
theorem mixedFourier_pointwise_bound (S : Finset frequencyLattice)
    (v : frequencyLattice → ℂ)
    (K : EuclideanSpace ℝ (Fin 12) → ℂ)
    (x : EuclideanSpace ℝ (Fin 12)) (C : ℝ)
    (hK : ∑ n ∈ S, ‖K (x - n)‖ ≤ C) :
    ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2 ≤
      C * ∑ n ∈ S, ‖v n‖ ^ 2 * ‖K (x - n)‖ := by
  have hn : ‖∑ n ∈ S, v n * K (x - n)‖ ≤
      ∑ n ∈ S, ‖v n‖ * ‖K (x - n)‖ := by
    simpa only [norm_mul] using norm_sum_le S (fun n => v n * K (x - n))
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul S
    (r := fun n => ‖v n‖ * ‖K (x - n)‖)
    (f := fun n => ‖v n‖ ^ 2 * ‖K (x - n)‖)
    (g := fun n => ‖K (x - n)‖)
    (fun n _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
    (fun n _ => norm_nonneg _) (fun n _ => le_of_eq (by ring))
  have hsum : 0 ≤ ∑ n ∈ S, ‖v n‖ * ‖K (x - n)‖ :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hsum2 : 0 ≤ ∑ n ∈ S, ‖v n‖ ^ 2 * ‖K (x - n)‖ :=
    Finset.sum_nonneg (fun n _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
  calc
    _ ≤ (∑ n ∈ S, ‖v n‖ * ‖K (x - n)‖) ^ 2 := by
      nlinarith [norm_nonneg (∑ n ∈ S, v n * K (x - n))]
    _ ≤ (∑ n ∈ S, ‖v n‖ ^ 2 * ‖K (x - n)‖) * ∑ n ∈ S, ‖K (x - n)‖ := hcs
    _ ≤ (∑ n ∈ S, ‖v n‖ ^ 2 * ‖K (x - n)‖) * C :=
      mul_le_mul_of_nonneg_left hK hsum2
    _ = _ := mul_comm _ _

/-- The mixed lattice-to-continuum Fourier kernel is bounded on finite sums.
The bound is independent of the finite frequency set. -/
theorem mixedFourier_integral_bound (S : Finset frequencyLattice)
    (v : frequencyLattice → ℂ)
    (K : EuclideanSpace ℝ (Fin 12) → ℂ) (hK : Integrable K)
    (C : ℝ) (_hC : 0 ≤ C)
    (hperiod : ∀ x, ∑ n ∈ S, ‖K (x - n)‖ ≤ C) :
    Integrable (fun x => ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2) ∧
      (∫ x, ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2) ≤
        C * (∫ x, ‖K x‖) * ∑ n ∈ S, ‖v n‖ ^ 2 := by
  have hfin : Integrable (fun x => ∑ n ∈ S, v n * K (x - n)) := by
    apply integrable_finsetSum
    intro n _
    exact (hK.comp_sub_right (n : EuclideanSpace ℝ (Fin 12))).const_mul (v n)
  have hterm (n : frequencyLattice) : Integrable (fun x => ‖v n‖ ^ 2 * ‖K (x - n)‖) :=
    ((hK.comp_sub_right (n : EuclideanSpace ℝ (Fin 12))).norm).const_mul _
  have hmajor : Integrable (fun x => C * ∑ n ∈ S, ‖v n‖ ^ 2 * ‖K (x - n)‖) :=
    (integrable_finsetSum S (fun n _ => hterm n)).const_mul C
  have hpoint := mixedFourier_pointwise_bound S v K
  have hsq : Integrable (fun x => ‖∑ n ∈ S, v n * K (x - n)‖ ^ 2) := by
    apply hmajor.mono' (hfin.norm.aestronglyMeasurable.pow 2)
    filter_upwards [] with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpoint x C (hperiod x)
  refine ⟨hsq, (integral_mono hsq hmajor (fun x =>
    hpoint x C (hperiod x))).trans_eq ?_⟩
  rw [integral_const_mul, integral_finsetSum S (fun n _ => hterm n)]
  simp only [integral_const_mul]
  simp_rw [show ∀ n : frequencyLattice,
      (∫ x, ‖K (x - n)‖) = ∫ x, ‖K x‖ from
    fun n => integral_sub_right_eq_self (fun x => ‖K x‖) n]
  rw [← Finset.sum_mul]
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Nonlinear_GaussianRealization
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# A measurable Hilbert-valued realization of the Fourier series

The weighted coefficients are realized in the standard `ℓ²` Hilbert model of
the Sobolev norm. The realization is a measurable sum of coordinate vectors,
and agrees almost surely with the prescribed coefficients.
-/

open MeasureTheory Filter Topology TopologicalSpace
open scoped ENNReal

noncomputable section

namespace DefocusingNLS

/-- Finite coordinate vectors have dense complex span, so this Hilbert model
is separable. -/
instance instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 : SeparableSpace FourierL2 := by
  let S : Set FourierL2 := Set.range (fun n => lp.single 2 n (1 : ℂ))
  have hs : TopologicalSpace.IsSeparable S := (Set.countable_range _).isSeparable
  have hspan := hs.span (R := ℂ)
  apply TopologicalSpace.isSeparable_univ_iff.mp
  apply hspan.closure.mono
  intro f _
  change f ∈ (Submodule.span ℂ S).topologicalClosure
  apply (Submodule.isClosed_topologicalClosure (Submodule.span ℂ S)).mem_of_tendsto
    (lp.hasSum_single (by norm_num : (2 : ℝ≥0∞) ≠ ∞) f)
  apply Eventually.of_forall
  intro J
  apply Submodule.sum_mem
  intro n _
  apply (Submodule.span ℂ S).le_topologicalClosure
  have h : lp.single 2 n (1 : ℂ) ∈ Submodule.span ℂ S :=
    Submodule.subset_span ⟨n, rfl⟩
  simpa only [← lp.single_smul, smul_eq_mul, mul_one] using
    (Submodule.span ℂ S).smul_mem (f n) h

end DefocusingNLS

end

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevEmbedding
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Continuous point observation in the Fourier Sobolev model

For `k > 6`, the Fourier coefficients are absolutely summable in dimension
twelve. Their sum is therefore a bounded linear observation (evaluation at
the center of the torus), suitable for the blowup/nonextension argument.
-/

open MeasureTheory
open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

lemma sobolev_observation_weight_sq (k : ℝ) (n : frequencyLattice) :
    ‖(((1 + ‖n‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ)‖ ^ 2 = (1 + ‖n‖ ^ 2) ^ (-k) := by
  rw [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _),
    ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

/-- The inverse Sobolev weights form an `ℓ²` vector exactly above dimension/2. -/
noncomputable def sobolevObservationVector (k : ℝ) (hk : 6 < k) : FourierL2 :=
  ⟨fun n => (((1 + ‖n‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, sobolev_observation_weight_sq,
      zero_sub] using summable_sobolev_variances 0 k (by linarith)⟩

/-- Evaluation at the torus center, in the Fourier model of `H^k`. -/
noncomputable def sobolevCenterEvaluation (k : ℝ) (hk : 6 < k) : FourierL2 →L[ℂ] ℂ :=
  innerSL ℂ (sobolevObservationVector k hk)

/-- The bounded observation is the sum of the actual, unweighted coefficients. -/
theorem hasSum_sobolevFourierCoefficient (k : ℝ) (hk : 6 < k) (f : FourierL2) :
    HasSum (sobolevFourierCoefficient k f) (sobolevCenterEvaluation k hk f) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (sobolevObservationVector k hk) f
  change HasSum (fun n => sobolevFourierCoefficient k f n) _
  simpa [sobolevObservationVector, sobolevCenterEvaluation, sobolevFourierCoefficient,
    RCLike.inner_apply', Algebra.smul_def, mul_comm] using h

/-- Absolute summability of the unweighted Fourier series. -/
theorem summable_norm_sobolevFourierCoefficient (k : ℝ) (hk : 6 < k) (f : FourierL2) :
    Summable (fun n => ‖sobolevFourierCoefficient k f n‖) :=
  (hasSum_sobolevFourierCoefficient k hk f).summable.norm

theorem sobolevCenterEvaluation_bound (k : ℝ) (hk : 6 < k) (f : FourierL2) :
    ‖sobolevCenterEvaluation k hk f‖ ≤ ‖sobolevObservationVector k hk‖ * ‖f‖ := by
  change ‖inner ℂ (sobolevObservationVector k hk) f‖ ≤ _
  exact norm_inner_le_norm _ _

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevTorus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Continuous functions on the twelve-dimensional torus

The integer coordinates of the Euclidean frequency lattice define genuine
periodic Fourier characters. Absolute summability gives a uniformly convergent
Fourier representation, with bounded point evaluation at every torus point.
-/

open MeasureTheory Filter Topology
open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

instance instFactLtRealOfNatHMulPi_solutions : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

@[simp] theorem torusCharacter_norm_apply (n : frequencyLattice) (x : SchrodingerTorus) :
    ‖torusCharacter n x‖ = 1 := by
  simp [torusCharacter, norm_prod, fourier_apply, Circle.norm_coe]

@[simp] theorem torusCharacter_zero (n : frequencyLattice) : torusCharacter n 0 = 1 := by
  simp [torusCharacter, fourier_apply]

@[simp] theorem torusCharacter_norm (n : frequencyLattice) : ‖torusCharacter n‖ = 1 := by
  rw [ContinuousMap.norm_eq_iSup_norm]
  simp_rw [torusCharacter_norm_apply]
  exact ciSup_const

theorem summable_sobolevTorusTerm (k : ℝ) (hk : 6 < k) (f : FourierL2) :
    Summable (sobolevTorusTerm k f) := by
  apply Summable.of_norm
  simpa [sobolevTorusTerm, norm_smul] using
    summable_norm_sobolevFourierCoefficient k hk f

theorem hasSum_sobolevTorusTerm (k : ℝ) (hk : 6 < k) (f : FourierL2) :
    HasSum (sobolevTorusTerm k f) (sobolevTorusFunction k f) :=
  (summable_sobolevTorusTerm k hk f).hasSum

/-- The modulated inverse weights representing evaluation at `x`. -/
noncomputable def sobolevPointObservationVector (k : ℝ) (hk : 6 < k)
    (x : SchrodingerTorus) : FourierL2 :=
  ⟨fun n => (((1 + ‖n‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ) * conj (torusCharacter n x), by
    apply memℓp_gen
    have hs := summable_sobolev_variances 0 k (by linarith : 0 + 6 < k)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, norm_mul, Complex.norm_conj,
      torusCharacter_norm_apply, mul_one, sobolev_observation_weight_sq, zero_sub] using hs⟩

/-- Point evaluation is a continuous complex-linear functional on the Fourier Sobolev model. -/
noncomputable def sobolevPointEvaluation (k : ℝ) (hk : 6 < k)
    (x : SchrodingerTorus) : FourierL2 →L[ℂ] ℂ :=
  innerSL ℂ (sobolevPointObservationVector k hk x)

theorem hasSum_sobolevPointEvaluation (k : ℝ) (hk : 6 < k)
    (x : SchrodingerTorus) (f : FourierL2) :
    HasSum (fun n => sobolevFourierCoefficient k f n * torusCharacter n x)
      (sobolevPointEvaluation k hk x f) := by
  have h := lp.hasSum_inner (𝕜 := ℂ) (sobolevPointObservationVector k hk x) f
  change HasSum (fun n => sobolevFourierCoefficient k f n * torusCharacter n x) _
  simpa [sobolevPointObservationVector, sobolevPointEvaluation, sobolevFourierCoefficient,
    RCLike.inner_apply', Algebra.smul_def, mul_assoc, mul_left_comm, mul_comm] using h

/-- The continuous Fourier function agrees with bounded point evaluation. -/
theorem sobolevTorusFunction_apply (k : ℝ) (hk : 6 < k) (x : SchrodingerTorus)
    (f : FourierL2) : sobolevTorusFunction k f x = sobolevPointEvaluation k hk x f := by
  have h := (hasSum_sobolevTorusTerm k hk f).mapL
    (ContinuousMap.evalCLM (R := ℂ) x)
  have h' : HasSum (fun n => sobolevFourierCoefficient k f n * torusCharacter n x)
      (sobolevTorusFunction k f x) := by
    simpa [sobolevTorusTerm, smul_eq_mul] using h
  exact h'.unique (hasSum_sobolevPointEvaluation k hk x f)

/-- The norm of the evaluation vector does not depend on the torus point. -/
theorem sobolevPointObservationVector_norm (k : ℝ) (hk : 6 < k) (x : SchrodingerTorus) :
    ‖sobolevPointObservationVector k hk x‖ = ‖sobolevObservationVector k hk‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (sobolevPointObservationVector k hk x)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (sobolevObservationVector k hk)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have heq : ‖sobolevPointObservationVector k hk x‖ ^ 2 =
      ‖sobolevObservationVector k hk‖ ^ 2 := by
    rw [h1, h2]
    congr 1
    funext n
    simp [sobolevPointObservationVector, sobolevObservationVector]
  nlinarith [norm_nonneg (sobolevPointObservationVector k hk x),
    norm_nonneg (sobolevObservationVector k hk)]

/-- The pointwise Sobolev embedding bound is uniform in `x`. -/
theorem sobolevPointEvaluation_bound (k : ℝ) (hk : 6 < k)
    (x : SchrodingerTorus) (f : FourierL2) :
    ‖sobolevPointEvaluation k hk x f‖ ≤ ‖sobolevObservationVector k hk‖ * ‖f‖ := by
  change ‖inner ℂ (sobolevPointObservationVector k hk x) f‖ ≤ _
  simpa only [sobolevPointObservationVector_norm] using
    norm_inner_le_norm (𝕜 := ℂ) (sobolevPointObservationVector k hk x) f

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchrodingerFlow
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The linear Schrödinger group on the Fourier Sobolev model

Multiplication of each frequency by `exp(-i t |n|²)` defines a strongly
continuous unitary group. The same coefficient model is used for every
Sobolev index, so these isometries act on the paper's weighted Fourier spaces.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

@[simp] theorem schrodingerMultiplier_norm (t : ℝ) (n : frequencyLattice) :
    ‖schrodingerMultiplier t n‖ = 1 := by
  simp only [schrodingerMultiplier, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, zero_mul, mul_zero, sub_zero, Real.exp_zero]

@[simp] theorem schrodingerMultiplier_zero (n : frequencyLattice) :
    schrodingerMultiplier 0 n = 1 := by
  simp [schrodingerMultiplier]

theorem schrodingerMultiplier_add (t s : ℝ) (n : frequencyLattice) :
    schrodingerMultiplier (t + s) n =
      schrodingerMultiplier t n * schrodingerMultiplier s n := by
  unfold schrodingerMultiplier
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem continuous_schrodingerMultiplier (n : frequencyLattice) :
    Continuous (fun t : ℝ => schrodingerMultiplier t n) := by
  unfold schrodingerMultiplier
  fun_prop

@[simp] theorem schrodingerFlow_apply (t : ℝ) (f : FourierL2) (n : frequencyLattice) :
    schrodingerFlow t f n = schrodingerMultiplier t n * f n := rfl

@[simp] theorem schrodingerFlow_zero (f : FourierL2) : schrodingerFlow 0 f = f := by
  ext n
  simp

theorem schrodingerFlow_add (t s : ℝ) (f : FourierL2) :
    schrodingerFlow (t + s) f = schrodingerFlow t (schrodingerFlow s f) := by
  ext n
  simp [schrodingerMultiplier_add, mul_assoc]

/-- Free evolution is a complex-linear isometric equivalence, with inverse time `-t`. -/
noncomputable def schrodingerUnitary (t : ℝ) : FourierL2 ≃ₗᵢ[ℂ] FourierL2 :=
  LinearIsometryEquiv.ofSurjective (schrodingerFlow t) (by
    intro f
    refine ⟨schrodingerFlow (-t) f, ?_⟩
    rw [← schrodingerFlow_add]
    simp)

@[simp] theorem schrodingerUnitary_apply (t : ℝ) (f : FourierL2) :
    schrodingerUnitary t f = schrodingerFlow t f := rfl

/-- The free evolution is strongly continuous in every Fourier Sobolev norm. -/
theorem continuous_schrodingerFlow (f : FourierL2) :
    Continuous (fun t : ℝ => schrodingerFlow t f) := by
  rw [continuous_iff_continuousAt]
  intro t₀
  have hs : Summable (fun n : frequencyLattice => 4 * ‖f n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      ((lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mul_left 4
  have hlim := tendsto_tsum_of_dominated_convergence hs
    (f := fun t n => ‖schrodingerFlow t f n - schrodingerFlow t₀ f n‖ ^ 2)
    (g := fun _ => (0 : ℝ)) (𝓕 := 𝓝 t₀)
    (by
      intro n
      have hc : Continuous (fun t : ℝ =>
          ‖schrodingerFlow t f n - schrodingerFlow t₀ f n‖ ^ 2) := by
        change Continuous (fun t : ℝ =>
          ‖schrodingerMultiplier t n * f n - schrodingerMultiplier t₀ n * f n‖ ^ 2)
        exact ((((continuous_schrodingerMultiplier n).fun_mul continuous_const).fun_sub
          continuous_const).norm.fun_pow 2)
      simpa using (hc.continuousAt (x := t₀)).tendsto)
    (Filter.Eventually.of_forall (by
      intro t n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have hn : ‖schrodingerFlow t f n - schrodingerFlow t₀ f n‖ ≤ 2 * ‖f n‖ := by
        calc
          _ ≤ ‖schrodingerFlow t f n‖ + ‖schrodingerFlow t₀ f n‖ := norm_sub_le _ _
          _ = 2 * ‖f n‖ := by simp <;> ring
      nlinarith [norm_nonneg (schrodingerFlow t f n - schrodingerFlow t₀ f n),
        norm_nonneg (f n)]))
  have hsq : Tendsto (fun t => ‖schrodingerFlow t f - schrodingerFlow t₀ f‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have heq (t : ℝ) := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (schrodingerFlow t f - schrodingerFlow t₀ f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] at heq
    simpa only [heq, tsum_zero] using hlim
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hn' : Tendsto (fun t => ‖schrodingerFlow t f - schrodingerFlow t₀ f‖)
      (𝓝 t₀) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn'

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_FourierAbsolute
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
attribute [-simp] _root_.OAI.DefocusingNLS.schrodingerFlow_apply _root_.OAI.DefocusingNLS.schrodingerFlow_zero _root_.OAI.DefocusingNLS.schrodingerMultiplier_norm _root_.OAI.DefocusingNLS.schrodingerMultiplier_zero _root_.OAI.DefocusingNLS.schrodingerUnitary_apply _root_.OAI.DefocusingNLS.torusCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm_apply _root_.OAI.DefocusingNLS.torusCharacter_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Absolute Fourier coefficients and the quantitative ℓ¹ embedding -/

open scoped ENNReal

namespace DefocusingNLS

/-- Replace each ℓ² coordinate by its nonnegative norm, embedded in ℂ. -/
noncomputable def fourierAbsolute (f : FourierL2) : FourierL2 :=
  ⟨fun n => (‖f n‖ : ℂ), (lp.memℓp f).mono' (by intro n; simp)⟩

@[simp] theorem fourierAbsolute_apply (f : FourierL2) (n : frequencyLattice) :
    fourierAbsolute f n = (‖f n‖ : ℂ) := rfl

@[simp] theorem fourierAbsolute_norm (f : FourierL2) : ‖fourierAbsolute f‖ = ‖f‖ := by
  apply le_antisymm
  · exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by intro n; simp)
  · exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by intro n; simp)

lemma sobolevFourierCoefficient_absolute (k : ℝ) (f : FourierL2) (n : frequencyLattice) :
    sobolevFourierCoefficient k (fourierAbsolute f) n =
      (‖sobolevFourierCoefficient k f n‖ : ℂ) := by
  unfold sobolevFourierCoefficient
  change (((1 + ‖n‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ) * (‖f n‖ : ℂ) =
    (‖(((1 + ‖n‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ) * f n‖ : ℂ)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _), Complex.ofReal_mul]

/-- The Sobolev-to-ℓ¹ estimate has the same constant as point evaluation. -/
theorem tsum_norm_sobolevFourierCoefficient_le (k : ℝ) (hk : 6 < k) (f : FourierL2) :
    (∑' n, ‖sobolevFourierCoefficient k f n‖) ≤
      ‖sobolevObservationVector k hk‖ * ‖f‖ := by
  have h := hasSum_sobolevFourierCoefficient k hk (fourierAbsolute f)
  change HasSum (fun n => sobolevFourierCoefficient k (fourierAbsolute f) n) _ at h
  simp_rw [sobolevFourierCoefficient_absolute] at h
  have hr := (summable_norm_sobolevFourierCoefficient k hk f).hasSum.mapL Complex.ofRealCLM
  have hr' : HasSum (fun n => (‖sobolevFourierCoefficient k f n‖ : ℂ))
      (Complex.ofReal (∑' n, ‖sobolevFourierCoefficient k f n‖)) := by
    simpa only [Complex.ofRealCLM_apply] using hr
  have heq : sobolevCenterEvaluation k hk (fourierAbsolute f) =
      Complex.ofReal (∑' n, ‖sobolevFourierCoefficient k f n‖) := h.unique hr'
  have hb := sobolevCenterEvaluation_bound k hk (fourierAbsolute f)
  rw [heq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (fun n => norm_nonneg _)), fourierAbsolute_norm] at hb
  exact hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchrodingerGenerator
attribute [-simp] _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Two-derivative loss for the free Schrödinger evolution

In the common weighted-ℓ² model, the inclusion from `H^k` to `H^(k-2)`
multiplies by `(1+|n|²)⁻¹`. The time derivative is the bounded multiplier
`-i |n|²/(1+|n|²)`. Finite Fourier sums give the derivative of the full
flow by uniform convergence of their derivatives.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

@[simp] theorem fourierContraction_apply (m : frequencyLattice → ℂ)
    (hm : ∀ n, ‖m n‖ ≤ 1) (f : FourierL2) (n : frequencyLattice) :
    fourierContraction m hm f n = m n * f n := rfl

@[simp] theorem lowerSobolevInclusion_apply (f : FourierL2) (n : frequencyLattice) :
    lowerSobolevInclusion f n = (((1 + ‖n‖ ^ 2)⁻¹ : ℝ) : ℂ) * f n := rfl

@[simp] theorem lowerSobolevGenerator_apply (f : FourierL2) (n : frequencyLattice) :
    lowerSobolevGenerator f n =
      -Complex.I * (((‖n‖ ^ 2 / (1 + ‖n‖ ^ 2)) : ℝ) : ℂ) * f n := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_FourierConvolution
attribute [-simp] _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Young's inequality for the Fourier lattice

An absolutely summable coefficient sequence convolves boundedly with an ℓ²
sequence. The proof sums translated ℓ² vectors, so no external convolution
estimate is assumed.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

/-- A Fourier vector with its indices shifted by `m`. -/
noncomputable def fourierTranslateVector (m : frequencyLattice) (f : FourierL2) : FourierL2 :=
  ⟨fun n => f (n - m), by
    apply memℓp_gen
    exact (Equiv.subRight m).summable_iff.mpr
      ((lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal))⟩

@[simp] theorem fourierTranslateVector_apply (m : frequencyLattice) (f : FourierL2)
    (n : frequencyLattice) : fourierTranslateVector m f n = f (n - m) := rfl

theorem fourierTranslateVector_norm (m : frequencyLattice) (f : FourierL2) :
    ‖fourierTranslateVector m f‖ = ‖f‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (fourierTranslateVector m f)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, fourierTranslateVector_apply] at h1 h2
  have heq : ‖fourierTranslateVector m f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [h1, h2]
    exact (Equiv.subRight m).tsum_eq (fun n => ‖f n‖ ^ 2)
  nlinarith [norm_nonneg f, norm_nonneg (fourierTranslateVector m f)]

/-- Translation of Fourier indices is a complex-linear isometry. -/
noncomputable def fourierTranslation (m : frequencyLattice) : FourierL2 →ₗᵢ[ℂ] FourierL2 where
  toFun := fourierTranslateVector m
  map_add' f g := by ext n; rfl
  map_smul' c f := by ext n; rfl
  norm_map' := fourierTranslateVector_norm m

@[simp] theorem fourierTranslation_apply (m : frequencyLattice) (f : FourierL2)
    (n : frequencyLattice) : fourierTranslation m f n = f (n - m) := rfl

/-- Discrete convolution, formed as an ℓ²-valued absolutely convergent series. -/
noncomputable def fourierConvolution (a : frequencyLattice → ℂ) (f : FourierL2) : FourierL2 :=
  ∑' m, a m • fourierTranslation m f

theorem summable_fourierConvolution_terms (a : frequencyLattice → ℂ)
    (ha : Summable (fun m => ‖a m‖)) (f : FourierL2) :
    Summable (fun m => a m • fourierTranslation m f) := by
  apply Summable.of_norm
  simpa only [norm_smul, LinearIsometry.norm_map] using ha.mul_right ‖f‖

/-- The ℓ²-valued construction agrees with the usual coefficient convolution. -/
theorem fourierConvolution_apply (a : frequencyLattice → ℂ)
    (ha : Summable (fun m => ‖a m‖)) (f : FourierL2) (n : frequencyLattice) :
    fourierConvolution a f n = ∑' m, a m * f (n - m) := by
  have h := (summable_fourierConvolution_terms a ha f).hasSum.mapL
    (lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n)
  exact h.tsum_eq.symm

/-- Young's `ℓ¹ * ℓ² → ℓ²` inequality on the twelve-dimensional lattice. -/
theorem fourierConvolution_norm_le (a : frequencyLattice → ℂ)
    (ha : Summable (fun m => ‖a m‖)) (f : FourierL2) :
    ‖fourierConvolution a f‖ ≤ (∑' m, ‖a m‖) * ‖f‖ := by
  have hs : Summable (fun m => ‖a m • fourierTranslation m f‖) := by
    simpa only [norm_smul, LinearIsometry.norm_map] using ha.mul_right ‖f‖
  calc
    _ ≤ ∑' m, ‖a m • fourierTranslation m f‖ := norm_tsum_le_tsum_norm hs
    _ = (∑' m, ‖a m‖) * ‖f‖ := by
      simp only [norm_smul, LinearIsometry.norm_map, tsum_mul_right]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevProductWeights
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2
attribute [-simp] _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierContraction_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.lowerSobolevGenerator_apply _root_.OAI.DefocusingNLS.lowerSobolevInclusion_apply _root_.OAI.DefocusingNLS.schrodingerFlow_apply _root_.OAI.DefocusingNLS.schrodingerFlow_zero _root_.OAI.DefocusingNLS.schrodingerMultiplier_norm _root_.OAI.DefocusingNLS.schrodingerMultiplier_zero _root_.OAI.DefocusingNLS.schrodingerUnitary_apply _root_.OAI.DefocusingNLS.torusCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm_apply _root_.OAI.DefocusingNLS.torusCharacter_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The weight inequality needed for multiplication in the Sobolev Fourier model -/

namespace DefocusingNLS

theorem sobolevProductWeight_pos (k : ℝ) (n : frequencyLattice) :
    0 < sobolevProductWeight k n := Real.rpow_pos_of_pos (by positivity) _

/-- A frequency sum costs at most a fixed multiple of either input weight. -/
theorem sobolevProductWeight_add_le (k : ℝ) (hk : 0 ≤ k) (m n : frequencyLattice) :
    sobolevProductWeight k (m + n) ≤ 4 ^ (k / 2) *
      (sobolevProductWeight k m + sobolevProductWeight k n) := by
  have hsq : ‖m + n‖ ^ 2 ≤ 2 * ‖m‖ ^ 2 + 2 * ‖n‖ ^ 2 := by
    have h := norm_add_le m n
    have hp := sq_nonneg (‖m‖ - ‖n‖)
    nlinarith [norm_nonneg (m + n), norm_nonneg m, norm_nonneg n]
  have hm : 1 + ‖m‖ ^ 2 ≤ max (1 + ‖m‖ ^ 2) (1 + ‖n‖ ^ 2) := le_max_left _ _
  have hn : 1 + ‖n‖ ^ 2 ≤ max (1 + ‖m‖ ^ 2) (1 + ‖n‖ ^ 2) := le_max_right _ _
  have hb : 1 + ‖m + n‖ ^ 2 ≤ 4 * max (1 + ‖m‖ ^ 2) (1 + ‖n‖ ^ 2) := by
    linarith
  have he : 0 ≤ k / 2 := by positivity
  unfold sobolevProductWeight
  calc
    _ ≤ (4 * max (1 + ‖m‖ ^ 2) (1 + ‖n‖ ^ 2)) ^ (k / 2) :=
      Real.rpow_le_rpow (by positivity) hb he
    _ = 4 ^ (k / 2) * max ((1 + ‖m‖ ^ 2) ^ (k / 2))
        ((1 + ‖n‖ ^ 2) ^ (k / 2)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), Real.rpow_max (by positivity) (by positivity) he]
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_le
      (le_add_of_nonneg_right (Real.rpow_nonneg (by positivity) _))
      (le_add_of_nonneg_left (Real.rpow_nonneg (by positivity) _))) (by positivity)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevConvolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Weighted convolution for Sobolev multiplication

The frequency weight inequality and Young's inequality give an explicit ℓ²
majorant for the Fourier coefficients of a product.
-/

open scoped ENNReal

namespace DefocusingNLS

theorem weight_mul_sobolevFourierCoefficient (k : ℝ) (f : FourierL2)
    (n : frequencyLattice) :
    (sobolevProductWeight k n : ℂ) * sobolevFourierCoefficient k f n = f n := by
  unfold sobolevProductWeight sobolevFourierCoefficient
  change (((1 + ‖n‖ ^ 2) ^ (k / 2) : ℝ) : ℂ) *
    ((((1 + ‖n‖ ^ 2) ^ (-k / 2) : ℝ) : ℂ) * f n) = f n
  rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.rpow_add (by positivity)]
  have he : k / 2 + -k / 2 = 0 := by ring
  simp [he]

theorem weight_mul_norm_sobolevFourierCoefficient (k : ℝ) (f : FourierL2)
    (n : frequencyLattice) :
    sobolevProductWeight k n * ‖sobolevFourierCoefficient k f n‖ = ‖f n‖ := by
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sobolevProductWeight_pos k n)] using
      congrArg norm (weight_mul_sobolevFourierCoefficient k f n)

theorem norm_sobolevFourierCoefficient_le (k : ℝ) (hk : 0 ≤ k) (f : FourierL2)
    (n : frequencyLattice) : ‖sobolevFourierCoefficient k f n‖ ≤ ‖f‖ := by
  have hw : 1 ≤ sobolevProductWeight k n := by
    unfold sobolevProductWeight
    exact Real.one_le_rpow (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
  calc
    _ ≤ sobolevProductWeight k n * ‖sobolevFourierCoefficient k f n‖ :=
      le_mul_of_one_le_left (norm_nonneg _) hw
    _ = ‖f n‖ := weight_mul_norm_sobolevFourierCoefficient k f n
    _ ≤ ‖f‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f n

theorem summable_norm_sobolevProductTerms (k : ℝ) (hk : 6 < k) (f g : FourierL2)
    (n : frequencyLattice) :
    Summable (fun m => ‖sobolevFourierCoefficient k f m‖ *
      ‖sobolevFourierCoefficient k g (n - m)‖) := by
  apply Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun m => mul_le_mul_of_nonneg_left (norm_sobolevFourierCoefficient_le k (by linarith) g _)
      (norm_nonneg _))
  exact (summable_norm_sobolevFourierCoefficient k hk f).mul_right ‖g‖

theorem absolute_convolution_apply (a : frequencyLattice → ℂ)
    (ha : Summable (fun m => ‖a m‖)) (f : FourierL2) (n : frequencyLattice) :
    fourierConvolution (fun m => (‖a m‖ : ℂ)) (fourierAbsolute f) n =
      Complex.ofReal (∑' m, ‖a m‖ * ‖f (n - m)‖) := by
  rw [fourierConvolution_apply _ (by simpa using ha)]
  simp only [fourierAbsolute_apply, ← Complex.ofReal_mul, ← Complex.ofReal_tsum]

/-- The two unweighted Young convolutions which dominate the weighted product. -/
noncomputable def sobolevProductMajorant (k : ℝ) (f g : FourierL2) : FourierL2 :=
  Complex.ofReal ((4 : ℝ) ^ (k / 2)) •
    (fourierConvolution (fun m => (‖sobolevFourierCoefficient k f m‖ : ℂ)) (fourierAbsolute g) +
      fourierConvolution (fun m => (‖sobolevFourierCoefficient k g m‖ : ℂ)) (fourierAbsolute f))

theorem sobolevProductMajorant_norm_apply (k : ℝ) (hk : 6 < k) (f g : FourierL2)
    (n : frequencyLattice) :
    ‖sobolevProductMajorant k f g n‖ = 4 ^ (k / 2) *
      ((∑' m, ‖sobolevFourierCoefficient k f m‖ * ‖g (n - m)‖) +
        ∑' m, ‖sobolevFourierCoefficient k g m‖ * ‖f (n - m)‖) := by
  simp only [sobolevProductMajorant, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add,
    Pi.add_apply, smul_eq_mul]
  rw [absolute_convolution_apply _ (summable_norm_sobolevFourierCoefficient k hk f),
    absolute_convolution_apply _ (summable_norm_sobolevFourierCoefficient k hk g),
    ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  apply abs_of_nonneg
  exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
    (add_nonneg (tsum_nonneg (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (tsum_nonneg (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))))

lemma weighted_product_term_bound (k : ℝ) (hk : 0 ≤ k) (f g : FourierL2)
    (n m : frequencyLattice) :
    sobolevProductWeight k n *
        (‖sobolevFourierCoefficient k f m‖ * ‖sobolevFourierCoefficient k g (n - m)‖) ≤
      4 ^ (k / 2) * (‖f m‖ * ‖sobolevFourierCoefficient k g (n - m)‖ +
        ‖sobolevFourierCoefficient k f m‖ * ‖g (n - m)‖) := by
  have hw := sobolevProductWeight_add_le k hk m (n - m)
  have hn : m + (n - m) = n := by abel
  rw [hn] at hw
  calc
    _ ≤ (4 ^ (k / 2) * (sobolevProductWeight k m + sobolevProductWeight k (n - m))) *
        (‖sobolevFourierCoefficient k f m‖ * ‖sobolevFourierCoefficient k g (n - m)‖) :=
      mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      rw [← weight_mul_norm_sobolevFourierCoefficient k f m,
        ← weight_mul_norm_sobolevFourierCoefficient k g (n - m)]
      ring

/-- The weighted convolution is bounded pointwise by an ℓ² vector. -/
theorem weighted_sobolevProduct_le_majorant (k : ℝ) (hk : 6 < k) (f g : FourierL2)
    (n : frequencyLattice) :
    ‖(sobolevProductWeight k n : ℂ) * sobolevProductCoefficient k f g n‖ ≤
      ‖sobolevProductMajorant k f g n‖ := by
  let A := fun m : frequencyLattice => ‖f m‖ * ‖sobolevFourierCoefficient k g (n - m)‖
  let B := fun m : frequencyLattice => ‖sobolevFourierCoefficient k f m‖ * ‖g (n - m)‖
  have hA : Summable A := by
    apply Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun m => mul_le_mul_of_nonneg_right
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f m) (norm_nonneg _))
    exact ((Equiv.subLeft n).summable_iff.mpr
      (summable_norm_sobolevFourierCoefficient k hk g)).mul_left ‖f‖
  have hB : Summable B := by
    apply Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun m => mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) g (n - m)) (norm_nonneg _))
    exact (summable_norm_sobolevFourierCoefficient k hk f).mul_right ‖g‖
  have hp := summable_norm_sobolevProductTerms k hk f g n
  have hswap : (∑' m, A m) =
      ∑' m, ‖sobolevFourierCoefficient k g m‖ * ‖f (n - m)‖ := by
    rw [← (Equiv.subLeft n).tsum_eq A]
    simp only [A, Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (sobolevProductWeight_pos k n), sobolevProductMajorant_norm_apply k hk]
  calc
    _ ≤ sobolevProductWeight k n *
        ∑' m, ‖sobolevFourierCoefficient k f m‖ * ‖sobolevFourierCoefficient k g (n - m)‖ := by
      apply mul_le_mul_of_nonneg_left _ (sobolevProductWeight_pos k n).le
      simpa only [sobolevProductCoefficient, norm_mul] using
        (norm_tsum_le_tsum_norm
          (f := fun m => sobolevFourierCoefficient k f m * sobolevFourierCoefficient k g (n - m))
          (by simpa only [norm_mul] using hp))
    _ = ∑' m, sobolevProductWeight k n *
        (‖sobolevFourierCoefficient k f m‖ * ‖sobolevFourierCoefficient k g (n - m)‖) :=
      by rw [tsum_mul_left]
    _ ≤ ∑' m, 4 ^ (k / 2) * (A m + B m) :=
      (hp.mul_left _).tsum_le_tsum (fun m => weighted_product_term_bound k (by linarith) f g n m)
        ((hA.add hB).mul_left _)
    _ = _ := by rw [tsum_mul_left, hA.tsum_add hB, hswap]; ring

@[simp] theorem sobolevProduct_apply (k : ℝ) (hk : 6 < k) (f g : FourierL2)
    (n : frequencyLattice) :
    sobolevProduct k hk f g n =
      (sobolevProductWeight k n : ℂ) * sobolevProductCoefficient k f g n := by
  have hmem : Memℓp (fun n => (sobolevProductWeight k n : ℂ) *
      sobolevProductCoefficient k f g n) ((2 : ℕ) : ℝ≥0∞) :=
    (lp.memℓp (sobolevProductMajorant k f g)).mono'
      (weighted_sobolevProduct_le_majorant k hk f g)
  unfold sobolevProduct
  split_ifs
  rfl

/-- A quantitative norm bound for the two-Young-convolution majorant. -/
theorem sobolevProductMajorant_norm_le (k : ℝ) (hk : 6 < k) (f g : FourierL2) :
    ‖sobolevProductMajorant k f g‖ ≤
      2 * 4 ^ (k / 2) * ‖sobolevObservationVector k hk‖ * ‖f‖ * ‖g‖ := by
  have hf := summable_norm_sobolevFourierCoefficient k hk f
  have hg := summable_norm_sobolevFourierCoefficient k hk g
  have hcf := fourierConvolution_norm_le (fun m => (‖sobolevFourierCoefficient k f m‖ : ℂ))
    (by simpa using hf) (fourierAbsolute g)
  have hcg := fourierConvolution_norm_le (fun m => (‖sobolevFourierCoefficient k g m‖ : ℂ))
    (by simpa using hg) (fourierAbsolute f)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm, fourierAbsolute_norm] at hcf hcg
  have hC : 0 ≤ (4 : ℝ) ^ (k / 2) := Real.rpow_nonneg (by norm_num) _
  calc
    _ = 4 ^ (k / 2) * ‖fourierConvolution
        (fun m => (‖sobolevFourierCoefficient k f m‖ : ℂ)) (fourierAbsolute g) +
        fourierConvolution (fun m => (‖sobolevFourierCoefficient k g m‖ : ℂ))
          (fourierAbsolute f)‖ := by
      rw [sobolevProductMajorant, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hC]
    _ ≤ 4 ^ (k / 2) *
        (‖fourierConvolution (fun m => (‖sobolevFourierCoefficient k f m‖ : ℂ))
          (fourierAbsolute g)‖ +
        ‖fourierConvolution (fun m => (‖sobolevFourierCoefficient k g m‖ : ℂ))
          (fourierAbsolute f)‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hC
    _ ≤ 4 ^ (k / 2) * ((∑' m, ‖sobolevFourierCoefficient k f m‖) * ‖g‖ +
        (∑' m, ‖sobolevFourierCoefficient k g m‖) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hcf hcg) hC
    _ ≤ 4 ^ (k / 2) * ((‖sobolevObservationVector k hk‖ * ‖f‖) * ‖g‖ +
        (‖sobolevObservationVector k hk‖ * ‖g‖) * ‖f‖) := by
      gcongr
      · exact tsum_norm_sobolevFourierCoefficient_le k hk f
      · exact tsum_norm_sobolevFourierCoefficient_le k hk g
    _ = _ := by ring

/-- Multiplication is bounded bilinearly in the twelve-dimensional Sobolev norm. -/
theorem sobolevProduct_norm_le (k : ℝ) (hk : 6 < k) (f g : FourierL2) :
    ‖sobolevProduct k hk f g‖ ≤
      2 * 4 ^ (k / 2) * ‖sobolevObservationVector k hk‖ * ‖f‖ * ‖g‖ := by
  have h : ‖sobolevProduct k hk f g‖ ≤ ‖sobolevProductMajorant k f g‖ := by
    apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    intro n
    rw [sobolevProduct_apply]
    exact weighted_sobolevProduct_le_majorant k hk f g n
  exact h.trans (sobolevProductMajorant_norm_le k hk f g)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchrodingerTorus
attribute [-simp] _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The free equation on the actual twelve-torus

The Fourier Sobolev model embeds continuously into continuous functions for
`k>6`. For `k>8`, free evolution is differentiable in the continuous-function
norm, and its derivative is `i` times the continuous Fourier Laplacian.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

/-- The Fourier representation is a bounded linear map into continuous functions. -/
noncomputable def sobolevTorusEmbedding (k : ℝ) (hk : 6 < k) :
    FourierL2 →L[ℂ] C(SchrodingerTorus, ℂ) :=
  LinearMap.mkContinuous
    { toFun := sobolevTorusFunction k
      map_add' := by
        intro f g
        ext x
        simp only [ContinuousMap.add_apply, sobolevTorusFunction_apply k hk, map_add]
      map_smul' := by
        intro c f
        ext x
        simp only [ContinuousMap.smul_apply, sobolevTorusFunction_apply k hk,
          map_smul, RingHom.id_apply] }
    ‖sobolevObservationVector k hk‖ (by
      intro f
      apply (ContinuousMap.norm_le _ (by positivity)).mpr
      intro x
      change ‖sobolevTorusFunction k f x‖ ≤ ‖sobolevObservationVector k hk‖ * ‖f‖
      rw [sobolevTorusFunction_apply k hk]
      exact sobolevPointEvaluation_bound k hk x f)

@[simp] theorem sobolevTorusEmbedding_apply (k : ℝ) (hk : 6 < k) (f : FourierL2) :
    sobolevTorusEmbedding k hk f = sobolevTorusFunction k f := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusDerivatives
attribute [-simp] _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# Coordinate derivatives of the torus Fourier series

For `k>8`, the continuous Fourier Laplacian agrees with the sum of the
ordinary second derivatives along the twelve coordinate circles.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

theorem frequencyCoordinates_coe (n : frequencyLattice) (j : Fin 12) :
    (frequencyCoordinates n j : ℝ) = (n : EuclideanSpace ℝ (Fin 12)) j := by
  simpa [frequencyCoordinates, OrthonormalBasis.coe_toBasis_repr_apply] using
      (EuclideanSpace.basisFun (Fin 12) ℝ).toBasis.restrictScalars_repr_apply ℤ n j

theorem frequencyCoordinates_sq_sum (n : frequencyLattice) :
    ∑ j : Fin 12, (frequencyCoordinates n j : ℝ) ^ 2 = ‖n‖ ^ 2 := by
  simp_rw [frequencyCoordinates_coe]
  exact (EuclideanSpace.real_norm_sq_eq (n : EuclideanSpace ℝ (Fin 12))).symm

theorem frequencyCoordinates_sq_le (n : frequencyLattice) (j : Fin 12) :
    (frequencyCoordinates n j : ℝ) ^ 2 ≤ ‖n‖ ^ 2 := by
  rw [← frequencyCoordinates_sq_sum]
  exact Finset.single_le_sum (f := fun i : Fin 12 => (frequencyCoordinates n i : ℝ) ^ 2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevMultiplication
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Sobolev multiplication agrees with pointwise multiplication on the torus -/

namespace DefocusingNLS

lemma sobolevFourierCoefficient_add (k : ℝ) (f g : FourierL2) (n : frequencyLattice) :
    sobolevFourierCoefficient k (f + g) n =
      sobolevFourierCoefficient k f n + sobolevFourierCoefficient k g n := by
  simp only [sobolevFourierCoefficient, lp.coeFn_add, Pi.add_apply, smul_add]

lemma sobolevFourierCoefficient_smul (k : ℝ) (c : ℂ) (f : FourierL2) (n : frequencyLattice) :
    sobolevFourierCoefficient k (c • f) n = c * sobolevFourierCoefficient k f n := by
  simp only [sobolevFourierCoefficient, lp.coeFn_smul, Pi.smul_apply, Algebra.smul_def]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

lemma summable_sobolevProductTerms (k : ℝ) (hk : 6 < k) (f g : FourierL2)
    (n : frequencyLattice) : Summable (fun m =>
      sobolevFourierCoefficient k f m * sobolevFourierCoefficient k g (n - m)) := by
  apply Summable.of_norm
  simpa only [norm_mul] using summable_norm_sobolevProductTerms k hk f g n

theorem sobolevProduct_comm (k : ℝ) (hk : 6 < k) (f g : FourierL2) :
    sobolevProduct k hk f g = sobolevProduct k hk g f := by
  ext n
  simp only [sobolevProduct_apply]
  congr 1
  unfold sobolevProductCoefficient
  rw [← (Equiv.subLeft n).tsum_eq (fun m =>
    sobolevFourierCoefficient k f m * sobolevFourierCoefficient k g (n - m))]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem sobolevProduct_add_left (k : ℝ) (hk : 6 < k) (f g h : FourierL2) :
    sobolevProduct k hk (f + g) h = sobolevProduct k hk f h + sobolevProduct k hk g h := by
  ext n
  simp only [lp.coeFn_add, Pi.add_apply, sobolevProduct_apply]
  unfold sobolevProductCoefficient
  simp only [sobolevFourierCoefficient_add, add_mul]
  rw [(summable_sobolevProductTerms k hk f h n).tsum_add
    (summable_sobolevProductTerms k hk g h n)]
  ring

theorem sobolevProduct_smul_left (k : ℝ) (hk : 6 < k) (c : ℂ) (f g : FourierL2) :
    sobolevProduct k hk (c • f) g = c • sobolevProduct k hk f g := by
  ext n
  simp only [lp.coeFn_smul, Pi.smul_apply, sobolevProduct_apply, smul_eq_mul]
  unfold sobolevProductCoefficient
  simp only [sobolevFourierCoefficient_smul, mul_assoc, tsum_mul_left]
  ring

theorem sobolevProduct_add_right (k : ℝ) (hk : 6 < k) (f g h : FourierL2) :
    sobolevProduct k hk f (g + h) = sobolevProduct k hk f g + sobolevProduct k hk f h := by
  rw [sobolevProduct_comm k hk f (g + h), sobolevProduct_add_left,
    sobolevProduct_comm k hk g f, sobolevProduct_comm k hk h f]

theorem sobolevProduct_smul_right (k : ℝ) (hk : 6 < k) (c : ℂ) (f g : FourierL2) :
    sobolevProduct k hk f (c • g) = c • sobolevProduct k hk f g := by
  rw [sobolevProduct_comm k hk f (c • g), sobolevProduct_smul_left, sobolevProduct_comm k hk g f]

/-- The usual torus product is a continuous complex-bilinear operation in `H^k`. -/
noncomputable def sobolevBilinearProduct (k : ℝ) (hk : 6 < k) :
    FourierL2 →L[ℂ] FourierL2 →L[ℂ] FourierL2 :=
  (LinearMap.mk₂ ℂ (sobolevProduct k hk)
    (sobolevProduct_add_left k hk) (sobolevProduct_smul_left k hk)
    (sobolevProduct_add_right k hk) (sobolevProduct_smul_right k hk)).mkContinuous₂
      (2 * 4 ^ (k / 2) * ‖sobolevObservationVector k hk‖) (sobolevProduct_norm_le k hk)

@[simp] theorem sobolevBilinearProduct_apply (k : ℝ) (hk : 6 < k) (f g : FourierL2) :
    sobolevBilinearProduct k hk f g = sobolevProduct k hk f g := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevConjugation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Complex conjugation in the Fourier Sobolev model -/

open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

@[simp] theorem fourierConjugate_apply (f : FourierL2) (n : frequencyLattice) :
    fourierConjugate f n = conj (f (-n)) := rfl

@[simp] theorem fourierConjugate_involutive (f : FourierL2) :
    fourierConjugate (fourierConjugate f) = f := by
  ext n
  simp

@[simp] theorem fourierConjugate_norm (f : FourierL2) : ‖fourierConjugate f‖ = ‖f‖ := by
  have h1 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (fourierConjugate f)
  have h2 := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) f
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, fourierConjugate_apply, Complex.norm_conj] at h1 h2
  have heq : ‖fourierConjugate f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [h1, h2]
    exact (Equiv.neg frequencyLattice).tsum_eq (fun n => ‖f n‖ ^ 2)
  nlinarith [norm_nonneg f, norm_nonneg (fourierConjugate f)]

/-- Conjugation of torus functions is a continuous real-linear map on `H^k`. -/
noncomputable def sobolevConjugation : FourierL2 →L[ℝ] FourierL2 :=
  LinearIsometry.toContinuousLinearMap
    { toFun := fourierConjugate
      map_add' := by intro f g; ext n; simp
      map_smul' := by intro c f; ext n; simp [Algebra.smul_def]
      norm_map' := fourierConjugate_norm }

@[simp] theorem sobolevConjugation_apply (f : FourierL2) :
    sobolevConjugation f = fourierConjugate f := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevNonlinearity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-!
# The odd-power nonlinearity on the Fourier Sobolev space

The convolution product and frequency-reversing conjugation realize the actual
pointwise polynomial `|u|^(2m) u`. The induced map is smooth and locally Lipschitz
on `H^k` whenever `k > 6`.
-/

open scoped ComplexConjugate

namespace DefocusingNLS

/-- Pointwise multiplication viewed as a continuous real-bilinear operation. -/
noncomputable def sobolevRealBilinearProduct (k : ℝ) (hk : 6 < k) :
    FourierL2 →L[ℝ] FourierL2 →L[ℝ] FourierL2 :=
  (sobolevBilinearProduct k hk).bilinearRestrictScalars ℝ

@[simp] theorem sobolevRealBilinearProduct_apply (k : ℝ) (hk : 6 < k)
    (f g : FourierL2) :
    sobolevRealBilinearProduct k hk f g = sobolevProduct k hk f g := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SobolevTranslation
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Spatial translations on the actual Fourier Sobolev space -/

open Filter Topology
open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

/-- Translation by `x` multiplies the Fourier coefficients by `exp(i n·x)`. -/
noncomputable def sobolevTranslation (x : SchrodingerTorus) : FourierL2 →ₗᵢ[ℂ] FourierL2 where
  toFun f := ⟨fun n => torusCharacter n x * f n, (lp.memℓp f).mono' (by intro n; simp)⟩
  map_add' f g := by ext n; exact mul_add _ _ _
  map_smul' c f := by ext n; simp [mul_left_comm]
  norm_map' f := by
    apply le_antisymm
    · apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      simp
    · apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      simp

@[simp] theorem sobolevTranslation_apply (x : SchrodingerTorus) (f : FourierL2)
    (n : frequencyLattice) : sobolevTranslation x f n = torusCharacter n x * f n := rfl

@[simp] theorem sobolevTranslation_zero (f : FourierL2) : sobolevTranslation 0 f = f := by
  ext n
  simp

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingSobolevWeights
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact weights of the expanding-torus Sobolev norm

The norm from manuscript (lin:YL), after extracting `(2π)^12`, has squared
Fourier weight `L^(2a) ⟨n⟩^(12-2a) + L^(12-2k) |n|^(2k)`.
The auxiliary one-dimensional weights will control its inverse sum.
-/

open Set MeasureTheory

namespace DefocusingNLS

noncomputable def expandingSobolevWeightSq (a k L : ℝ) (n : frequencyLattice) : ℝ :=
  L ^ (2 * a) * (1 + ‖n‖ ^ 2) ^ (6 - a) + L ^ (12 - 2 * k) * ‖n‖ ^ (2 * k)

noncomputable def expandingOneDimWeight (a k L x : ℝ) : ℝ :=
  L ^ (a / 6) * (1 + x ^ 2) ^ ((6 - a) / 12) +
    L ^ (1 - k / 6) * |x| ^ (k / 6)

noncomputable def expandingOneDimKernel (a k L x : ℝ) : ℝ :=
  (expandingOneDimWeight a k L x)⁻¹

theorem expandingSobolevWeightSq_pos (a k L : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    0 < expandingSobolevWeightSq a k L n := by
  unfold expandingSobolevWeightSq
  exact add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (by positivity) _)) (by positivity)

theorem expandingOneDimWeight_pos (a k L x : ℝ) (hL : 1 ≤ L) :
    0 < expandingOneDimWeight a k L x := by
  unfold expandingOneDimWeight
  exact add_pos_of_pos_of_nonneg (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
    (Real.rpow_pos_of_pos (by positivity) _)) (by positivity)

theorem expandingOneDimKernel_nonneg (a k L x : ℝ) (hL : 1 ≤ L) :
    0 ≤ expandingOneDimKernel a k L x :=
  (inv_pos.mpr (expandingOneDimWeight_pos a k L x hL)).le

theorem expandingOneDimKernel_even (a k L x : ℝ) :
    expandingOneDimKernel a k L (-x) = expandingOneDimKernel a k L x := by
  simp [expandingOneDimKernel, expandingOneDimWeight]

theorem expandingOneDimKernel_zero_le (a k L : ℝ) (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) :
    expandingOneDimKernel a k L 0 ≤ 1 := by
  have hz : expandingOneDimKernel a k L 0 = (L ^ (a / 6))⁻¹ := by
    simp [expandingOneDimKernel, expandingOneDimWeight,
      Real.zero_rpow (by linarith : k / 6 ≠ 0)]
  rw [hz]
  exact inv_le_one_of_one_le₀ (Real.one_le_rpow hL (show 0 ≤ a / 6 by linarith))

theorem expandingOneDimKernel_antitone (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    AntitoneOn (expandingOneDimKernel a k L) (Ici 0) := by
  intro x hx y hy hxy
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  unfold expandingOneDimKernel
  apply (inv_le_inv₀ (expandingOneDimWeight_pos a k L y hL)
    (expandingOneDimWeight_pos a k L x hL)).mpr
  unfold expandingOneDimWeight
  simp only [abs_of_nonneg hx, abs_of_nonneg hy]
  gcongr
  linarith

/-- Below the scale, the inverse weight is controlled by the locally integrable power. -/
theorem expandingOneDimKernel_le_low (a k L x : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hL : 1 ≤ L) (hx : 0 < x) :
    expandingOneDimKernel a k L x ≤ L ^ (-a / 6) * x ^ (a / 6 - 1) := by
  have hpow : x ^ (1 - a / 6) ≤ (1 + x ^ 2) ^ ((6 - a) / 12) := by
    calc
      _ = (x ^ 2) ^ ((6 - a) / 12) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        congr 1
        ring
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
  have hden : L ^ (a / 6) * x ^ (1 - a / 6) ≤ expandingOneDimWeight a k L x := by
    unfold expandingOneDimWeight
    exact (mul_le_mul_of_nonneg_left hpow (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  calc
    expandingOneDimKernel a k L x ≤ (L ^ (a / 6) * x ^ (1 - a / 6))⁻¹ :=
      (inv_le_inv₀ (expandingOneDimWeight_pos a k L x hL) (by positivity)).mpr hden
    _ = L ^ (-a / 6) * x ^ (a / 6 - 1) := by
      rw [mul_inv_rev, ← Real.rpow_neg (by linarith : 0 ≤ L), ← Real.rpow_neg hx.le]
      have h₁ : -(a / 6) = -a / 6 := by ring
      have h₂ : -(1 - a / 6) = a / 6 - 1 := by ring
      rw [h₁, h₂]
      ring

/-- Above the scale, the inverse weight has an integrable high-order tail. -/
theorem expandingOneDimKernel_le_high (a k L x : ℝ) (hL : 1 ≤ L) (hx : 0 < x) :
    expandingOneDimKernel a k L x ≤ L ^ (k / 6 - 1) * x ^ (-k / 6) := by
  have hden : L ^ (1 - k / 6) * x ^ (k / 6) ≤ expandingOneDimWeight a k L x := by
    unfold expandingOneDimWeight
    rw [abs_of_pos hx]
    exact le_add_of_nonneg_left (by positivity)
  calc
    expandingOneDimKernel a k L x ≤ (L ^ (1 - k / 6) * x ^ (k / 6))⁻¹ :=
      (inv_le_inv₀ (expandingOneDimWeight_pos a k L x hL) (by positivity)).mpr hden
    _ = L ^ (k / 6 - 1) * x ^ (-k / 6) := by
      rw [mul_inv_rev, ← Real.rpow_neg (by linarith : 0 ≤ L), ← Real.rpow_neg hx.le]
      have h₁ : -(1 - k / 6) = k / 6 - 1 := by ring
      have h₂ : -(k / 6) = -k / 6 := by ring
      rw [h₁, h₂]
      ring

/-- The normalized weight is exactly the manuscript's volume-weighted Fourier density. -/
theorem expandingSobolevWeightSq_original (a k L : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    (2 * Real.pi * L) ^ 12 *
        ((L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) + (‖n‖ / L) ^ (2 * k)) =
      (2 * Real.pi) ^ 12 * expandingSobolevWeightSq a k L n := by
  have hLp : 0 < L := by linarith
  have hbase : L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2 =
      L ^ (-2 : ℝ) * (1 + ‖n‖ ^ 2) := by
    rw [Real.rpow_neg hLp.le, Real.rpow_two]
    field_simp
  have hlow : L ^ 12 * (L ^ (-2 : ℝ)) ^ (6 - a) = L ^ (2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le, ← Real.rpow_add hLp]
    congr 1
    ring
  have hhigh : L ^ 12 / L ^ (2 * k) = L ^ (12 - 2 * k) := by
    rw [← Real.rpow_natCast, Real.rpow_sub hLp]
    norm_num
  rw [hbase, Real.mul_rpow (by positivity) (by positivity),
    Real.div_rpow (norm_nonneg n) hLp.le, mul_pow]
  unfold expandingSobolevWeightSq
  calc
    _ = (2 * Real.pi) ^ 12 *
        ((L ^ 12 * (L ^ (-2 : ℝ)) ^ (6 - a)) * (1 + ‖n‖ ^ 2) ^ (6 - a) +
          (L ^ 12 / L ^ (2 * k)) * ‖n‖ ^ (2 * k)) := by ring
    _ = _ := by rw [hlow, hhigh]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOneDimensional
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The scale-uniform one-dimensional inverse-weight bound -/

open Set MeasureTheory

namespace DefocusingNLS

theorem continuous_expandingOneDimKernel (a k L : ℝ) (hk : 8 < k) (hL : 1 ≤ L) :
    Continuous (expandingOneDimKernel a k L) := by
  have hlow : Continuous (fun x : ℝ => (1 + x ^ 2) ^ ((6 - a) / 12)) :=
    (continuous_const.add (continuous_id.pow 2)).rpow_const
      (fun x : ℝ => Or.inl (ne_of_gt (show 0 < 1 + x ^ 2 by positivity)))
  have hhigh : Continuous (fun x : ℝ => |x| ^ (k / 6)) :=
    continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
  exact ((continuous_const.mul hlow).add (continuous_const.mul hhigh)).inv₀
    (fun x => (expandingOneDimWeight_pos a k L x hL).ne')

theorem expanding_low_integral (a L : ℝ) (ha : 0 < a) (hL : 1 ≤ L) :
    (∫ x in Ioc 0 L, L ^ (-a / 6) * x ^ (a / 6 - 1)) = 1 / (a / 6) := by
  have hLp : 0 < L := by linarith
  rw [← intervalIntegral.integral_of_le hLp.le, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl (by linarith))]
  have he : a / 6 - 1 + 1 = a / 6 := by ring
  rw [he, Real.zero_rpow (by positivity : a / 6 ≠ 0), sub_zero]
  calc
    _ = (L ^ (-a / 6) * L ^ (a / 6)) / (a / 6) := by ring
    _ = _ := by
      rw [← Real.rpow_add hLp, show -a / 6 + a / 6 = 0 by ring, Real.rpow_zero]

theorem expanding_high_integral (k L : ℝ) (hk : 8 < k) (hL : 1 ≤ L) :
    (∫ x in Ioi L, L ^ (k / 6 - 1) * x ^ (-k / 6)) = 1 / (k / 6 - 1) := by
  have hLp : 0 < L := by linarith
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith) hLp]
  have he : -k / 6 + 1 = -(k / 6 - 1) := by ring
  rw [he, div_neg, neg_div, neg_neg]
  calc
    _ = (L ^ (k / 6 - 1) * L ^ (-(k / 6 - 1))) / (k / 6 - 1) := by ring
    _ = _ := by
      rw [← Real.rpow_add hLp, add_neg_cancel, Real.rpow_zero]

/-- The inverse one-dimensional weight has an integral bounded independently of `L`. -/
theorem expandingOneDimKernel_integrable_bound (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    IntegrableOn (expandingOneDimKernel a k L) (Ioi 0) ∧
      (∫ x in Ioi 0, expandingOneDimKernel a k L x) ≤
        1 / (a / 6) + 1 / (k / 6 - 1) := by
  have hLp : 0 < L := by linarith
  have hlow : IntegrableOn (fun x : ℝ => L ^ (-a / 6) * x ^ (a / 6 - 1)) (Ioc 0 L) := by
    have hp : IntegrableOn (fun x : ℝ => x ^ (a / 6 - 1)) (Ioc 0 L) := by
      apply (integrableOn_Ioc_iff_integrableOn_Ioo
        (f := fun x : ℝ => x ^ (a / 6 - 1)) (by finiteness)).mpr
      exact (intervalIntegral.integrableOn_Ioo_rpow_iff hLp).mpr (by linarith)
    exact hp.const_mul _
  have hhigh : IntegrableOn (fun x : ℝ => L ^ (k / 6 - 1) * x ^ (-k / 6)) (Ioi L) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith) hLp).const_mul _
  have hc : AEStronglyMeasurable (expandingOneDimKernel a k L) (volume : Measure ℝ) :=
    (continuous_expandingOneDimKernel a k L hk hL).aestronglyMeasurable
  have hklow : IntegrableOn (expandingOneDimKernel a k L) (Ioc 0 L) := by
    apply hlow.mono' hc.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (expandingOneDimKernel_nonneg a k L x hL)]
    exact expandingOneDimKernel_le_low a k L x ha ha1 hL hx.1
  have hkhigh : IntegrableOn (expandingOneDimKernel a k L) (Ioi L) := by
    apply hhigh.mono' hc.restrict
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (expandingOneDimKernel_nonneg a k L x hL)]
    exact expandingOneDimKernel_le_high a k L x hL (hLp.trans hx)
  have hunion : Ioc 0 L ∪ Ioi L = Ioi (0 : ℝ) := Ioc_union_Ioi_eq_Ioi hLp.le
  have hdis : Disjoint (Ioc (0 : ℝ) L) (Ioi L) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact (not_lt_of_ge hx.2) hy
  refine ⟨by rw [← hunion]; exact hklow.union hkhigh, ?_⟩
  rw [← hunion, setIntegral_union hdis measurableSet_Ioi hklow hkhigh]
  calc
    _ ≤ (∫ x in Ioc 0 L, L ^ (-a / 6) * x ^ (a / 6 - 1)) +
        ∫ x in Ioi L, L ^ (k / 6 - 1) * x ^ (-k / 6) := by
      apply add_le_add
      · exact setIntegral_mono_on hklow hlow measurableSet_Ioc
          (fun x hx => expandingOneDimKernel_le_low a k L x ha ha1 hL hx.1)
      · exact setIntegral_mono_on hkhigh hhigh measurableSet_Ioi
          (fun x hx => expandingOneDimKernel_le_high a k L x hL (hLp.trans hx))
    _ = _ := by rw [expanding_low_integral a L ha hL, expanding_high_integral k L hk hL]

/-- The full integer inverse-weight sum is uniformly bounded on all expanding scales. -/
theorem expandingOneDimKernel_integer_sum_bound (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    Summable (fun n : ℤ => expandingOneDimKernel a k L n) ∧
      (∑' n : ℤ, expandingOneDimKernel a k L n) ≤
        1 + 2 * (1 / (a / 6) + 1 / (k / 6 - 1)) := by
  have hanti := expandingOneDimKernel_antitone a k L ha ha1 hk hL
  obtain ⟨hint, hib⟩ := expandingOneDimKernel_integrable_bound a k L ha ha1 hk hL
  have hnon : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ expandingOneDimKernel a k L x :=
    fun x _ => expandingOneDimKernel_nonneg a k L x hL
  have hs : Summable (fun n : ℕ => expandingOneDimKernel a k L (n : ℝ)) :=
    hanti.summable_of_integrableOn_Ioi_zero hint hnon
  have hs1 : Summable (fun n : ℕ => expandingOneDimKernel a k L (n + 1)) :=
    by simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  have hneg : Summable (fun n : ℕ =>
      expandingOneDimKernel a k L (((-((n : ℤ) + 1)) : ℤ) : ℝ)) := by
    simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      expandingOneDimKernel_even] using hs1
  have hnat : Summable (fun n : ℕ => expandingOneDimKernel a k L ((n : ℤ) : ℝ)) :=
    by simpa only [Int.cast_natCast] using hs
  have hintsum : Summable (fun n : ℤ => expandingOneDimKernel a k L (n : ℝ)) :=
    Summable.of_nat_of_neg_add_one
      (f := fun n : ℤ => expandingOneDimKernel a k L (n : ℝ)) hnat hneg
  refine ⟨hintsum, ?_⟩
  rw [tsum_of_nat_of_neg_add_one
    (f := fun n : ℤ => expandingOneDimKernel a k L (n : ℝ)) hnat hneg]
  simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
    expandingOneDimKernel_even]
  have hb0 : (∑' n : ℕ, expandingOneDimKernel a k L (n : ℝ)) ≤
      expandingOneDimKernel a k L 0 + (1 / (a / 6) + 1 / (k / 6 - 1)) :=
    (hanti.tsum_le_integral hint hnon).trans
    (add_le_add le_rfl hib)
  have hb1 : (∑' n : ℕ, expandingOneDimKernel a k L (n + 1 : ℕ)) ≤
      1 / (a / 6) + 1 / (k / 6 - 1) :=
    (hanti.tsum_add_one_le_integral hint hnon).trans hib
  simp only [Nat.cast_add, Nat.cast_one] at hb1
  have hz := expandingOneDimKernel_zero_le a k L ha hk hL
  linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeightProduct
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A separable majorant for the expanding-torus inverse weight -/

open Set

namespace DefocusingNLS

theorem expandingOneDimWeight_coordinate_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (n : frequencyLattice) (j : Fin 12) :
    expandingOneDimWeight a k L (frequencyCoordinates n j) ≤
      L ^ (a / 6) * (1 + ‖n‖ ^ 2) ^ ((6 - a) / 12) +
        L ^ (1 - k / 6) * ‖n‖ ^ (k / 6) := by
  have hs := frequencyCoordinates_sq_le n j
  have hn : |(frequencyCoordinates n j : ℝ)| ≤ ‖n‖ := by
    nlinarith [sq_abs (frequencyCoordinates n j : ℝ), norm_nonneg n,
      abs_nonneg (frequencyCoordinates n j : ℝ)]
  unfold expandingOneDimWeight
  apply add_le_add
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by positivity) (add_le_add le_rfl hs) (by linarith))
      (by positivity)
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (abs_nonneg _) hn (by linarith)) (by positivity)

theorem expandingWeight_product_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (n : frequencyLattice) :
    (∏ j : Fin 12, expandingOneDimWeight a k L (frequencyCoordinates n j)) ≤
      2 ^ 12 * expandingSobolevWeightSq a k L n := by
  let A := L ^ (a / 6) * (1 + ‖n‖ ^ 2) ^ ((6 - a) / 12)
  let B := L ^ (1 - k / 6) * ‖n‖ ^ (k / 6)
  have hA : 0 ≤ A := by dsimp [A] <;> positivity
  have hB : 0 ≤ B := by dsimp [B] <;> positivity
  have hAp : A ^ 12 = L ^ (2 * a) * (1 + ‖n‖ ^ 2) ^ (6 - a) := by
    dsimp [A]
    rw [mul_pow]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ L)]
      congr 1
      ring
    · have he : ((6 - a) / 12) * (12 : ℝ) = 6 - a := by ring
      rw [← Real.rpow_natCast]
      have hh := (Real.rpow_mul (x := 1 + ‖n‖ ^ 2) (by positivity) ((6 - a) / 12) 12).symm
      rw [he] at hh
      exact hh
  have hBp : B ^ 12 = L ^ (12 - 2 * k) * ‖n‖ ^ (2 * k) := by
    dsimp [B]
    rw [mul_pow]
    congr 1
    · rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ L)]
      congr 1
      ring
    · have he : (k / 6) * (12 : ℝ) = 2 * k := by ring
      rw [← Real.rpow_natCast]
      have hh := (Real.rpow_mul (x := ‖n‖) (norm_nonneg n) (k / 6) 12).symm
      rw [he] at hh
      exact hh
  have hpow : (A + B) ^ 12 ≤ (2 : ℝ) ^ 12 * (A ^ 12 + B ^ 12) := by
    rcases le_total A B with h | h
    · calc
        _ ≤ (2 * B) ^ 12 := by gcongr; linarith
        _ = (2 : ℝ) ^ 12 * B ^ 12 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_left (pow_nonneg hA 12)) (by positivity)
    · calc
        _ ≤ (2 * A) ^ 12 := by gcongr; linarith
        _ = (2 : ℝ) ^ 12 * A ^ 12 := mul_pow _ _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right (pow_nonneg hB 12)) (by positivity)
  calc
    _ ≤ ∏ _ : Fin 12, (A + B) := by
      apply Finset.prod_le_prod
      · intro j _
        exact (expandingOneDimWeight_pos a k L _ hL).le
      · intro j _
        exact expandingOneDimWeight_coordinate_le a k L ha ha1 hk hL n j
    _ = (A + B) ^ 12 := by simp
    _ ≤ (2 : ℝ) ^ 12 * (A ^ 12 + B ^ 12) := hpow
    _ = _ := by rw [hAp, hBp]; rfl

/-- The inverse radial weight is dominated by a product with a uniform integer sum. -/
theorem expandingSobolevWeight_inv_le_product (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (n : frequencyLattice) :
    (expandingSobolevWeightSq a k L n)⁻¹ ≤
      2 ^ 12 * ∏ j : Fin 12, expandingOneDimKernel a k L (frequencyCoordinates n j) := by
  have hp : 0 < ∏ j : Fin 12, expandingOneDimWeight a k L (frequencyCoordinates n j) :=
    Finset.prod_pos (fun j _ => expandingOneDimWeight_pos a k L _ hL)
  have h := (div_le_div_iff₀ (expandingSobolevWeightSq_pos a k L hL n) hp).mpr
    (show (1 : ℝ) * (∏ j : Fin 12, expandingOneDimWeight a k L (frequencyCoordinates n j)) ≤
      2 ^ 12 * expandingSobolevWeightSq a k L n by
      simpa only [one_mul] using expandingWeight_product_le a k L ha ha1 hk hL n)
  simpa only [one_div, one_mul, div_eq_mul_inv, Finset.prod_inv_distrib, expandingOneDimKernel] using h

theorem frequencyCoordinates_injective : Function.Injective frequencyCoordinates := by
  intro n m h
  apply Subtype.ext
  ext j
  have hc := congrFun h j
  exact_mod_cast (frequencyCoordinates_coe n j).symm.trans
    ((congrArg (fun z : ℤ => (z : ℝ)) hc).trans (frequencyCoordinates_coe m j))

/-- Summing the separable majorant uses only finite products and the one-dimensional sum. -/
theorem sum_expandingKernel_product_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (S : Finset frequencyLattice) :
    (∑ n ∈ S, ∏ j : Fin 12, expandingOneDimKernel a k L (frequencyCoordinates n j)) ≤
      (1 + 2 * (1 / (a / 6) + 1 / (k / 6 - 1))) ^ 12 := by
  classical
  let K : ℤ → ℝ := fun z => expandingOneDimKernel a k L z
  let U : Finset ℤ := S.biUnion (fun n => Finset.univ.image (frequencyCoordinates n))
  let T : Finset (Fin 12 → ℤ) := S.image frequencyCoordinates
  have hTU : T ⊆ Fintype.piFinset (fun _ : Fin 12 => U) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    simp only [Fintype.mem_piFinset]
    intro j
    exact Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨hKs, hKb⟩ := expandingOneDimKernel_integer_sum_bound a k L ha ha1 hk hL
  have hU : (∑ z ∈ U, K z) ≤ 1 + 2 * (1 / (a / 6) + 1 / (k / 6 - 1)) :=
    (hKs.sum_le_tsum U (fun z _ => expandingOneDimKernel_nonneg a k L z hL)).trans hKb
  have hUnonneg : 0 ≤ ∑ z ∈ U, K z :=
    Finset.sum_nonneg (fun z _ => expandingOneDimKernel_nonneg a k L z hL)
  calc
    _ = ∑ p ∈ T, ∏ j : Fin 12, K (p j) := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => frequencyCoordinates_injective h
    _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin 12 => U), ∏ j : Fin 12, K (p j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTU (fun _ _ _ => by
        apply Finset.prod_nonneg
        intro j _
        exact expandingOneDimKernel_nonneg a k L _ hL)
    _ = (∑ z ∈ U, K z) ^ 12 := by
      rw [Finset.sum_prod_piFinset]
      simp
    _ ≤ _ := by gcongr

/-- The exact normalized inverse weights have a scale-independent summability bound. -/
theorem summable_expandingSobolevWeight_inv (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    Summable (fun n : frequencyLattice => (expandingSobolevWeightSq a k L n)⁻¹) ∧
      (∑' n : frequencyLattice, (expandingSobolevWeightSq a k L n)⁻¹) ≤
        2 ^ 12 * (1 + 2 * (1 / (a / 6) + 1 / (k / 6 - 1))) ^ 12 := by
  have hnon : ∀ n : frequencyLattice, 0 ≤ (expandingSobolevWeightSq a k L n)⁻¹ :=
    fun n => (inv_pos.mpr (expandingSobolevWeightSq_pos a k L hL n)).le
  have hb (S : Finset frequencyLattice) :
      (∑ n ∈ S, (expandingSobolevWeightSq a k L n)⁻¹) ≤
        2 ^ 12 * (1 + 2 * (1 / (a / 6) + 1 / (k / 6 - 1))) ^ 12 := by
    calc
      _ ≤ ∑ n ∈ S, 2 ^ 12 * ∏ j : Fin 12,
          expandingOneDimKernel a k L (frequencyCoordinates n j) :=
        Finset.sum_le_sum (fun n _ => expandingSobolevWeight_inv_le_product a k L ha ha1 hk hL n)
      _ = 2 ^ 12 * (∑ n ∈ S, ∏ j : Fin 12,
          expandingOneDimKernel a k L (frequencyCoordinates n j)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (sum_expandingKernel_product_le a k L ha ha1 hk hL S)
        (by positivity)
  have hs := summable_of_sum_le hnon hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Certificates_ScaledLatticeKernel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A lattice sampling bound uniform as the mesh tends to zero

The exact Cauchy-kernel integral and the integral test give a one-dimensional
bound.  A twelve-coordinate product then controls the radial kernel.
-/

open Set MeasureTheory

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def scaledCauchyKernel (L x : ℝ) : ℝ := (1 + (x / L) ^ 2)⁻¹

theorem scaledCauchyKernel_nonneg (L x : ℝ) : 0 ≤ scaledCauchyKernel L x := by
  unfold scaledCauchyKernel
  positivity

theorem scaledCauchyKernel_even (L x : ℝ) : scaledCauchyKernel L (-x) = scaledCauchyKernel L x := by
  simp only [scaledCauchyKernel, neg_div, even_two.neg_pow]

theorem scaledCauchyKernel_antitone (L : ℝ) (hL : 0 < L) :
    AntitoneOn (scaledCauchyKernel L) (Ici 0) := by
  intro x hx y hy hxy
  unfold scaledCauchyKernel
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  change 0 ≤ x at hx
  change 0 ≤ y at hy
  gcongr

theorem scaledCauchyKernel_integrable (L : ℝ) (hL : 0 < L) :
    Integrable (scaledCauchyKernel L) := by
  change Integrable (fun x => (1 + (x / L) ^ 2)⁻¹)
  simpa only [div_eq_inv_mul] using
    (integrable_inv_one_add_sq.comp_mul_left' (inv_ne_zero hL.ne')).congr
      (Filter.Eventually.of_forall fun x => rfl)

theorem integral_scaledCauchyKernel (L : ℝ) (hL : 0 < L) :
    (∫ x, scaledCauchyKernel L x) = Real.pi * L := by
  simp only [scaledCauchyKernel, div_eq_inv_mul]
  rw [Measure.integral_comp_mul_left (fun x : ℝ => (1 + x ^ 2)⁻¹) L⁻¹, integral_univ_inv_one_add_sq,
    inv_inv, abs_of_pos hL, smul_eq_mul, mul_comm]

theorem scaledCauchyKernel_integer_sum (L : ℝ) (hL : 1 ≤ L) :
    Summable (fun n : ℤ => scaledCauchyKernel L n) ∧
      (∑' n : ℤ, scaledCauchyKernel L n) ≤ (1 + 2 * Real.pi) * L := by
  have hLp : 0 < L := by linarith
  have ha := scaledCauchyKernel_antitone L hLp
  have hi := (scaledCauchyKernel_integrable L hLp).integrableOn (s := Ioi 0)
  have hp : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ scaledCauchyKernel L x :=
    fun x _ => scaledCauchyKernel_nonneg L x
  have hb : (∫ x in Ioi 0, scaledCauchyKernel L x) ≤ Real.pi * L := by
    rw [← integral_scaledCauchyKernel L hLp]
    exact setIntegral_le_integral (scaledCauchyKernel_integrable L hLp)
      (Filter.Eventually.of_forall (scaledCauchyKernel_nonneg L))
  have hs := ha.summable_of_integrableOn_Ioi_zero hi hp
  have hs1 : Summable (fun n : ℕ => scaledCauchyKernel L (n + 1)) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr hs
  have hnat : Summable (fun n : ℕ => scaledCauchyKernel L ((n : ℤ) : ℝ)) := by
    simpa only [Int.cast_natCast] using hs
  have hneg : Summable (fun n : ℕ => scaledCauchyKernel L (((-((n : ℤ) + 1)) : ℤ) : ℝ)) := by
    simpa only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
      scaledCauchyKernel_even] using hs1
  refine ⟨Summable.of_nat_of_neg_add_one hnat hneg, ?_⟩
  rw [tsum_of_nat_of_neg_add_one
    (f := fun n : ℤ => scaledCauchyKernel L n) hnat hneg]
  simp only [Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one, scaledCauchyKernel_even]
  have h0 := (ha.tsum_le_integral hi hp).trans (add_le_add le_rfl hb)
  have h1 := (ha.tsum_add_one_le_integral hi hp).trans hb
  simp only [scaledCauchyKernel, zero_div, zero_pow (by decide : 2 ≠ 0), add_zero, inv_one] at h0
  change (∑' n : ℕ, scaledCauchyKernel L n) ≤ 1 + Real.pi * L at h0
  simp only [Nat.cast_add, Nat.cast_one] at h1
  nlinarith [Real.pi_pos]

theorem scaled_frequencyCoordinates_injective : Function.Injective frequencyCoordinates := by
  intro n m h
  apply Subtype.ext
  ext j
  have hc := congrFun h j
  exact_mod_cast (frequencyCoordinates_coe n j).symm.trans
    ((congrArg (fun z : ℤ => (z : ℝ)) hc).trans (frequencyCoordinates_coe m j))

theorem sum_scaledCauchyKernel_product (L : ℝ) (hL : 1 ≤ L) (S : Finset frequencyLattice) :
    (∑ n ∈ S, ∏ j : Fin 12, scaledCauchyKernel L (frequencyCoordinates n j)) ≤
      ((1 + 2 * Real.pi) * L) ^ 12 := by
  classical
  let K : ℤ → ℝ := fun z => scaledCauchyKernel L z
  let U : Finset ℤ := S.biUnion (fun n => Finset.univ.image (frequencyCoordinates n))
  let T : Finset (Fin 12 → ℤ) := S.image frequencyCoordinates
  have hTU : T ⊆ Fintype.piFinset (fun _ : Fin 12 => U) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hp
    simp only [Fintype.mem_piFinset]
    intro j
    exact Finset.mem_biUnion.mpr ⟨n, hn, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  obtain ⟨hKs, hKb⟩ := scaledCauchyKernel_integer_sum L hL
  have hU : (∑ z ∈ U, K z) ≤ (1 + 2 * Real.pi) * L :=
    (hKs.sum_le_tsum U (fun z _ => scaledCauchyKernel_nonneg L z)).trans hKb
  have hUnonneg : 0 ≤ ∑ z ∈ U, K z :=
    Finset.sum_nonneg (fun z _ => scaledCauchyKernel_nonneg L z)
  calc
    _ = ∑ p ∈ T, ∏ j : Fin 12, K (p j) := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => scaled_frequencyCoordinates_injective h
    _ ≤ ∑ p ∈ Fintype.piFinset (fun _ : Fin 12 => U), ∏ j : Fin 12, K (p j) :=
      Finset.sum_le_sum_of_subset_of_nonneg hTU (fun _ _ _ => by
        apply Finset.prod_nonneg
        intro j _
        exact scaledCauchyKernel_nonneg L _)
    _ = (∑ z ∈ U, K z) ^ 12 := by rw [Finset.sum_prod_piFinset]; simp
    _ ≤ _ := by gcongr

theorem scaledRadialKernel_le_product (L : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    ((1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ))⁻¹ ≤
      ∏ j : Fin 12, scaledCauchyKernel L (frequencyCoordinates n j) := by
  have hLp : 0 < L := by linarith
  have hn : ‖(L⁻¹ : ℝ) • (n : E)‖ = ‖n‖ / L := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hLp, div_eq_inv_mul,
      Submodule.norm_coe]
  have heach (j : Fin 12) : 1 + ((frequencyCoordinates n j : ℝ) / L) ^ 2 ≤
      1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2 := by
    rw [hn, div_pow, div_pow]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (frequencyCoordinates_sq_le n j)
      (sq_nonneg L))
  have hprod : (∏ j : Fin 12, (1 + ((frequencyCoordinates n j : ℝ) / L) ^ 2)) ≤
      (1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ) := by
    calc
      _ ≤ ∏ _ : Fin 12, (1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) := by
        apply Finset.prod_le_prod
        · intro j _
          positivity
        · intro j _
          exact heach j
      _ = _ := by simp
  have hpos : 0 < ∏ j : Fin 12, (1 + ((frequencyCoordinates n j : ℝ) / L) ^ 2) :=
    Finset.prod_pos (fun j _ => by positivity)
  simpa only [scaledCauchyKernel, Finset.prod_inv_distrib] using
    (inv_le_inv₀ (by positivity) hpos).mpr hprod

theorem scaledRadialKernel_sum (L : ℝ) (hL : 1 ≤ L) :
    Summable (fun n : frequencyLattice => ((1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ))⁻¹) ∧
      (∑' n : frequencyLattice, ((1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ))⁻¹) ≤
        ((1 + 2 * Real.pi) * L) ^ 12 := by
  have hnon (n : frequencyLattice) :
      0 ≤ ((1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ))⁻¹ := by positivity
  have hb (S : Finset frequencyLattice) :
      (∑ n ∈ S, ((1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ))⁻¹) ≤
        ((1 + 2 * Real.pi) * L) ^ 12 :=
    (Finset.sum_le_sum (fun n _ => scaledRadialKernel_le_product L hL n)).trans
      (sum_scaledCauchyKernel_product L hL S)
  have hs := summable_of_sum_le hnon hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeightAddition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The uniform weight inequality for multiplication in Y_L -/

namespace DefocusingNLS

/-- The positive Fourier weight whose ℓ² norm is exactly the manuscript's `Y_L` norm. -/
noncomputable def expandingSobolevWeight (a k L : ℝ) (n : frequencyLattice) : ℝ :=
  (2 * Real.pi) ^ 6 * Real.sqrt (expandingSobolevWeightSq a k L n)

theorem expandingSobolevWeight_pos (a k L : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    0 < expandingSobolevWeight a k L n := by
  unfold expandingSobolevWeight
  exact mul_pos (pow_pos (by positivity) _)
    (Real.sqrt_pos.2 (expandingSobolevWeightSq_pos a k L hL n))

theorem expandingSobolevWeight_sq (a k L : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingSobolevWeight a k L n ^ 2 =
      (2 * Real.pi) ^ 12 * expandingSobolevWeightSq a k L n := by
  unfold expandingSobolevWeight
  rw [mul_pow, Real.sq_sqrt (expandingSobolevWeightSq_pos a k L hL n).le, ← pow_mul]

theorem norm_rpow_add_le (k : ℝ) (hk : 8 < k) (m n : frequencyLattice) :
    ‖m + n‖ ^ (2 * k) ≤ 4 ^ k * (‖m‖ ^ (2 * k) + ‖n‖ ^ (2 * k)) := by
  have hm : ‖m‖ ≤ max ‖m‖ ‖n‖ := le_max_left _ _
  have hn : ‖n‖ ≤ max ‖m‖ ‖n‖ := le_max_right _ _
  have hs : ‖m + n‖ ≤ 2 * max ‖m‖ ‖n‖ := by linarith [norm_add_le m n]
  have he : 0 ≤ 2 * k := by linarith
  calc
    _ ≤ (2 * max ‖m‖ ‖n‖) ^ (2 * k) :=
      Real.rpow_le_rpow (norm_nonneg _) hs he
    _ = 4 ^ k * max (‖m‖ ^ (2 * k)) (‖n‖ ^ (2 * k)) := by
      rw [Real.mul_rpow (by norm_num) (by positivity),
        Real.rpow_max (norm_nonneg _) (norm_nonneg _) he]
      congr 1
      rw [Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ))]
      norm_num
    _ ≤ _ := mul_le_mul_of_nonneg_left (max_le
      (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
      (by positivity)

/-- The squared weight has an addition constant independent of the growing torus scale. -/
theorem expandingSobolevWeightSq_add_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m n : frequencyLattice) :
    expandingSobolevWeightSq a k L (m + n) ≤
      4 ^ k * (expandingSobolevWeightSq a k L m + expandingSobolevWeightSq a k L n) := by
  have hl := sobolevProductWeight_add_le (2 * (6 - a)) (by linarith) m n
  have hl' : (1 + ‖m + n‖ ^ 2) ^ (6 - a) ≤
      4 ^ (6 - a) * ((1 + ‖m‖ ^ 2) ^ (6 - a) + (1 + ‖n‖ ^ 2) ^ (6 - a)) := by
    have he : 2 * (6 - a) / 2 = 6 - a := by ring
    simpa only [sobolevProductWeight, he] using hl
  have hc : (4 : ℝ) ^ (6 - a) ≤ 4 ^ k :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hl'' : (1 + ‖m + n‖ ^ 2) ^ (6 - a) ≤
      4 ^ k * ((1 + ‖m‖ ^ 2) ^ (6 - a) + (1 + ‖n‖ ^ 2) ^ (6 - a)) :=
    hl'.trans (mul_le_mul_of_nonneg_right hc (by positivity))
  have hh := norm_rpow_add_le k hk m n
  unfold expandingSobolevWeightSq
  calc
    _ ≤ L ^ (2 * a) * (4 ^ k *
        ((1 + ‖m‖ ^ 2) ^ (6 - a) + (1 + ‖n‖ ^ 2) ^ (6 - a))) +
      L ^ (12 - 2 * k) * (4 ^ k * (‖m‖ ^ (2 * k) + ‖n‖ ^ (2 * k))) :=
      add_le_add (mul_le_mul_of_nonneg_left hl'' (by positivity))
        (mul_le_mul_of_nonneg_left hh (by positivity))
    _ = _ := by ring

/-- The exact positive weight satisfies the two-term Young convolution inequality. -/
theorem expandingSobolevWeight_add_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m n : frequencyLattice) :
    expandingSobolevWeight a k L (m + n) ≤
      Real.sqrt (4 ^ k) * (expandingSobolevWeight a k L m + expandingSobolevWeight a k L n) := by
  have h := Real.sqrt_le_sqrt (expandingSobolevWeightSq_add_le a k L ha ha1 hk hL m n)
  rw [Real.sqrt_mul (by positivity)] at h
  have hm := (expandingSobolevWeightSq_pos a k L hL m).le
  have hn := (expandingSobolevWeightSq_pos a k L hL n).le
  have hsum : Real.sqrt (expandingSobolevWeightSq a k L m + expandingSobolevWeightSq a k L n) ≤
      Real.sqrt (expandingSobolevWeightSq a k L m) +
        Real.sqrt (expandingSobolevWeightSq a k L n) := by
    have hms := Real.sq_sqrt hm
    have hns := Real.sq_sqrt hn
    have hss := Real.sq_sqrt (add_nonneg hm hn)
    have hmn := mul_nonneg (Real.sqrt_nonneg (expandingSobolevWeightSq a k L m))
      (Real.sqrt_nonneg (expandingSobolevWeightSq a k L n))
    nlinarith [Real.sqrt_nonneg (expandingSobolevWeightSq a k L m),
      Real.sqrt_nonneg (expandingSobolevWeightSq a k L n),
      Real.sqrt_nonneg (expandingSobolevWeightSq a k L m + expandingSobolevWeightSq a k L n)]
  unfold expandingSobolevWeight
  calc
    _ ≤ (2 * Real.pi) ^ 6 * (Real.sqrt (4 ^ k) *
      Real.sqrt (expandingSobolevWeightSq a k L m + expandingSobolevWeightSq a k L n)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ (2 * Real.pi) ^ 6 * (Real.sqrt (4 ^ k) *
      (Real.sqrt (expandingSobolevWeightSq a k L m) +
        Real.sqrt (expandingSobolevWeightSq a k L n))) := by gcongr
    _ = _ := by ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFourier
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact Y_L Fourier realization and uniform ℓ¹ embedding -/

open scoped ENNReal ComplexConjugate

namespace DefocusingNLS

/-- Physical Fourier coefficients for a vector whose ℓ² norm is the exact `Y_L` norm. -/
noncomputable def expandingFourierCoefficient (a k L : ℝ) (f : FourierL2)
    (n : frequencyLattice) : ℂ :=
  ((expandingSobolevWeight a k L n)⁻¹ : ℝ) * f n

theorem weight_mul_expandingFourierCoefficient (a k L : ℝ) (hL : 1 ≤ L)
    (f : FourierL2) (n : frequencyLattice) :
    (expandingSobolevWeight a k L n : ℂ) * expandingFourierCoefficient a k L f n = f n := by
  unfold expandingFourierCoefficient
  rw [← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (expandingSobolevWeight_pos a k L hL n).ne']
  simp

theorem expanding_observation_weight_sq (a k L : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    ‖(((expandingSobolevWeight a k L n)⁻¹ : ℝ) : ℂ)‖ ^ 2 =
      ((2 * Real.pi) ^ 12)⁻¹ * (expandingSobolevWeightSq a k L n)⁻¹ := by
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_inv,
    abs_of_pos (expandingSobolevWeight_pos a k L hL n), inv_pow,
    expandingSobolevWeight_sq a k L hL n, mul_inv_rev]
  ring

/-- Inverse weights form an ℓ² vector with a uniform norm as the torus expands. -/
noncomputable def expandingObservationVector (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) : FourierL2 :=
  ⟨fun n => ((expandingSobolevWeight a k L n)⁻¹ : ℝ), by
    apply memℓp_gen
    have hs := (summable_expandingSobolevWeight_inv a k L ha ha1 hk hL).1.mul_left
      (((2 * Real.pi) ^ 12)⁻¹)
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two,
      expanding_observation_weight_sq a k L hL] using hs⟩

noncomputable def expandingEmbeddingBound (a k : ℝ) : ℝ :=
  Real.sqrt (((2 * Real.pi) ^ 12)⁻¹ *
    (2 ^ 12 * (1 + 2 * (1 / (a / 6) + 1 / (k / 6 - 1))) ^ 12))

theorem expandingObservationVector_norm_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    ‖expandingObservationVector a k L ha ha1 hk hL‖ ≤ expandingEmbeddingBound a k := by
  have he := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
    (expandingObservationVector a k L ha ha1 hk hL)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
  have he' : ‖expandingObservationVector a k L ha ha1 hk hL‖ ^ 2 =
      ((2 * Real.pi) ^ 12)⁻¹ * ∑' n : frequencyLattice,
        (expandingSobolevWeightSq a k L n)⁻¹ := by
    rw [he, ← tsum_mul_left]
    apply tsum_congr
    intro n
    exact expanding_observation_weight_sq a k L hL n
  have hb := mul_le_mul_of_nonneg_left
    (summable_expandingSobolevWeight_inv a k L ha ha1 hk hL).2
    (show 0 ≤ ((2 * Real.pi) ^ 12)⁻¹ by positivity)
  rw [← he'] at hb
  have hC : 0 ≤ ((2 * Real.pi) ^ 12)⁻¹ *
      (2 ^ 12 * (1 + 2 * (1 / (a / 6) + 1 / (k / 6 - 1))) ^ 12) := by positivity
  unfold expandingEmbeddingBound
  nlinarith [Real.sq_sqrt hC, Real.sqrt_nonneg (((2 * Real.pi) ^ 12)⁻¹ *
    (2 ^ 12 * (1 + 2 * (1 / (a / 6) + 1 / (k / 6 - 1))) ^ 12)),
    norm_nonneg (expandingObservationVector a k L ha ha1 hk hL)]

theorem hasSum_expandingFourierCoefficient (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    HasSum (expandingFourierCoefficient a k L f)
      (inner ℂ (expandingObservationVector a k L ha ha1 hk hL) f) := by
  change HasSum (fun n => expandingFourierCoefficient a k L f n) _
  have h := lp.hasSum_inner (𝕜 := ℂ) (expandingObservationVector a k L ha ha1 hk hL) f
  simpa [expandingObservationVector, expandingFourierCoefficient, RCLike.inner_apply', mul_comm] using h

theorem summable_norm_expandingFourierCoefficient (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    Summable (fun n => ‖expandingFourierCoefficient a k L f n‖) :=
  (hasSum_expandingFourierCoefficient a k L ha ha1 hk hL f).summable.norm

theorem expandingFourierCoefficient_absolute (a k L : ℝ) (hL : 1 ≤ L)
    (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (fourierAbsolute f) n =
      (‖expandingFourierCoefficient a k L f n‖ : ℂ) := by
  simp only [expandingFourierCoefficient, fourierAbsolute_apply, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_inv, abs_of_pos (expandingSobolevWeight_pos a k L hL n),
    Complex.ofReal_mul]

/-- The ℓ¹ Fourier embedding constant is independent of the expanding scale. -/
theorem tsum_norm_expandingFourierCoefficient_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    (∑' n, ‖expandingFourierCoefficient a k L f n‖) ≤ expandingEmbeddingBound a k * ‖f‖ := by
  have h := hasSum_expandingFourierCoefficient a k L ha ha1 hk hL (fourierAbsolute f)
  change HasSum (fun n => expandingFourierCoefficient a k L (fourierAbsolute f) n) _ at h
  simp_rw [expandingFourierCoefficient_absolute a k L hL] at h
  have hs := (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f).hasSum.mapL
    Complex.ofRealCLM
  have hs' : HasSum (fun n => (‖expandingFourierCoefficient a k L f n‖ : ℂ))
      (Complex.ofReal (∑' n, ‖expandingFourierCoefficient a k L f n‖)) := by
    simpa only [Complex.ofRealCLM_apply] using hs
  have heq := h.unique hs'
  have hb := norm_inner_le_norm (𝕜 := ℂ)
    (expandingObservationVector a k L ha ha1 hk hL) (fourierAbsolute f)
  rw [heq, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (tsum_nonneg (fun n => norm_nonneg _)), fourierAbsolute_norm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right
    (expandingObservationVector_norm_le a k L ha ha1 hk hL) (norm_nonneg f))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingConvolution
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Multiplication with the exact expanding-torus Fourier weight

The constants below are independent of the expanding radius `L`.
-/

open scoped ENNReal

namespace DefocusingNLS

theorem weight_mul_norm_expandingFourierCoefficient (a k L : ℝ) (hL : 1 ≤ L) (f : FourierL2)
    (n : frequencyLattice) :
    expandingSobolevWeight a k L n * ‖expandingFourierCoefficient a k L f n‖ = ‖f n‖ := by
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (expandingSobolevWeight_pos a k L hL n)] using
      congrArg norm (weight_mul_expandingFourierCoefficient a k L hL f n)

theorem norm_expandingFourierCoefficient_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (n : frequencyLattice) :
    ‖expandingFourierCoefficient a k L f n‖ ≤ expandingEmbeddingBound a k * ‖f‖ := by
  have hs := summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f
  have hn := hs.sum_le_tsum {n} (fun j _ => norm_nonneg (expandingFourierCoefficient a k L f j))
  have hn' : ‖expandingFourierCoefficient a k L f n‖ ≤
      ∑' j, ‖expandingFourierCoefficient a k L f j‖ := by simpa using hn
  exact hn'.trans
    (tsum_norm_expandingFourierCoefficient_le a k L ha ha1 hk hL f)

/-- The physical coefficients of the product are the discrete convolution. -/
noncomputable def expandingProductCoefficient (a k L : ℝ) (f g : FourierL2)
    (n : frequencyLattice) : ℂ :=
  ∑' m, expandingFourierCoefficient a k L f m * expandingFourierCoefficient a k L g (n - m)

theorem summable_norm_expandingProductTerms (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2)
    (n : frequencyLattice) :
    Summable (fun m => ‖expandingFourierCoefficient a k L f m‖ *
      ‖expandingFourierCoefficient a k L g (n - m)‖) := by
  apply Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun m => mul_le_mul_of_nonneg_left (norm_expandingFourierCoefficient_le a k L ha ha1 hk hL g _)
      (norm_nonneg _))
  exact (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f).mul_right (expandingEmbeddingBound a k * ‖g‖)

/-- The two unweighted Young convolutions which dominate the weighted product. -/
noncomputable def expandingProductMajorant (a k L : ℝ) (f g : FourierL2) : FourierL2 :=
  Complex.ofReal (Real.sqrt ((4 : ℝ) ^ k)) •
    (fourierConvolution (fun m => (‖expandingFourierCoefficient a k L f m‖ : ℂ)) (fourierAbsolute g) +
      fourierConvolution (fun m => (‖expandingFourierCoefficient a k L g m‖ : ℂ)) (fourierAbsolute f))

theorem expandingProductMajorant_norm_apply (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2)
    (n : frequencyLattice) :
    ‖expandingProductMajorant a k L f g n‖ = Real.sqrt (4 ^ k) *
      ((∑' m, ‖expandingFourierCoefficient a k L f m‖ * ‖g (n - m)‖) +
        ∑' m, ‖expandingFourierCoefficient a k L g m‖ * ‖f (n - m)‖) := by
  simp only [expandingProductMajorant, lp.coeFn_smul, Pi.smul_apply, lp.coeFn_add,
    Pi.add_apply, smul_eq_mul]
  rw [absolute_convolution_apply _ (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f),
    absolute_convolution_apply _ (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL g),
    ← Complex.ofReal_add, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs]
  apply abs_of_nonneg
  exact mul_nonneg (Real.sqrt_nonneg _)
    (add_nonneg (tsum_nonneg (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _)))
      (tsum_nonneg (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))))

lemma expanding_weighted_product_term_bound (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2)
    (n m : frequencyLattice) :
    expandingSobolevWeight a k L n *
        (‖expandingFourierCoefficient a k L f m‖ * ‖expandingFourierCoefficient a k L g (n - m)‖) ≤
      Real.sqrt (4 ^ k) * (‖f m‖ * ‖expandingFourierCoefficient a k L g (n - m)‖ +
        ‖expandingFourierCoefficient a k L f m‖ * ‖g (n - m)‖) := by
  have hw := expandingSobolevWeight_add_le a k L ha ha1 hk hL m (n - m)
  have hn : m + (n - m) = n := by abel
  rw [hn] at hw
  calc
    _ ≤ (Real.sqrt (4 ^ k) * (expandingSobolevWeight a k L m + expandingSobolevWeight a k L (n - m))) *
        (‖expandingFourierCoefficient a k L f m‖ * ‖expandingFourierCoefficient a k L g (n - m)‖) :=
      mul_le_mul_of_nonneg_right hw (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = _ := by
      rw [← weight_mul_norm_expandingFourierCoefficient a k L hL f m,
        ← weight_mul_norm_expandingFourierCoefficient a k L hL g (n - m)]
      ring

/-- The weighted convolution is bounded pointwise by an ℓ² vector. -/
theorem weighted_expandingProduct_le_majorant (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2)
    (n : frequencyLattice) :
    ‖(expandingSobolevWeight a k L n : ℂ) * expandingProductCoefficient a k L f g n‖ ≤
      ‖expandingProductMajorant a k L f g n‖ := by
  let A := fun m : frequencyLattice => ‖f m‖ * ‖expandingFourierCoefficient a k L g (n - m)‖
  let B := fun m : frequencyLattice => ‖expandingFourierCoefficient a k L f m‖ * ‖g (n - m)‖
  have hA : Summable A := by
    apply Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun m => mul_le_mul_of_nonneg_right
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) f m) (norm_nonneg _))
    exact ((Equiv.subLeft n).summable_iff.mpr
      (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL g)).mul_left ‖f‖
  have hB : Summable B := by
    apply Summable.of_nonneg_of_le (fun m => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (fun m => mul_le_mul_of_nonneg_left
        (lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) g (n - m)) (norm_nonneg _))
    exact (summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f).mul_right ‖g‖
  have hp := summable_norm_expandingProductTerms a k L ha ha1 hk hL f g n
  have hswap : (∑' m, A m) =
      ∑' m, ‖expandingFourierCoefficient a k L g m‖ * ‖f (n - m)‖ := by
    rw [← (Equiv.subLeft n).tsum_eq A]
    simp only [A, Equiv.subLeft_apply, sub_sub_cancel, mul_comm]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (expandingSobolevWeight_pos a k L hL n), expandingProductMajorant_norm_apply a k L ha ha1 hk hL]
  calc
    _ ≤ expandingSobolevWeight a k L n *
        ∑' m, ‖expandingFourierCoefficient a k L f m‖ * ‖expandingFourierCoefficient a k L g (n - m)‖ := by
      apply mul_le_mul_of_nonneg_left _ (expandingSobolevWeight_pos a k L hL n).le
      simpa only [expandingProductCoefficient, norm_mul] using
        (norm_tsum_le_tsum_norm
          (f := fun m => expandingFourierCoefficient a k L f m * expandingFourierCoefficient a k L g (n - m))
          (by simpa only [norm_mul] using hp))
    _ = ∑' m, expandingSobolevWeight a k L n *
        (‖expandingFourierCoefficient a k L f m‖ * ‖expandingFourierCoefficient a k L g (n - m)‖) :=
      by rw [tsum_mul_left]
    _ ≤ ∑' m, Real.sqrt (4 ^ k) * (A m + B m) :=
      (hp.mul_left _).tsum_le_tsum (fun m => expanding_weighted_product_term_bound a k L ha ha1 hk hL f g n m)
        ((hA.add hB).mul_left _)
    _ = _ := by rw [tsum_mul_left, hA.tsum_add hB, hswap]; ring

/-- Multiplication closes with the exact expanding-torus Fourier weight. -/
noncomputable def expandingProduct (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) : FourierL2 :=
  ⟨fun n => (expandingSobolevWeight a k L n : ℂ) * expandingProductCoefficient a k L f g n,
    (lp.memℓp (expandingProductMajorant a k L f g)).mono'
      (weighted_expandingProduct_le_majorant a k L ha ha1 hk hL f g)⟩

theorem expandingProduct_coefficient (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2)
    (n : frequencyLattice) :
    expandingFourierCoefficient a k L (expandingProduct a k L ha ha1 hk hL f g) n =
      expandingProductCoefficient a k L f g n := by
  apply mul_left_cancel₀ (show (expandingSobolevWeight a k L n : ℂ) ≠ 0 from
    Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k L hL n).ne')
  exact weight_mul_expandingFourierCoefficient a k L hL (expandingProduct a k L ha ha1 hk hL f g) n

/-- A quantitative norm bound for the two-Young-convolution majorant. -/
theorem expandingProductMajorant_norm_le (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) :
    ‖expandingProductMajorant a k L f g‖ ≤
      2 * Real.sqrt (4 ^ k) * expandingEmbeddingBound a k * ‖f‖ * ‖g‖ := by
  have hf := summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f
  have hg := summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL g
  have hcf := fourierConvolution_norm_le (fun m => (‖expandingFourierCoefficient a k L f m‖ : ℂ))
    (by simpa using hf) (fourierAbsolute g)
  have hcg := fourierConvolution_norm_le (fun m => (‖expandingFourierCoefficient a k L g m‖ : ℂ))
    (by simpa using hg) (fourierAbsolute f)
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_norm, fourierAbsolute_norm] at hcf hcg
  have hC : 0 ≤ Real.sqrt ((4 : ℝ) ^ k) := Real.sqrt_nonneg _
  calc
    _ = Real.sqrt (4 ^ k) * ‖fourierConvolution
        (fun m => (‖expandingFourierCoefficient a k L f m‖ : ℂ)) (fourierAbsolute g) +
        fourierConvolution (fun m => (‖expandingFourierCoefficient a k L g m‖ : ℂ))
          (fourierAbsolute f)‖ := by
      rw [expandingProductMajorant, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hC]
    _ ≤ Real.sqrt (4 ^ k) *
        (‖fourierConvolution (fun m => (‖expandingFourierCoefficient a k L f m‖ : ℂ))
          (fourierAbsolute g)‖ +
        ‖fourierConvolution (fun m => (‖expandingFourierCoefficient a k L g m‖ : ℂ))
          (fourierAbsolute f)‖) := mul_le_mul_of_nonneg_left (norm_add_le _ _) hC
    _ ≤ Real.sqrt (4 ^ k) * ((∑' m, ‖expandingFourierCoefficient a k L f m‖) * ‖g‖ +
        (∑' m, ‖expandingFourierCoefficient a k L g m‖) * ‖f‖) :=
      mul_le_mul_of_nonneg_left (add_le_add hcf hcg) hC
    _ ≤ Real.sqrt (4 ^ k) * ((expandingEmbeddingBound a k * ‖f‖) * ‖g‖ +
        (expandingEmbeddingBound a k * ‖g‖) * ‖f‖) := by
      gcongr
      · exact tsum_norm_expandingFourierCoefficient_le a k L ha ha1 hk hL f
      · exact tsum_norm_expandingFourierCoefficient_le a k L ha ha1 hk hL g
    _ = _ := by ring

/-- The `Y_L` multiplication constant is independent of `L ≥ 1`. -/
theorem expandingProduct_norm_le (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) :
    ‖expandingProduct a k L ha ha1 hk hL f g‖ ≤
      2 * Real.sqrt (4 ^ k) * expandingEmbeddingBound a k * ‖f‖ * ‖g‖ := by
  exact (lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
    (weighted_expandingProduct_le_majorant a k L ha ha1 hk hL f g)).trans
      (expandingProductMajorant_norm_le a k L ha ha1 hk hL f g)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingTorus
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform point observation for the expanding-torus norm

Torus coordinates are normalized by the expanding scale. The coefficient norm
is exactly the volume-weighted `Y_L` norm, with no change of Fourier weight.
-/

open Filter Topology

namespace DefocusingNLS

noncomputable def expandingTorusTerm (a k L : ℝ) (f : FourierL2)
    (n : frequencyLattice) : C(SchrodingerTorus, ℂ) :=
  expandingFourierCoefficient a k L f n • torusCharacter n

theorem summable_expandingTorusTerm (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    Summable (expandingTorusTerm a k L f) := by
  apply Summable.of_norm
  simpa [expandingTorusTerm, norm_smul] using
    summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f

noncomputable def expandingTorusFunction (a k L : ℝ) (f : FourierL2) :
    C(SchrodingerTorus, ℂ) := ∑' n, expandingTorusTerm a k L f n

theorem expandingTorusFunction_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (f : FourierL2) (x : SchrodingerTorus) :
    expandingTorusFunction a k L f x =
      ∑' n, expandingFourierCoefficient a k L f n * torusCharacter n x := by
  have h := (summable_expandingTorusTerm a k L ha ha1 hk hL f).hasSum.mapL
    (ContinuousMap.evalCLM (R := ℂ) x)
  have h' : HasSum (fun n => expandingFourierCoefficient a k L f n * torusCharacter n x)
      (expandingTorusFunction a k L f x) := by
    simpa [expandingTorusTerm, expandingTorusFunction, smul_eq_mul] using h
  exact h'.tsum_eq.symm

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMultiplication
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The uniform expanding-torus algebra -/

namespace DefocusingNLS

lemma expandingFourierCoefficient_add (a k L : ℝ) (f g : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (f + g) n =
      expandingFourierCoefficient a k L f n + expandingFourierCoefficient a k L g n := by
  simp only [expandingFourierCoefficient, lp.coeFn_add, Pi.add_apply, mul_add]

lemma expandingFourierCoefficient_smul (a k L : ℝ) (c : ℂ) (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k L (c • f) n = c * expandingFourierCoefficient a k L f n := by
  simp only [expandingFourierCoefficient, lp.coeFn_smul, Pi.smul_apply, Algebra.smul_def]
  simp only [Algebra.algebraMap_self, RingHom.id_apply]
  ring

lemma summable_expandingProductTerms (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2)
    (n : frequencyLattice) : Summable (fun m =>
      expandingFourierCoefficient a k L f m * expandingFourierCoefficient a k L g (n - m)) := by
  apply Summable.of_norm
  simpa only [norm_mul] using summable_norm_expandingProductTerms a k L ha ha1 hk hL f g n

theorem expandingProduct_comm (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) :
    expandingProduct a k L ha ha1 hk hL f g = expandingProduct a k L ha ha1 hk hL g f := by
  ext n
  change (expandingSobolevWeight a k L n : ℂ) * expandingProductCoefficient a k L f g n =
    (expandingSobolevWeight a k L n : ℂ) * expandingProductCoefficient a k L g f n
  congr 1
  unfold expandingProductCoefficient
  rw [← (Equiv.subLeft n).tsum_eq (fun m =>
    expandingFourierCoefficient a k L f m * expandingFourierCoefficient a k L g (n - m))]
  simp only [Equiv.subLeft_apply, sub_sub_cancel, mul_comm]

theorem expandingProduct_add_left (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g h : FourierL2) :
    expandingProduct a k L ha ha1 hk hL (f + g) h = expandingProduct a k L ha ha1 hk hL f h + expandingProduct a k L ha ha1 hk hL g h := by
  ext n
  change (expandingSobolevWeight a k L n : ℂ) * expandingProductCoefficient a k L (f + g) h n =
    (expandingSobolevWeight a k L n : ℂ) * expandingProductCoefficient a k L f h n +
      (expandingSobolevWeight a k L n : ℂ) * expandingProductCoefficient a k L g h n
  unfold expandingProductCoefficient
  simp only [expandingFourierCoefficient_add, add_mul]
  rw [(summable_expandingProductTerms a k L ha ha1 hk hL f h n).tsum_add
    (summable_expandingProductTerms a k L ha ha1 hk hL g h n)]
  ring

theorem expandingProduct_smul_left (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (c : ℂ) (f g : FourierL2) :
    expandingProduct a k L ha ha1 hk hL (c • f) g = c • expandingProduct a k L ha ha1 hk hL f g := by
  ext n
  change (expandingSobolevWeight a k L n : ℂ) * expandingProductCoefficient a k L (c • f) g n =
    c * ((expandingSobolevWeight a k L n : ℂ) * expandingProductCoefficient a k L f g n)
  unfold expandingProductCoefficient
  simp only [expandingFourierCoefficient_smul, mul_assoc, tsum_mul_left]
  ring

theorem expandingProduct_add_right (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g h : FourierL2) :
    expandingProduct a k L ha ha1 hk hL f (g + h) = expandingProduct a k L ha ha1 hk hL f g + expandingProduct a k L ha ha1 hk hL f h := by
  rw [expandingProduct_comm a k L ha ha1 hk hL f (g + h), expandingProduct_add_left,
    expandingProduct_comm a k L ha ha1 hk hL g f, expandingProduct_comm a k L ha ha1 hk hL h f]

theorem expandingProduct_smul_right (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (c : ℂ) (f g : FourierL2) :
    expandingProduct a k L ha ha1 hk hL f (c • g) = c • expandingProduct a k L ha ha1 hk hL f g := by
  rw [expandingProduct_comm a k L ha ha1 hk hL f (c • g), expandingProduct_smul_left, expandingProduct_comm a k L ha ha1 hk hL g f]

/-- The exact `Y_L` product is continuous bilinear, with norm bounded independently of `L`. -/
noncomputable def expandingBilinearProduct (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    FourierL2 →L[ℂ] FourierL2 →L[ℂ] FourierL2 :=
  (LinearMap.mk₂ ℂ (expandingProduct a k L ha ha1 hk hL)
    (expandingProduct_add_left a k L ha ha1 hk hL) (expandingProduct_smul_left a k L ha ha1 hk hL)
    (expandingProduct_add_right a k L ha ha1 hk hL) (expandingProduct_smul_right a k L ha ha1 hk hL)).mkContinuous₂
      (2 * Real.sqrt (4 ^ k) * expandingEmbeddingBound a k) (expandingProduct_norm_le a k L ha ha1 hk hL)

@[simp] theorem expandingBilinearProduct_apply (a k L : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) :
    expandingBilinearProduct a k L ha ha1 hk hL f g = expandingProduct a k L ha ha1 hk hL f g := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonlinearity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual odd-power map on the expanding-torus norm -/

open scoped ComplexConjugate

namespace DefocusingNLS

theorem expandingFourierCoefficient_conjugate (a k L : ℝ) (f : FourierL2)
    (n : frequencyLattice) :
    expandingFourierCoefficient a k L (fourierConjugate f) n =
      conj (expandingFourierCoefficient a k L f (-n)) := by
  have hw : expandingSobolevWeight a k L (-n) = expandingSobolevWeight a k L n := by
    simp [expandingSobolevWeight, expandingSobolevWeightSq]
  simp only [expandingFourierCoefficient, fourierConjugate_apply, map_mul,
    Complex.conj_ofReal, hw]

noncomputable def expandingRealBilinearProduct (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    FourierL2 →L[ℝ] FourierL2 →L[ℝ] FourierL2 :=
  (expandingBilinearProduct a k L ha ha1 hk hL).bilinearRestrictScalars ℝ

@[simp] theorem expandingRealBilinearProduct_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) :
    expandingRealBilinearProduct a k L ha ha1 hk hL f g =
      expandingProduct a k L ha ha1 hk hL f g := rfl

noncomputable def expandingAlgebraBound (a k : ℝ) : ℝ :=
  2 * Real.sqrt (4 ^ k) * expandingEmbeddingBound a k

theorem expandingAlgebraBound_nonneg (a k : ℝ) : 0 ≤ expandingAlgebraBound a k := by
  unfold expandingAlgebraBound expandingEmbeddingBound
  positivity

theorem expandingRealBilinearProduct_norm_le (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    ‖expandingRealBilinearProduct a k L ha ha1 hk hL‖ ≤ expandingAlgebraBound a k := by
  apply ContinuousLinearMap.opNorm_le_bound₂ _ (expandingAlgebraBound_nonneg a k)
  intro f g
  exact expandingProduct_norm_le a k L ha ha1 hk hL f g

/-- The Fourier realization of the scalar polynomial `|u|^(2m) u`. -/
noncomputable def expandingOddPower (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) :
    ℕ → FourierL2 → FourierL2
  | 0, f => f
  | m + 1, f => expandingProduct a k L ha ha1 hk hL
      (expandingProduct a k L ha ha1 hk hL
        (expandingOddPower a k L ha ha1 hk hL m f) (fourierConjugate f)) f

/-- The expanding-torus nonlinearity is smooth as a real Banach-space map. -/
theorem contDiff_expandingOddPower (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) :
    ContDiff ℝ ⊤ (expandingOddPower a k L ha ha1 hk hL m) := by
  induction m with
  | zero => exact contDiff_id
  | succ m ih =>
    have hconj : ContDiff ℝ ⊤ (fourierConjugate : FourierL2 → FourierL2) :=
      sobolevConjugation.contDiff
    exact ((expandingRealBilinearProduct a k L ha ha1 hk hL).contDiff.comp
      (((expandingRealBilinearProduct a k L ha ha1 hk hL).contDiff.comp ih).clm_apply
        hconj)).clm_apply contDiff_id

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingScaleTransfer
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Canonical transfer between expanding-torus norms

The transfer keeps the physical Fourier coefficients in normalized coordinates
and has the exact growth bound `(M / L)^a` when `1 ≤ L ≤ M`.
-/

open scoped ENNReal

namespace DefocusingNLS

theorem expandingSobolevWeightSq_scale_le (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M) (n : frequencyLattice) :
    expandingSobolevWeightSq a k M n ≤
      (M / L) ^ (2 * a) * expandingSobolevWeightSq a k L n := by
  have hLp : 0 < L := by linarith
  have hMp : 0 < M := by linarith
  have hR : 1 ≤ M / L := (le_div_iff₀ hLp).mpr (by simpa using hLM)
  have hRpow : 1 ≤ (M / L) ^ (2 * a) := Real.one_le_rpow hR (by positivity)
  have hlo : M ^ (2 * a) = (M / L) ^ (2 * a) * L ^ (2 * a) := by
    rw [Real.div_rpow hMp.le hLp.le]
    exact (div_mul_cancel₀ _ (Real.rpow_pos_of_pos hLp _).ne').symm
  have hhi : M ^ (12 - 2 * k) ≤ L ^ (12 - 2 * k) :=
    Real.rpow_le_rpow_of_nonpos hLp hLM (by linarith)
  unfold expandingSobolevWeightSq
  rw [hlo, mul_add]
  apply add_le_add
  · exact le_of_eq (mul_assoc _ _ _)
  · calc
      _ ≤ L ^ (12 - 2 * k) * ‖n‖ ^ (2 * k) :=
        mul_le_mul_of_nonneg_right hhi (by positivity)
      _ ≤ (M / L) ^ (2 * a) * (L ^ (12 - 2 * k) * ‖n‖ ^ (2 * k)) :=
        le_mul_of_one_le_left (by positivity) hRpow

theorem expandingSobolevWeight_scale_le (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M) (n : frequencyLattice) :
    expandingSobolevWeight a k M n ≤ (M / L) ^ a * expandingSobolevWeight a k L n := by
  have hLp : 0 < L := by linarith
  have hMp : 0 < M := by linarith
  have hQp : 0 < M / L := div_pos hMp hLp
  have hQ : ((M / L) ^ a) ^ 2 = (M / L) ^ (2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQp.le]
    congr 1
    ring
  have h := Real.sqrt_le_sqrt (expandingSobolevWeightSq_scale_le a k L M ha hk hL hLM n)
  rw [← hQ, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.rpow_nonneg hQp.le _)] at h
  unfold expandingSobolevWeight
  calc
    _ ≤ (2 * Real.pi) ^ 6 * ((M / L) ^ a * Real.sqrt (expandingSobolevWeightSq a k L n)) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

noncomputable def expandingScaleRatio (a k L M : ℝ) (n : frequencyLattice) : ℝ :=
  expandingSobolevWeight a k M n / expandingSobolevWeight a k L n

theorem expandingScaleRatio_nonneg (a k L M : ℝ)
    (hL : 1 ≤ L) (hLM : L ≤ M) (n : frequencyLattice) :
    0 ≤ expandingScaleRatio a k L M n :=
  (div_pos (expandingSobolevWeight_pos a k M (hL.trans hLM) n)
    (expandingSobolevWeight_pos a k L hL n)).le

theorem expandingScaleRatio_le (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M) (n : frequencyLattice) :
    expandingScaleRatio a k L M n ≤ (M / L) ^ a := by
  apply (div_le_iff₀ (expandingSobolevWeight_pos a k L hL n)).mpr
  exact expandingSobolevWeight_scale_le a k L M ha hk hL hLM n

noncomputable def expandingTransferVector (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M) (f : FourierL2) : FourierL2 :=
  ⟨fun n => (expandingScaleRatio a k L M n : ℂ) * f n, by
    apply (lp.memℓp (((M / L) ^ a : ℝ) • f)).mono'
    intro n
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, norm_mul,
      Complex.norm_real, abs_of_nonneg (expandingScaleRatio_nonneg a k L M hL hLM n)]
    exact mul_le_mul_of_nonneg_right ((expandingScaleRatio_le a k L M ha hk hL hLM n).trans
      (le_abs_self _))
      (norm_nonneg _)⟩

@[simp] theorem expandingTransferVector_apply (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M)
    (f : FourierL2) (n : frequencyLattice) :
    expandingTransferVector a k L M ha hk hL hLM f n =
      (expandingScaleRatio a k L M n : ℂ) * f n := rfl

theorem expandingTransferVector_norm_le (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M) (f : FourierL2) :
    ‖expandingTransferVector a k L M ha hk hL hLM f‖ ≤ (M / L) ^ a * ‖f‖ := by
  calc
    _ ≤ ‖((M / L) ^ a : ℝ) • f‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      simp only [expandingTransferVector_apply, lp.coeFn_smul, Pi.smul_apply,
        norm_smul, Real.norm_eq_abs, norm_mul, Complex.norm_real,
        abs_of_nonneg (expandingScaleRatio_nonneg a k L M hL hLM n)]
      exact mul_le_mul_of_nonneg_right ((expandingScaleRatio_le a k L M ha hk hL hLM n).trans
      (le_abs_self _))
        (norm_nonneg _)
    _ = _ := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) a)]

/-- Continuous complex-linear transfer with the physical coefficients fixed. -/
noncomputable def expandingScaleTransfer (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M) : FourierL2 →L[ℂ] FourierL2 :=
  LinearMap.mkContinuous
    { toFun := expandingTransferVector a k L M ha hk hL hLM
      map_add' := by
        intro f g
        ext n
        simp only [expandingTransferVector_apply, lp.coeFn_add, Pi.add_apply, mul_add]
      map_smul' := by
        intro c f
        ext n
        simp only [expandingTransferVector_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
    ((M / L) ^ a) (expandingTransferVector_norm_le a k L M ha hk hL hLM)

theorem expandingScaleTransfer_coefficient (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hLM : L ≤ M)
    (f : FourierL2) (n : frequencyLattice) :
    expandingFourierCoefficient a k M (expandingScaleTransfer a k L M ha hk hL hLM f) n =
      expandingFourierCoefficient a k L f n := by
  change (((expandingSobolevWeight a k M n)⁻¹ : ℝ) : ℂ) *
      ((expandingScaleRatio a k L M n : ℂ) * f n) = _
  unfold expandingScaleRatio expandingFourierCoefficient
  rw [Complex.ofReal_div, Complex.ofReal_inv, Complex.ofReal_inv]
  have hM : (expandingSobolevWeight a k M n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k M (hL.trans hLM) n).ne'
  have hLn : (expandingSobolevWeight a k L n : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k L hL n).ne'
  field_simp [hM, hLn]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFreeStep
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact free step on expanding tori

This is the normalized-coordinate form of manuscript (lin:free-flow),
including the amplitude and the change from `Y_L` to `Y_(L exp(s/2))`.
-/

namespace DefocusingNLS

noncomputable def expandingRadius (L s : ℝ) : ℝ := L * Real.exp (s / 2)

theorem expandingRadius_ge (L s : ℝ) (hL : 1 ≤ L) (hs : 0 ≤ s) :
    L ≤ expandingRadius L s := by
  have he : 1 ≤ Real.exp (s / 2) := Real.one_le_exp_iff.mpr (by linarith)
  exact le_mul_of_one_le_right (by linarith) he

noncomputable def expandingFreeTime (L s : ℝ) : ℝ :=
  L ^ (-2 : ℝ) * (1 - Real.exp (-s))

noncomputable def expandingFreeAmplitude (a b s : ℝ) : ℂ :=
  Complex.exp (((-a * s : ℝ) : ℂ) + Complex.I * ((b * s : ℝ) : ℂ))

@[simp] theorem expandingFreeAmplitude_norm (a b s : ℝ) :
    ‖expandingFreeAmplitude a b s‖ = Real.exp (-a * s) := by
  simp [expandingFreeAmplitude, Complex.norm_exp]

/-- The free moving-scale operator, including the scalar similarity factor. -/
noncomputable def expandingFreeStep (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) :
    FourierL2 →L[ℂ] FourierL2 :=
  expandingFreeAmplitude a b s •
    (expandingScaleTransfer a k L (expandingRadius L s) ha hk hL
      (expandingRadius_ge L s hL hs)).comp
        (schrodingerFlow (expandingFreeTime L s)).toContinuousLinearMap

theorem expandingFreeStep_apply (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (f : FourierL2) :
    expandingFreeStep a b k L s ha hk hL hs f =
      expandingFreeAmplitude a b s •
        expandingScaleTransfer a k L (expandingRadius L s) ha hk hL
          (expandingRadius_ge L s hL hs) (schrodingerFlow (expandingFreeTime L s) f) := rfl

/-- The exact cancellation of the amplitude against the changing Sobolev weight. -/
theorem expandingFreeStep_factor (a L s : ℝ) (hL : 1 ≤ L) :
    Real.exp (-a * s) * (expandingRadius L s / L) ^ a = Real.exp (-a * s / 2) := by
  have hLn : L ≠ 0 := by linarith
  have hR : expandingRadius L s / L = Real.exp (s / 2) := by
    unfold expandingRadius
    field_simp
  rw [hR, ← Real.exp_mul, ← Real.exp_add]
  congr 1
  ring

/-- The free step decays in the exact `Y_L` norms, uniformly in the starting scale. -/
theorem expandingFreeStep_norm_bound (a b k L s : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hs : 0 ≤ s) (f : FourierL2) :
    ‖expandingFreeStep a b k L s ha hk hL hs f‖ ≤ Real.exp (-a * s / 2) * ‖f‖ := by
  rw [expandingFreeStep_apply, norm_smul, expandingFreeAmplitude_norm]
  calc
    _ ≤ Real.exp (-a * s) *
        ((expandingRadius L s / L) ^ a * ‖schrodingerFlow (expandingFreeTime L s) f‖) :=
      mul_le_mul_of_nonneg_left
        (expandingTransferVector_norm_le a k L (expandingRadius L s) ha hk hL
          (expandingRadius_ge L s hL hs) _) (Real.exp_pos _).le
    _ = _ := by rw [(schrodingerFlow (expandingFreeTime L s)).norm_map,
      ← mul_assoc, expandingFreeStep_factor a L s hL]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFreeContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Strong continuity of the moving-scale free propagator

Continuity is joint in the positive starting scale, forward time, and input.
No operator-norm continuity of Schrödinger evolution is asserted.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

abbrev ExpandingFreeParameters := {L : ℝ // 1 ≤ L} × NNReal

noncomputable def expandingFreeFamily (a b k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (p : ExpandingFreeParameters) : FourierL2 →L[ℂ] FourierL2 :=
  expandingFreeStep a b k p.1.1 p.2 ha hk p.1.2 p.2.2

theorem expandingFreeFamily_apply_coordinate (a b k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (p : ExpandingFreeParameters) (f : FourierL2) (n : frequencyLattice) :
    expandingFreeFamily a b k ha hk p f n =
      expandingFreeAmplitude a b p.2 *
        (expandingScaleRatio a k p.1.1 (expandingRadius p.1.1 p.2) n : ℂ) *
          schrodingerMultiplier (expandingFreeTime p.1.1 p.2) n * f n := by
  unfold expandingFreeFamily
  change expandingFreeAmplitude a b p.2 *
      ((expandingScaleRatio a k p.1.1 (expandingRadius p.1.1 p.2) n : ℂ) *
        (schrodingerMultiplier (expandingFreeTime p.1.1 p.2) n * f n)) = _
  ring

theorem continuous_weight_on_positive (a k : ℝ) (n : frequencyLattice) :
    Continuous (fun L : {L : ℝ // 0 < L} => expandingSobolevWeight a k L.1 n) := by
  have hlow : Continuous (fun L : {L : ℝ // 0 < L} => L.1 ^ (2 * a)) :=
    continuous_subtype_val.rpow_const (fun L => Or.inl L.2.ne')
  have hhigh : Continuous (fun L : {L : ℝ // 0 < L} => L.1 ^ (12 - 2 * k)) :=
    continuous_subtype_val.rpow_const (fun L => Or.inl L.2.ne')
  unfold expandingSobolevWeight expandingSobolevWeightSq
  exact continuous_const.mul (Real.continuous_sqrt.comp
    ((hlow.mul continuous_const).add (hhigh.mul continuous_const)))

theorem continuous_family_coordinate (a b k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (f : FourierL2) (n : frequencyLattice) :
    Continuous (fun p : ExpandingFreeParameters => expandingFreeFamily a b k ha hk p f n) := by
  have hL : Continuous (fun p : ExpandingFreeParameters => p.1.1) :=
    continuous_subtype_val.comp continuous_fst
  have hs : Continuous (fun p : ExpandingFreeParameters => (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hR : Continuous (fun p : ExpandingFreeParameters => expandingRadius p.1.1 p.2) := by
    unfold expandingRadius
    exact hL.mul (Real.continuous_exp.comp (hs.div_const 2))
  have hLp (p : ExpandingFreeParameters) : 0 < p.1.1 := lt_of_lt_of_le zero_lt_one p.1.2
  have hRp (p : ExpandingFreeParameters) : 0 < expandingRadius p.1.1 p.2 :=
    mul_pos (hLp p) (Real.exp_pos _)
  have hwL : Continuous (fun p : ExpandingFreeParameters => expandingSobolevWeight a k p.1.1 n) :=
    (continuous_weight_on_positive a k n).comp (hL.subtype_mk hLp)
  have hwR : Continuous (fun p : ExpandingFreeParameters =>
      expandingSobolevWeight a k (expandingRadius p.1.1 p.2) n) :=
    (continuous_weight_on_positive a k n).comp (hR.subtype_mk hRp)
  have hratio : Continuous (fun p : ExpandingFreeParameters =>
      expandingScaleRatio a k p.1.1 (expandingRadius p.1.1 p.2) n) :=
    hwR.div hwL (fun p => (expandingSobolevWeight_pos a k p.1.1 p.1.2 n).ne')
  have hamp : Continuous (fun p : ExpandingFreeParameters => expandingFreeAmplitude a b p.2) := by
    unfold expandingFreeAmplitude
    fun_prop
  have htime : Continuous (fun p : ExpandingFreeParameters => expandingFreeTime p.1.1 p.2) := by
    unfold expandingFreeTime
    exact (hL.rpow_const (fun p => Or.inl (hLp p).ne')).mul
      (continuous_const.sub (Real.continuous_exp.comp hs.neg))
  simp only [expandingFreeFamily_apply_coordinate]
  exact (((hamp.mul (Complex.continuous_ofReal.comp hratio)).mul
    ((continuous_schrodingerMultiplier n).comp htime)).mul continuous_const)

theorem family_coordinate_bound (a b k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (p : ExpandingFreeParameters) (f : FourierL2) (n : frequencyLattice)
    (T : ℝ) (hsT : (p.2 : ℝ) ≤ T) :
    ‖expandingFreeFamily a b k ha hk p f n‖ ≤ Real.exp (a * T / 2) * ‖f n‖ := by
  have hratio := expandingScaleRatio_le a k p.1.1 (expandingRadius p.1.1 p.2)
    ha hk p.1.2 (expandingRadius_ge p.1.1 p.2 p.1.2 p.2.2) n
  have hR : expandingRadius p.1.1 p.2 / p.1.1 = Real.exp ((p.2 : ℝ) / 2) := by
    unfold expandingRadius
    field_simp [(lt_of_lt_of_le zero_lt_one p.1.2).ne']
  rw [hR, ← Real.exp_mul] at hratio
  have hamp : Real.exp (-a * (p.2 : ℝ)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [p.2.2])
  rw [expandingFreeFamily_apply_coordinate, norm_mul, norm_mul, norm_mul,
    expandingFreeAmplitude_norm, schrodingerMultiplier_norm, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (expandingScaleRatio_nonneg a k p.1.1
      (expandingRadius p.1.1 p.2) p.1.2 (expandingRadius_ge _ _ p.1.2 p.2.2) n)]
  calc
    _ ≤ 1 * Real.exp ((p.2 : ℝ) / 2 * a) * ‖f n‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul hamp hratio (expandingScaleRatio_nonneg a k p.1.1
          (expandingRadius p.1.1 p.2) p.1.2 (expandingRadius_ge _ _ p.1.2 p.2.2) n)
          (by norm_num)) (norm_nonneg _)
    _ ≤ Real.exp (a * T / 2) * ‖f n‖ := by
      simp only [one_mul]
      gcongr
      nlinarith

/-- Each fixed input has a strongly continuous free orbit, jointly in scale and time. -/
theorem continuous_expandingFreeFamily (a b k : ℝ) (ha : 0 < a) (hk : 8 < k)
    (f : FourierL2) :
    Continuous (fun p : ExpandingFreeParameters => expandingFreeFamily a b k ha hk p f) := by
  rw [continuous_iff_continuousAt]
  intro p₀
  let K := Real.exp (a * ((p₀.2 : ℝ) + 1) / 2)
  have hK : 0 < K := Real.exp_pos _
  have hnear : ∀ᶠ p : ExpandingFreeParameters in 𝓝 p₀, (p.2 : ℝ) < (p₀.2 : ℝ) + 1 :=
    ((continuous_subtype_val.comp continuous_snd).continuousAt.tendsto).eventually
      (eventually_lt_nhds (by change (p₀.2 : ℝ) < (p₀.2 : ℝ) + 1; linarith))
  have hdom : Summable (fun n : frequencyLattice => 4 * K ^ 2 * ‖f n‖ ^ 2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      ((lp.memℓp f).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)).mul_left (4 * K ^ 2)
  have hb : ∀ᶠ p : ExpandingFreeParameters in 𝓝 p₀, ∀ n,
      ‖expandingFreeFamily a b k ha hk p f n - expandingFreeFamily a b k ha hk p₀ f n‖ ^ 2 ≤
        4 * K ^ 2 * ‖f n‖ ^ 2 := by
    filter_upwards [hnear] with p hp n
    have hpB := family_coordinate_bound a b k ha hk p f n ((p₀.2 : ℝ) + 1) hp.le
    have hqB := family_coordinate_bound a b k ha hk p₀ f n ((p₀.2 : ℝ) + 1) (by linarith)
    have hdiff := norm_sub_le (expandingFreeFamily a b k ha hk p f n)
      (expandingFreeFamily a b k ha hk p₀ f n)
    change ‖expandingFreeFamily a b k ha hk p f n‖ ≤ K * ‖f n‖ at hpB
    change ‖expandingFreeFamily a b k ha hk p₀ f n‖ ≤ K * ‖f n‖ at hqB
    have hdiff' : ‖expandingFreeFamily a b k ha hk p f n -
        expandingFreeFamily a b k ha hk p₀ f n‖ ≤ 2 * K * ‖f n‖ := by linarith
    calc
      _ ≤ (2 * K * ‖f n‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiff' 2
      _ = _ := by ring
  have hlim := tendsto_tsum_of_dominated_convergence hdom
    (f := fun p n => ‖expandingFreeFamily a b k ha hk p f n -
      expandingFreeFamily a b k ha hk p₀ f n‖ ^ 2) (g := fun _ => (0 : ℝ)) (𝓕 := 𝓝 p₀)
    (by
      intro n
      have hc : Continuous (fun p : ExpandingFreeParameters =>
          ‖expandingFreeFamily a b k ha hk p f n -
            expandingFreeFamily a b k ha hk p₀ f n‖ ^ 2) :=
        (((continuous_family_coordinate a b k ha hk f n).sub continuous_const).norm.pow 2)
      simpa using (hc.continuousAt (x := p₀)).tendsto)
    (by
      filter_upwards [hb] with p hp n
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hp n)
  have hsq : Tendsto (fun p => ‖expandingFreeFamily a b k ha hk p f -
      expandingFreeFamily a b k ha hk p₀ f‖ ^ 2) (𝓝 p₀) (𝓝 0) := by
    have heq (p : ExpandingFreeParameters) := lp.norm_rpow_eq_tsum (p := 2) (by norm_num)
      (expandingFreeFamily a b k ha hk p f - expandingFreeFamily a b k ha hk p₀ f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two, lp.coeFn_sub, Pi.sub_apply] at heq
    simpa only [heq, tsum_zero] using hlim
  have hn := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
  have hn' : Tendsto (fun p => ‖expandingFreeFamily a b k ha hk p f -
      expandingFreeFamily a b k ha hk p₀ f‖) (𝓝 p₀) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_sq_eq_abs, abs_norm, Real.sqrt_zero] using hn
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hn'

/-- Strong continuity for varying inputs, without an operator-norm assertion. -/
theorem continuous_expandingFreeFamily_uncurry (a b k : ℝ) (ha : 0 < a) (hk : 8 < k) :
    Continuous (fun p : ExpandingFreeParameters × FourierL2 =>
      expandingFreeFamily a b k ha hk p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : ∀ᶠ q : ExpandingFreeParameters × FourierL2 in 𝓝 p, dist q.2 p.2 < ε / 2 :=
    continuous_snd.continuousAt.tendsto.eventually (Metric.ball_mem_nhds p.2 (by linarith))
  have hs : ∀ᶠ q : ExpandingFreeParameters × FourierL2 in 𝓝 p,
      dist (expandingFreeFamily a b k ha hk q.1 p.2)
        (expandingFreeFamily a b k ha hk p.1 p.2) < ε / 2 :=
    (((continuous_expandingFreeFamily a b k ha hk p.2).comp continuous_fst).continuousAt.tendsto).eventually
      (Metric.ball_mem_nhds _ (by linarith))
  filter_upwards [hu, hs] with q hqu hqs
  have hcontract : ‖expandingFreeFamily a b k ha hk q.1 (q.2 - p.2)‖ ≤ ‖q.2 - p.2‖ := by
    have he := expandingFreeStep_norm_bound a b k q.1.1.1 q.1.2 ha hk q.1.1.2 q.1.2.2 (q.2 - p.2)
    exact he.trans (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
      nlinarith [q.1.2.2])))
  calc
    _ ≤ dist (expandingFreeFamily a b k ha hk q.1 q.2)
        (expandingFreeFamily a b k ha hk q.1 p.2) +
      dist (expandingFreeFamily a b k ha hk q.1 p.2)
        (expandingFreeFamily a b k ha hk p.1 p.2) := dist_triangle _ _ _
    _ ≤ dist q.2 p.2 + dist (expandingFreeFamily a b k ha hk q.1 p.2)
        (expandingFreeFamily a b k ha hk p.1 p.2) := by
      apply add_le_add_left
      simpa only [dist_eq_norm, ← map_sub] using hcontract
    _ < ε := by linarith

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Inhomogeneous propagation in the exact expanding Sobolev norms

The forcing at time `τ` is represented in `Y_(L exp(τ/2))`.  Its free transport
therefore lands in the same final space `Y_(L exp(t/2))` for every `τ ∈ [0,t]`.
The estimate keeps the exact exponential kernel and is uniform in `L ≥ 1`.
-/

open MeasureTheory Set

namespace DefocusingNLS

noncomputable def expandingDuhamelIntegrand (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (t : ℝ) (r : ℝ → FourierL2) (τ : ℝ) : FourierL2 :=
  if h : τ ∈ Icc 0 t then
    expandingFreeStep a b k (expandingRadius L τ) (t - τ) ha hk
      (hL.trans (expandingRadius_ge L τ hL h.1)) (sub_nonneg.mpr h.2) (r τ)
  else 0

noncomputable def expandingDuhamel (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (t : ℝ) (r : ℝ → FourierL2) : FourierL2 :=
  ∫ τ in Icc 0 t, expandingDuhamelIntegrand a b k L ha hk hL t r τ

@[simp] theorem expandingDuhamelIntegrand_of_mem (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (t : ℝ) (r : ℝ → FourierL2) (τ : ℝ) (hτ : τ ∈ Icc 0 t) :
    expandingDuhamelIntegrand a b k L ha hk hL t r τ =
      expandingFreeStep a b k (expandingRadius L τ) (t - τ) ha hk
        (hL.trans (expandingRadius_ge L τ hL hτ.1)) (sub_nonneg.mpr hτ.2) (r τ) := by
  simp only [expandingDuhamelIntegrand, dite_eq_left hτ]

theorem continuousOn_expandingDuhamelIntegrand (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (t : ℝ) (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 t)) :
    ContinuousOn (expandingDuhamelIntegrand a b k L ha hk hL t r) (Icc 0 t) := by
  let p : Icc (0 : ℝ) t → ExpandingFreeParameters := fun τ =>
    (⟨expandingRadius L τ, hL.trans (expandingRadius_ge L τ hL τ.2.1)⟩,
      ⟨t - τ, sub_nonneg.mpr τ.2.2⟩)
  have hp : Continuous p := by
    apply Continuous.prodMk
    · apply Continuous.subtype_mk
      unfold expandingRadius
      exact continuous_const.mul (Real.continuous_exp.comp (continuous_subtype_val.div_const 2))
    · apply Continuous.subtype_mk
      exact continuous_const.sub continuous_subtype_val
  rw [continuousOn_iff_continuous_domRestrict]
  convert (continuous_expandingFreeFamily_uncurry a b k ha hk).comp
    (hp.prodMk hr.domRestrict) using 1
  all_goals try with_reducible_and_instances rfl
  ext τ
  simp only [domRestrict_apply, expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ τ.2]
  rfl

theorem integrableOn_expandingDuhamelIntegrand (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (t : ℝ) (r : ℝ → FourierL2) (hr : ContinuousOn r (Icc 0 t)) :
    IntegrableOn (expandingDuhamelIntegrand a b k L ha hk hL t r) (Icc 0 t) :=
  (continuousOn_expandingDuhamelIntegrand a b k L ha hk hL t r hr).integrableOn_compact isCompact_Icc

/-- The inhomogeneous operator is linear in continuous forcing histories. -/
theorem expandingDuhamel_sub (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (t : ℝ) (r q : ℝ → FourierL2)
    (hr : ContinuousOn r (Icc 0 t)) (hq : ContinuousOn q (Icc 0 t)) :
    expandingDuhamel a b k L ha hk hL t (fun τ => r τ - q τ) =
      expandingDuhamel a b k L ha hk hL t r - expandingDuhamel a b k L ha hk hL t q := by
  unfold expandingDuhamel
  rw [← integral_sub (integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t r hr)
    (integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t q hq)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  simp only [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ, map_sub]

/-- A bounded forcing gives a scale-independent short-time estimate. -/
theorem expandingDuhamel_norm_le_mul (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (t C : ℝ) (ht : 0 ≤ t) (r : ℝ → FourierL2)
    (hr : ContinuousOn r (Icc 0 t)) (hbound : ∀ τ ∈ Icc 0 t, ‖r τ‖ ≤ C) :
    ‖expandingDuhamel a b k L ha hk hL t r‖ ≤ t * C := by
  have _hi := integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t r hr
  have hpoint (τ : ℝ) (hτ : τ ∈ Icc 0 t) :
      ‖expandingDuhamelIntegrand a b k L ha hk hL t r τ‖ ≤ C := by
    rw [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ]
    apply (expandingFreeStep_norm_bound a b k (expandingRadius L τ) (t - τ) ha hk
      (hL.trans (expandingRadius_ge L τ hL hτ.1)) (sub_nonneg.mpr hτ.2) (r τ)).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
      nlinarith [hτ.2]))).trans (hbound τ hτ)
  have hb := norm_integral_le_of_norm_le (f := expandingDuhamelIntegrand a b k L ha hk hL t r)
    (μ := volume.restrict (Icc 0 t)) (g := fun _ => C)
    (integrableOn_const isCompact_Icc.measure_ne_top)
    (by filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ; exact hpoint τ hτ)
  simpa only [expandingDuhamel, setIntegral_const, Real.volume_real_Icc_of_le ht, sub_zero,
    smul_eq_mul] using hb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamelContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity of the moving-scale Duhamel map

Rescaling the integration time to the fixed unit interval gives strong
continuity, including at time zero, without operator-norm continuity.
-/

open Set MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep expandingFreeFamily

noncomputable def unitTime (u : ℝ) : Icc (0 : ℝ) 1 :=
  projIcc 0 1 zero_le_one u

noncomputable def expandingDuhamelParameters (p : ExpandingFreeParameters)
    (u : ℝ) : ExpandingFreeParameters :=
  (⟨expandingRadius p.1.1 ((p.2 : ℝ) * unitTime u),
    p.1.2.trans (expandingRadius_ge _ _ p.1.2 (mul_nonneg p.2.2 (unitTime u).2.1))⟩,
   ⟨(p.2 : ℝ) - (p.2 : ℝ) * unitTime u,
    sub_nonneg.mpr (mul_le_of_le_one_right p.2.2 (unitTime u).2.2)⟩)

theorem continuous_expandingDuhamelParameters :
    Continuous (fun z : ExpandingFreeParameters × ℝ => expandingDuhamelParameters z.1 z.2) := by
  have hL : Continuous (fun z : ExpandingFreeParameters × ℝ => z.1.1.1) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
  have hs : Continuous (fun z : ExpandingFreeParameters × ℝ => (z.1.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_fst)
  have hu : Continuous (fun z : ExpandingFreeParameters × ℝ => (unitTime z.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd)
  apply Continuous.prodMk
  · apply Continuous.subtype_mk
    exact hL.mul (Real.continuous_exp.comp ((hs.mul hu).div_const 2))
  · apply Continuous.subtype_mk
    exact hs.sub (hs.mul hu)

noncomputable def expandingUnitDuhamelIntegrand (a b k : ℝ)
    (ha : 0 < a) (hk : 8 < k) (r : ℝ → FourierL2)
    (p : ExpandingFreeParameters) (u : ℝ) : FourierL2 :=
  expandingFreeFamily a b k ha hk (expandingDuhamelParameters p u)
    (r ((p.2 : ℝ) * unitTime u))

theorem continuous_expandingUnitDuhamelIntegrand (a b k : ℝ)
    (ha : 0 < a) (hk : 8 < k) (r : ℝ → FourierL2) (hr : Continuous r) :
    Continuous (fun z : ExpandingFreeParameters × ℝ =>
      expandingUnitDuhamelIntegrand a b k ha hk r z.1 z.2) := by
  have harg : Continuous (fun z : ExpandingFreeParameters × ℝ =>
      (expandingDuhamelParameters z.1 z.2, r ((z.1.2 : ℝ) * unitTime z.2))) := by
    apply continuous_expandingDuhamelParameters.prodMk
    apply hr.comp
    exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).mul
      (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
  unfold expandingUnitDuhamelIntegrand
  exact (continuous_expandingFreeFamily_uncurry a b k ha hk).comp harg

theorem expandingUnitDuhamelIntegrand_eq (a b k : ℝ)
    (ha : 0 < a) (hk : 8 < k) (r : ℝ → FourierL2)
    (p : ExpandingFreeParameters) (u : ℝ) (hu : u ∈ Icc 0 1) :
    expandingUnitDuhamelIntegrand a b k ha hk r p u =
      expandingDuhamelIntegrand a b k p.1.1 ha hk p.1.2 p.2 r ((p.2 : ℝ) * u) := by
  have htu : (p.2 : ℝ) * u ∈ Icc (0 : ℝ) (p.2 : ℝ) :=
    ⟨mul_nonneg p.2.2 hu.1, mul_le_of_le_one_right p.2.2 hu.2⟩
  rw [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ htu]
  simp only [expandingUnitDuhamelIntegrand, expandingFreeFamily, expandingDuhamelParameters,
    unitTime, projIcc_of_mem _ hu]
  rfl

/-- A fixed unit-interval integral represents the moving-scale Duhamel term exactly. -/
theorem expandingDuhamel_eq_unitIntegral (a b k : ℝ)
    (ha : 0 < a) (hk : 8 < k) (r : ℝ → FourierL2)
    (p : ExpandingFreeParameters) :
    expandingDuhamel a b k p.1.1 ha hk p.1.2 p.2 r =
      (p.2 : ℝ) • ∫ u in Icc (0 : ℝ) 1,
        expandingUnitDuhamelIntegrand a b k ha hk r p u := by
  have hrescale := intervalIntegral.smul_integral_comp_mul_left
    (a := 0) (b := 1)
    (expandingDuhamelIntegrand a b k p.1.1 ha hk p.1.2 p.2 r) (p.2 : ℝ)
  simp only [mul_zero, mul_one] at hrescale
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (show (0 : ℝ) ≤ (p.2 : ℝ) from p.2.2),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc] at hrescale
  rw [expandingDuhamel, ← hrescale]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  exact (expandingUnitDuhamelIntegrand_eq a b k ha hk r p u hu).symm

/-- The inhomogeneous solution depends strongly continuously on starting scale and time. -/
theorem continuous_expandingDuhamel (a b k : ℝ)
    (ha : 0 < a) (hk : 8 < k) (r : ℝ → FourierL2) (hr : Continuous r) :
    Continuous (fun p : ExpandingFreeParameters =>
      expandingDuhamel a b k p.1.1 ha hk p.1.2 p.2 r) := by
  let hLc : LocallyCompactSpace {L : ℝ // 1 ≤ L} :=
    (isClosed_Ici : IsClosed (Ici (1 : ℝ))).locallyCompactSpace
  let hSc : LocallyCompactSpace {s : ℝ // 0 ≤ s} :=
    (isClosed_Ici : IsClosed (Ici (0 : ℝ))).locallyCompactSpace
  let : LocallyCompactSpace ExpandingFreeParameters :=
    @Prod.locallyCompactSpace _ _ _ _ hLc hSc
  simp only [expandingDuhamel_eq_unitIntegral]
  exact (continuous_subtype_val.comp continuous_snd).smul
    (continuous_parametric_integral_of_continuous
      (continuous_expandingUnitDuhamelIntegrand a b k ha hk r hr) isCompact_Icc)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingMildContraction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A short-time mild contraction on expanding tori

A jointly continuous reaction with a uniform Lipschitz bound gives a unique
mild trajectory whenever `T K < 1`.  The interval length depends on the
reaction bound and is independent of the starting torus scale.
-/

open Set MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

noncomputable def expandingReactionHistory (T : ℝ) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (u : C(Icc (0 : ℝ) T, FourierL2)) : ℝ → FourierL2 :=
  fun t => F (projIcc 0 T hT t, u (projIcc 0 T hT t))

theorem continuous_expandingReactionHistory (T : ℝ) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (u : C(Icc (0 : ℝ) T, FourierL2)) :
    Continuous (expandingReactionHistory T hT F u) :=
  F.continuous.comp (continuous_projIcc.prodMk (u.continuous.comp continuous_projIcc))

noncomputable def expandingPicard (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (u : C(Icc (0 : ℝ) T, FourierL2)) : C(Icc (0 : ℝ) T, FourierL2) where
  toFun t := expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
    expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F u)
  continuous_toFun := by
    have hp : Continuous (fun t : Icc (0 : ℝ) T =>
        ((⟨L, hL⟩, ⟨t.1, t.2.1⟩) : ExpandingFreeParameters)) :=
      continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
    exact ((continuous_expandingFreeFamily a b k ha hk u₀).comp hp).add
      ((continuous_expandingDuhamel a b k ha hk _
        (continuous_expandingReactionHistory T hT F u)).comp hp)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeightedDuhamel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exponentially weighted inhomogeneous estimates

The Bielecki weight gives a contraction on any finite time slab.  The
constant depends on the reaction bound, while the starting radius drops out.
-/

open Set MeasureTheory

namespace DefocusingNLS

theorem integral_exp_mul_Icc (η t : ℝ) (hη : 0 < η) (ht : 0 ≤ t) :
    (∫ τ in Icc 0 t, Real.exp (η * τ)) = η⁻¹ * (Real.exp (η * t) - 1) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht]
  rw [intervalIntegral.integral_comp_mul_left Real.exp hη.ne', integral_exp]
  simp only [mul_zero, Real.exp_zero, smul_eq_mul]

/-- A forcing bounded by `C exp(η t)` has weighted response at most `C/η`. -/
theorem expandingDuhamel_weighted_norm_le (a b k L η t C : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hη : 0 < η) (ht : 0 ≤ t) (hC : 0 ≤ C)
    (r : ℝ → FourierL2) (hbound : ∀ τ ∈ Icc 0 t, ‖r τ‖ ≤ C * Real.exp (η * τ)) :
    Real.exp (-η * t) * ‖expandingDuhamel a b k L ha hk hL t r‖ ≤ C / η := by
  have hg : IntegrableOn (fun τ => C * Real.exp (η * τ)) (Icc 0 t) :=
    (continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
      isCompact_Icc
  have hi : ‖expandingDuhamel a b k L ha hk hL t r‖ ≤
      ∫ τ in Icc 0 t, C * Real.exp (η * τ) := by
    apply norm_integral_le_of_norm_le hg
    filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
    rw [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ]
    apply (expandingFreeStep_norm_bound a b k (expandingRadius L τ) (t - τ) ha hk
      (hL.trans (expandingRadius_ge L τ hL hτ.1)) (sub_nonneg.mpr hτ.2) (r τ)).trans
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr (by
      nlinarith [hτ.2]))).trans (hbound τ hτ)
  rw [integral_const_mul, integral_exp_mul_Icc η t hη ht] at hi
  have he : Real.exp (-η * t) * Real.exp (η * t) = 1 := by
    rw [← Real.exp_add, show -η * t + η * t = 0 by ring, Real.exp_zero]
  calc
    _ ≤ Real.exp (-η * t) * (C * (η⁻¹ * (Real.exp (η * t) - 1))) :=
      mul_le_mul_of_nonneg_left hi (Real.exp_pos _).le
    _ = (C / η) * (Real.exp (-η * t) * Real.exp (η * t) - Real.exp (-η * t)) := by ring
    _ = (C / η) * (1 - Real.exp (-η * t)) := by rw [he]
    _ ≤ C / η := mul_le_of_le_one_right (div_nonneg hC hη.le) (by linarith [Real.exp_pos (-η * t)])

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingBielecki
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The moving-scale mild equation on arbitrary finite slabs

An exponential time weight makes the Picard map contract with constant
`K / (K + 1)` on every finite interval.  Thus the permitted slab length is
independent of the initial radius and requires no a priori small-time bound.
-/

open Set MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

noncomputable def expandingTimeWeight (T η : ℝ)
    (u : C(Icc (0 : ℝ) T, FourierL2)) : C(Icc (0 : ℝ) T, FourierL2) where
  toFun t := Real.exp (η * t) • u t
  continuous_toFun :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul u.continuous

@[simp] theorem expandingTimeWeight_cancel (T η : ℝ)
    (u : C(Icc (0 : ℝ) T, FourierL2)) :
    expandingTimeWeight T η (expandingTimeWeight T (-η) u) = u := by
  apply ContinuousMap.ext
  intro t
  change Real.exp (η * t) • (Real.exp (-η * t) • u t) = u t
  rw [smul_smul, ← Real.exp_add, show η * (t : ℝ) + -η * t = 0 by ring, Real.exp_zero, one_smul]

noncomputable def expandingBieleckiHistory (T η : ℝ) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (u : C(Icc (0 : ℝ) T, FourierL2)) : ℝ → FourierL2 :=
  expandingReactionHistory T hT F (expandingTimeWeight T η u)

theorem continuous_expandingBieleckiHistory (T η : ℝ) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2))
    (u : C(Icc (0 : ℝ) T, FourierL2)) :
    Continuous (expandingBieleckiHistory T η hT F u) :=
  continuous_expandingReactionHistory T hT F _

noncomputable def expandingBieleckiPicard (a b k L T η : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (u : C(Icc (0 : ℝ) T, FourierL2)) : C(Icc (0 : ℝ) T, FourierL2) :=
  expandingTimeWeight T (-η)
    (expandingPicard a b k L T ha hk hL hT F u₀ (expandingTimeWeight T η u))

/-- The weighted Picard bound is independent of both radius and slab length. -/
theorem expandingBieleckiPicard_dist_le (a b k L T η : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T) (hη : 0 < η)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ t x y, ‖F (t, x) - F (t, y)‖ ≤ K * ‖x - y‖)
    (u v : C(Icc (0 : ℝ) T, FourierL2)) :
    dist (expandingBieleckiPicard a b k L T η ha hk hL hT F u₀ u)
      (expandingBieleckiPicard a b k L T η ha hk hL hT F u₀ v) ≤ K / η * dist u v := by
  apply (ContinuousMap.dist_le (mul_nonneg (div_nonneg hK hη.le) dist_nonneg)).2
  intro t
  let ru := expandingBieleckiHistory T η hT F u
  let rv := expandingBieleckiHistory T η hT F v
  have hru : Continuous ru := continuous_expandingBieleckiHistory T η hT F u
  have hrv : Continuous rv := continuous_expandingBieleckiHistory T η hT F v
  have hbound : ∀ τ ∈ Icc (0 : ℝ) t, ‖ru τ - rv τ‖ ≤ (K * dist u v) * Real.exp (η * τ) := by
    intro τ hτ
    let τ' : Icc (0 : ℝ) T := ⟨τ, hτ.1, hτ.2.trans t.2.2⟩
    have hτT : τ ∈ Icc 0 T := τ'.2
    change ‖F (projIcc 0 T hT τ, _) - F (projIcc 0 T hT τ, _)‖ ≤ _
    have hnorm : ‖expandingTimeWeight T η u (projIcc 0 T hT τ) -
        expandingTimeWeight T η v (projIcc 0 T hT τ)‖ ≤
        Real.exp (η * τ) * dist u v := by
      rw [projIcc_of_mem _ hτT]
      change ‖Real.exp (η * τ) • u τ' - Real.exp (η * τ) • v τ'‖ ≤ _
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left
        (by simpa only [dist_eq_norm] using (ContinuousMap.dist_apply_le_dist (f := u) (g := v) τ'))
        (Real.exp_pos _).le
    calc
      _ ≤ K * ‖expandingTimeWeight T η u (projIcc 0 T hT τ) -
          expandingTimeWeight T η v (projIcc 0 T hT τ)‖ := hF _ _ _
      _ ≤ K * (Real.exp (η * τ) * dist u v) := mul_le_mul_of_nonneg_left hnorm hK
      _ = _ := by ring
  have hb := expandingDuhamel_weighted_norm_le a b k L η t (K * dist u v)
    ha hk hL hη t.2.1 (mul_nonneg hK dist_nonneg) (fun τ => ru τ - rv τ) hbound
  change dist
    (Real.exp (-η * t) • (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t ru))
    (Real.exp (-η * t) • (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t rv)) ≤ _
  rw [dist_eq_norm, ← smul_sub, add_sub_add_left_eq_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),
    ← expandingDuhamel_sub a b k L ha hk hL t ru rv hru.continuousOn hrv.continuousOn]
  calc
    _ ≤ (K * dist u v) / η := hb
    _ = _ := by ring

/-- Globally Lipschitz continuous reactions have a unique moving-scale mild solution
on every finite slab.  In particular, the actual bounded linearized potential does. -/
theorem existsUnique_expandingMildSolution_finiteSlab (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (F : C((Icc (0 : ℝ) T) × FourierL2, FourierL2)) (u₀ : FourierL2)
    (K : ℝ) (hK : 0 ≤ K)
    (hF : ∀ t x y, ‖F (t, x) - F (t, y)‖ ≤ K * ‖x - y‖) :
    ∃! u : C(Icc (0 : ℝ) T, FourierL2), ∀ t : Icc (0 : ℝ) T,
      u t = expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
        expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F u) := by
  let η := K + 1
  have hη : 0 < η := by dsimp [η] <;> linarith
  have hKl : 0 ≤ K / η := div_nonneg hK hη.le
  have hKl' : K / η < 1 := (div_lt_one hη).2 (by dsimp [η] <;> linarith)
  let P := expandingBieleckiPicard a b k L T η ha hk hL hT F u₀
  have hP : ContractingWith ⟨K / η, hKl⟩ P :=
    ⟨hKl', LipschitzWith.of_dist_le_mul
      (expandingBieleckiPicard_dist_le a b k L T η ha hk hL hT hη F u₀ K hK hF)⟩
  let v := hP.fixedPoint P
  have hv : P v = v := hP.fixedPoint_isFixedPt
  let u := expandingTimeWeight T η v
  refine ⟨u, ?_, ?_⟩
  · intro t
    have he := congrArg (fun f : C(Icc (0 : ℝ) T, FourierL2) => expandingTimeWeight T η f t) hv
    change u t = expandingPicard a b k L T ha hk hL hT F u₀ u t
    simpa only [P, expandingBieleckiPicard, expandingTimeWeight_cancel, u] using he.symm
  · intro w hw
    let z := expandingTimeWeight T (-η) w
    have hz : Function.IsFixedPt P z := by
      apply ContinuousMap.ext
      intro t
      change Real.exp (-η * t) •
        (expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
          expandingDuhamel a b k L ha hk hL t
            (expandingReactionHistory T hT F (expandingTimeWeight T η z))) = z t
      rw [show expandingTimeWeight T η z = w from expandingTimeWeight_cancel T η w]
      rw [← hw t]
      rfl
    have he : z = v := hP.fixedPoint_unique hz
    have h := congrArg (expandingTimeWeight T η) he
    simpa only [z, expandingTimeWeight_cancel, u] using h

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDerivativeBounds
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Scale-uniform derivatives of the actual expanding-torus nonlinearity -/

open Set Metric

namespace DefocusingNLS

theorem expanding_linear_two_jet_bound (L : FourierL2 →L[ℝ] FourierL2)
    (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : FourierL2, ‖f‖ ≤ R → ∀ n : ℕ, n ≤ 2 →
      ‖iteratedFDeriv ℝ n (fun g => L g) f‖ ≤ C := by
  refine ⟨(‖L‖ + 1) * (R + 1), by positivity, ?_⟩
  intro f hf n hn
  have hLn := norm_nonneg L
  have hLR : 0 ≤ ‖L‖ * R := mul_nonneg hLn hR
  interval_cases n
  · rw [norm_iteratedFDeriv_zero]
    have h := L.le_opNorm f
    have h' := mul_le_mul_of_nonneg_left hf hLn
    nlinarith
  · rw [norm_iteratedFDeriv_one, L.fderiv]
    nlinarith
  · rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
    have hderiv : fderiv ℝ (fun g => L g) = fun _ => L := funext (fun g => L.fderiv)
    rw [hderiv]
    simp only [fderiv_const_apply, norm_zero]
    positivity

theorem expanding_bilinear_two_jet_bound (B : FourierL2 →L[ℝ] FourierL2 →L[ℝ] FourierL2)
    (F G : FourierL2 → FourierL2) (hF : ContDiff ℝ ⊤ F) (hG : ContDiff ℝ ⊤ G)
    (K : ℝ) (hK : 0 ≤ K) (hBK : ‖B‖ ≤ K)
    (R A D : ℝ) (hA : 0 ≤ A) (hD : 0 ≤ D)
    (hFb : ∀ f : FourierL2, ‖f‖ ≤ R → ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n F f‖ ≤ A)
    (hGb : ∀ f : FourierL2, ‖f‖ ≤ R → ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n G f‖ ≤ D) :
    ∀ f : FourierL2, ‖f‖ ≤ R → ∀ n : ℕ, n ≤ 2 →
      ‖iteratedFDeriv ℝ n (fun g => B (F g) (G g)) f‖ ≤ 4 * K * A * D := by
  intro f hf n hn
  have hsum : (∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ)) = (2 : ℝ) ^ n := by
    exact_mod_cast Nat.sum_range_choose n
  have hp : (2 : ℝ) ^ n ≤ 4 := by interval_cases n <;> norm_num
  calc
    _ ≤ ‖B‖ * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i F f‖ * ‖iteratedFDeriv ℝ (n - i) G f‖ :=
      B.norm_iteratedFDeriv_le_of_bilinear hF hG f (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)
    _ ≤ K * ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i F f‖ * ‖iteratedFDeriv ℝ (n - i) G f‖ :=
      mul_le_mul_of_nonneg_right hBK (by positivity)
    _ ≤ K * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * A * D := by
      apply mul_le_mul_of_nonneg_left _ hK
      apply Finset.sum_le_sum
      intro i hi
      have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      gcongr
      · exact hFb f hf i (hi'.trans hn)
      · exact hGb f hf (n - i) ((Nat.sub_le n i).trans hn)
    _ = K * ((2 : ℝ) ^ n * A * D) := by
      rw [← Finset.sum_mul, ← Finset.sum_mul, hsum]
    _ = (K * A * D) * (2 : ℝ) ^ n := by ring
    _ ≤ (K * A * D) * 4 := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = 4 * K * A * D := by ring

/-- Derivatives through order two are bounded uniformly for every `L ≥ 1`. -/
theorem exists_expandingOddPower_two_jet_bound (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L : ℝ) (hL : 1 ≤ L) (f : FourierL2), ‖f‖ ≤ R →
      ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n (expandingOddPower a k L ha ha1 hk hL m) f‖ ≤ C := by
  obtain ⟨J, hJ, hJb⟩ := expanding_linear_two_jet_bound (ContinuousLinearMap.id ℝ FourierL2) R hR
  obtain ⟨D, hD, hDb⟩ := expanding_linear_two_jet_bound sobolevConjugation R hR
  let K := expandingAlgebraBound a k
  have hK : 0 ≤ K := expandingAlgebraBound_nonneg a k
  induction m with
  | zero =>
      exact ⟨J, hJ, fun _ _ => hJb⟩
  | succ m ih =>
      obtain ⟨A, hA, hAb⟩ := ih
      refine ⟨4 * K * (4 * K * A * D) * J, by positivity, ?_⟩
      intro L hL
      let B := expandingRealBilinearProduct a k L ha ha1 hk hL
      let F : FourierL2 → FourierL2 := fun f =>
        B (expandingOddPower a k L ha ha1 hk hL m f) (sobolevConjugation f)
      have hBK : ‖B‖ ≤ K := expandingRealBilinearProduct_norm_le a k L ha ha1 hk hL
      have hF : ContDiff ℝ ⊤ F :=
        (B.contDiff.comp (contDiff_expandingOddPower a k L ha ha1 hk hL m)).clm_apply
          sobolevConjugation.contDiff
      have hFb : ∀ f : FourierL2, ‖f‖ ≤ R → ∀ n : ℕ, n ≤ 2 →
          ‖iteratedFDeriv ℝ n F f‖ ≤ 4 * K * A * D :=
        expanding_bilinear_two_jet_bound B (expandingOddPower a k L ha ha1 hk hL m)
          sobolevConjugation (contDiff_expandingOddPower a k L ha ha1 hk hL m)
          sobolevConjugation.contDiff K hK hBK R A D hA hD (hAb L hL) hDb
      exact expanding_bilinear_two_jet_bound B F (fun f => f) hF contDiff_id K hK hBK
        R (4 * K * A * D) J (by positivity) hJ hFb hJb

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamelLinear
attribute [-simp] _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Linearity of the moving-scale inhomogeneous term -/

open Set MeasureTheory

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

@[simp] theorem expandingDuhamel_zero (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (t : ℝ) :
    expandingDuhamel a b k L ha hk hL t (fun _ => 0) = 0 := by
  unfold expandingDuhamel
  have hz : expandingDuhamelIntegrand a b k L ha hk hL t (fun _ => 0) = 0 := by
    funext τ
    unfold expandingDuhamelIntegrand
    split_ifs <;> simp only [map_zero, Pi.zero_apply]
  simp only [hz, Pi.zero_apply, integral_zero]

theorem expandingDuhamel_add (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (t : ℝ) (r q : ℝ → FourierL2)
    (hr : ContinuousOn r (Icc 0 t)) (hq : ContinuousOn q (Icc 0 t)) :
    expandingDuhamel a b k L ha hk hL t (fun τ => r τ + q τ) =
      expandingDuhamel a b k L ha hk hL t r +
        expandingDuhamel a b k L ha hk hL t q := by
  unfold expandingDuhamel
  rw [← integral_add (integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t r hr)
    (integrableOn_expandingDuhamelIntegrand a b k L ha hk hL t q hq)]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  simp only [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ, map_add]

theorem expandingDuhamel_real_smul (a b k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (t c : ℝ) (r : ℝ → FourierL2) :
    expandingDuhamel a b k L ha hk hL t (fun τ => c • r τ) =
      c • expandingDuhamel a b k L ha hk hL t r := by
  unfold expandingDuhamel
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Icc] with τ hτ
  simp only [expandingDuhamelIntegrand_of_mem _ _ _ _ _ _ _ _ _ _ hτ,
    ContinuousLinearMap.map_smul_of_tower]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingDuhamelFamily
attribute [-simp] _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Joint scale and forcing continuity of the finite-slab Duhamel operator

The operator has a uniform finite-slab bound and is strongly continuous in
the starting radius.  These two properties give joint continuity in the
radius and the forcing path, without operator-norm continuity of the free
Schrödinger propagator.
-/

open Set Filter Topology

namespace DefocusingNLS

theorem continuous_operator_apply_of_uniform_bound
    {P E F : Type*} [TopologicalSpace P] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : P → E →L[ℝ] F) (C : ℝ) (hA : ∀ p, ‖A p‖ ≤ C)
    (hstrong : ∀ x : E, Continuous (fun p => A p x)) :
    Continuous (fun z : P × E => A z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hzero : Tendsto (fun z : P × E => A z.1 (z.2 - p.2)) (𝓝 p) (𝓝 0) := by
    have hb (z : P × E) : ‖A z.1 (z.2 - p.2)‖ ≤ C * ‖z.2 - p.2‖ :=
      ((A z.1).le_opNorm (z.2 - p.2)).trans
        (mul_le_mul_of_nonneg_right (hA z.1) (norm_nonneg _))
    apply squeeze_zero_norm hb
    have hc : Continuous (fun z : P × E => C * ‖z.2 - p.2‖) :=
      ((continuous_snd.sub continuous_const).norm).const_mul C
    simpa only [sub_self, norm_zero, mul_zero] using (hc.continuousAt (x := p)).tendsto
  have hbase : Tendsto (fun z : P × E => A z.1 p.2) (𝓝 p) (𝓝 (A p.1 p.2)) :=
    ((hstrong p.2).comp continuous_fst).continuousAt.tendsto
  simpa only [ContinuousAt, map_sub, sub_add_cancel, zero_add] using hzero.add hbase

noncomputable def expandingForcingExtension (M : ℝ) (hM : 0 ≤ M)
    (f : C(Icc (0 : ℝ) M, FourierL2)) : ℝ → FourierL2 :=
  fun t => f (projIcc 0 M hM t)

theorem continuous_expandingForcingExtension (M : ℝ) (hM : 0 ≤ M)
    (f : C(Icc (0 : ℝ) M, FourierL2)) :
    Continuous (expandingForcingExtension M hM f) := f.continuous.comp continuous_projIcc

noncomputable def expandingDuhamelSlab (a b k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 ≤ M) :
    C(Icc (0 : ℝ) M, FourierL2) →L[ℝ] C(Icc (0 : ℝ) M, FourierL2) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun t => expandingDuhamel a b k L ha hk hL t (expandingForcingExtension M hM f), by
          let p : Icc (0 : ℝ) M → ExpandingFreeParameters :=
            fun t => (⟨L, hL⟩, ⟨t.1, t.2.1⟩)
          have hp : Continuous p :=
            continuous_const.prodMk (continuous_subtype_val.subtype_mk _)
          exact (continuous_expandingDuhamel a b k ha hk _
            (continuous_expandingForcingExtension M hM f)).comp hp⟩
      map_add' := by
        intro f g
        apply ContinuousMap.ext
        intro t
        exact expandingDuhamel_add a b k L ha hk hL t
          (expandingForcingExtension M hM f) (expandingForcingExtension M hM g)
          (continuous_expandingForcingExtension M hM f).continuousOn
          (continuous_expandingForcingExtension M hM g).continuousOn
      map_smul' := by
        intro c f
        apply ContinuousMap.ext
        intro t
        exact expandingDuhamel_real_smul a b k L ha hk hL t c
          (expandingForcingExtension M hM f) }
    M (by
      intro f
      apply (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg f))).2
      intro t
      apply (expandingDuhamel_norm_le_mul a b k L ha hk hL t ‖f‖ t.2.1
        (expandingForcingExtension M hM f)
        (continuous_expandingForcingExtension M hM f).continuousOn
        (fun τ _ => ContinuousMap.norm_coe_le_norm f _)).trans
      exact mul_le_mul_of_nonneg_right t.2.2 (norm_nonneg f))

@[simp] theorem expandingDuhamelSlab_apply (a b k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hM : 0 ≤ M)
    (f : C(Icc (0 : ℝ) M, FourierL2)) (t : Icc (0 : ℝ) M) :
    expandingDuhamelSlab a b k L M ha hk hL hM f t =
      expandingDuhamel a b k L ha hk hL t (expandingForcingExtension M hM f) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingEnergyComponents
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two exact energy components on an expanding torus

The normalized Fourier space has a fixed Hilbert norm.  These two bounded
observations recover the low and high terms of the radius-dependent norm.
-/

open scoped ENNReal

namespace DefocusingNLS

noncomputable def expandingLowFraction (a k L : ℝ) (n : frequencyLattice) : ℝ :=
  L ^ (2 * a) * (1 + ‖n‖ ^ 2) ^ (6 - a) / expandingSobolevWeightSq a k L n

theorem expandingLowFraction_bounds (a k L : ℝ) (hL : 1 ≤ L)
    (n : frequencyLattice) : 0 ≤ expandingLowFraction a k L n ∧
      expandingLowFraction a k L n ≤ 1 := by
  constructor
  · exact div_nonneg (by positivity) (expandingSobolevWeightSq_pos a k L hL n).le
  · apply (div_le_one (expandingSobolevWeightSq_pos a k L hL n)).mpr
    unfold expandingSobolevWeightSq
    exact le_add_of_nonneg_right (by positivity)

theorem expandingHighFraction_eq (a k L : ℝ) (hL : 1 ≤ L)
    (n : frequencyLattice) :
    1 - expandingLowFraction a k L n =
      L ^ (12 - 2 * k) * ‖n‖ ^ (2 * k) / expandingSobolevWeightSq a k L n := by
  have hp := (expandingSobolevWeightSq_pos a k L hL n).ne'
  unfold expandingLowFraction
  field_simp
  unfold expandingSobolevWeightSq
  ring

noncomputable def fourierEnergyComponent (w : frequencyLattice → ℝ)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) : FourierL2 →L[ℂ] FourierL2 :=
  let F : FourierL2 → FourierL2 := fun f =>
    ⟨fun n => (Real.sqrt (w n) : ℂ) * f n, by
      apply (lp.memℓp f).mono'
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (hw n).2)⟩
  LinearMap.mkContinuous
    { toFun := F
      map_add' := by intro f g; ext n; exact mul_add _ _ _
      map_smul' := by intro c f; ext n; change _ * (c * _) = c * (_ * _); ring }
    1 (by
      intro f
      rw [one_mul]
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖(Real.sqrt (w n) : ℂ) * f n‖ ≤ ‖f n‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (hw n).2))

@[simp] theorem fourierEnergyComponent_apply (w : frequencyLattice → ℝ)
    (hw : ∀ n, 0 ≤ w n ∧ w n ≤ 1) (f : FourierL2) (n : frequencyLattice) :
    fourierEnergyComponent w hw f n = (Real.sqrt (w n) : ℂ) * f n := rfl

noncomputable def expandingLowEnergy (a k L : ℝ) (hL : 1 ≤ L) :
    FourierL2 →L[ℂ] FourierL2 :=
  fourierEnergyComponent (expandingLowFraction a k L) (expandingLowFraction_bounds a k L hL)

noncomputable def expandingHighEnergy (a k L : ℝ) (hL : 1 ≤ L) :
    FourierL2 →L[ℂ] FourierL2 :=
  fourierEnergyComponent (fun n => 1 - expandingLowFraction a k L n)
    (fun n => ⟨sub_nonneg.mpr (expandingLowFraction_bounds a k L hL n).2,
      sub_le_self _ (expandingLowFraction_bounds a k L hL n).1⟩)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingTaylorRemainder
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The quadratic remainder with constants uniform on expanding tori -/

open Set Metric

namespace DefocusingNLS

noncomputable def expandingNonlinearRemainder (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q v : FourierL2) : FourierL2 :=
  expandingOddPower a k L ha ha1 hk hL m (q + v) -
    expandingOddPower a k L ha ha1 hk hL m q -
      fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q v

@[simp] theorem expandingNonlinearRemainder_zero (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ)
    (q : FourierL2) : expandingNonlinearRemainder a k L ha ha1 hk hL m q 0 = 0 := by
  simp [expandingNonlinearRemainder]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeightContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform continuity estimates for the exact expanding weights

The weight is the Euclidean norm of two scalar power components.  This gives
one frequency-independent modulus of continuity for the scale-transfer map.
-/

namespace DefocusingNLS

noncomputable def expandingWeightProfile (a k L : ℝ) (n : frequencyLattice) : ℂ :=
  ⟨L ^ a * Real.sqrt ((1 + ‖n‖ ^ 2) ^ (6 - a)),
    L ^ (6 - k) * Real.sqrt (‖n‖ ^ (2 * k))⟩

theorem norm_expandingWeightProfile (a k L : ℝ) (hL : 1 ≤ L)
    (n : frequencyLattice) :
    ‖expandingWeightProfile a k L n‖ = Real.sqrt (expandingSobolevWeightSq a k L n) := by
  have hlow : (L ^ a) ^ 2 = L ^ (2 * a) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ L)]
    congr 1
    ring
  have hhigh : (L ^ (6 - k)) ^ 2 = L ^ (12 - 2 * k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ L)]
    congr 1
    ring
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  congr 1
  change (L ^ a * Real.sqrt ((1 + ‖n‖ ^ 2) ^ (6 - a))) ^ 2 +
    (L ^ (6 - k) * Real.sqrt (‖n‖ ^ (2 * k))) ^ 2 = _
  rw [mul_pow, mul_pow, hlow, hhigh,
    Real.sq_sqrt (by positivity : 0 ≤ (1 + ‖n‖ ^ 2) ^ (6 - a)),
    Real.sq_sqrt (by positivity : 0 ≤ ‖n‖ ^ (2 * k))]
  rfl

theorem expandingSobolevWeight_eq_profile (a k L : ℝ) (hL : 1 ≤ L)
    (n : frequencyLattice) :
    expandingSobolevWeight a k L n = (2 * Real.pi) ^ 6 * ‖expandingWeightProfile a k L n‖ := by
  rw [norm_expandingWeightProfile a k L hL n]
  rfl

/-- One modulus controls every Fourier weight relative to the radius-one weight. -/
theorem expandingSobolevWeight_difference_le (a k L M : ℝ)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (n : frequencyLattice) :
    |expandingSobolevWeight a k L n - expandingSobolevWeight a k M n| ≤
      (|L ^ a - M ^ a| + |L ^ (6 - k) - M ^ (6 - k)|) *
        expandingSobolevWeight a k 1 n := by
  let A := Real.sqrt ((1 + ‖n‖ ^ 2) ^ (6 - a))
  let B := Real.sqrt (‖n‖ ^ (2 * k))
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := Real.sqrt_nonneg _
  have hA1 : A ≤ ‖expandingWeightProfile a k 1 n‖ := by
    have h := Complex.abs_re_le_norm (expandingWeightProfile a k 1 n)
    have hre : (expandingWeightProfile a k 1 n).re = A := by
      simp only [expandingWeightProfile, Real.one_rpow, one_mul]; rfl
    rw [hre] at h
    simpa only [abs_of_nonneg hA] using h
  have hB1 : B ≤ ‖expandingWeightProfile a k 1 n‖ := by
    have h := Complex.abs_im_le_norm (expandingWeightProfile a k 1 n)
    have him : (expandingWeightProfile a k 1 n).im = B := by
      simp only [expandingWeightProfile, Real.one_rpow, one_mul]; rfl
    rw [him] at h
    simpa only [abs_of_nonneg hB] using h
  have hdiff : ‖expandingWeightProfile a k L n - expandingWeightProfile a k M n‖ ≤
      |L ^ a - M ^ a| * A + |L ^ (6 - k) - M ^ (6 - k)| * B := by
    convert Complex.norm_le_abs_re_add_abs_im
      (expandingWeightProfile a k L n - expandingWeightProfile a k M n) using 1
    all_goals try with_reducible_and_instances rfl
    simp only [expandingWeightProfile, Complex.sub_re, Complex.sub_im]
    rw [← sub_mul, ← sub_mul, abs_mul, abs_mul,
      abs_of_nonneg hA, abs_of_nonneg hB]
  have hnorm : |‖expandingWeightProfile a k L n‖ - ‖expandingWeightProfile a k M n‖| ≤
      (|L ^ a - M ^ a| + |L ^ (6 - k) - M ^ (6 - k)|) *
        ‖expandingWeightProfile a k 1 n‖ := by
    apply (abs_norm_sub_norm_le _ _).trans (hdiff.trans _)
    nlinarith [mul_le_mul_of_nonneg_left hA1 (abs_nonneg (L ^ a - M ^ a)),
      mul_le_mul_of_nonneg_left hB1 (abs_nonneg (L ^ (6 - k) - M ^ (6 - k)))]
  rw [expandingSobolevWeight_eq_profile a k L hL n,
    expandingSobolevWeight_eq_profile a k M hM n,
    expandingSobolevWeight_eq_profile a k 1 le_rfl n, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (2 * Real.pi) ^ 6)]
  calc
    _ ≤ (2 * Real.pi) ^ 6 *
        ((|L ^ a - M ^ a| + |L ^ (6 - k) - M ^ (6 - k)|) *
          ‖expandingWeightProfile a k 1 n‖) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = _ := by ring

/-- The diagonal transfer coefficients have a common modulus in the scale. -/
theorem expandingScaleRatio_difference_le (a k L M : ℝ)
    (hL : 1 ≤ L) (hM : 1 ≤ M) (n : frequencyLattice) :
    |expandingScaleRatio a k 1 L n - expandingScaleRatio a k 1 M n| ≤
      |L ^ a - M ^ a| + |L ^ (6 - k) - M ^ (6 - k)| := by
  unfold expandingScaleRatio
  rw [← sub_div, abs_div,
    abs_of_pos (expandingSobolevWeight_pos a k 1 le_rfl n)]
  apply (div_le_iff₀ (expandingSobolevWeight_pos a k 1 le_rfl n)).2
  exact expandingSobolevWeight_difference_le a k L M hL hM n

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingTransferContinuity
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Operator-norm continuity of the weight identification

Only the positive weight identification is continuous in operator norm.
The free Schrödinger group continues to be used with strong continuity.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

/-- A frequency-independent modulus bounds the diagonal identification operators. -/
theorem expandingScaleTransfer_from_one_sub_norm_le (a k L M : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (hM : 1 ≤ M) :
    ‖expandingScaleTransfer a k 1 L ha hk le_rfl hL -
      expandingScaleTransfer a k 1 M ha hk le_rfl hM‖ ≤
      |L ^ a - M ^ a| + |L ^ (6 - k) - M ^ (6 - k)| := by
  let D := |L ^ a - M ^ a| + |L ^ (6 - k) - M ^ (6 - k)|
  have hD : 0 ≤ D := by dsimp [D] <;> positivity
  apply ContinuousLinearMap.opNorm_le_bound _ hD
  intro f
  calc
    _ ≤ ‖D • f‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖(expandingScaleRatio a k 1 L n : ℂ) * f n -
          (expandingScaleRatio a k 1 M n : ℂ) * f n‖ ≤ ‖D • f n‖
      rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]
      exact mul_le_mul_of_nonneg_right
        (expandingScaleRatio_difference_le a k L M hL hM n) (norm_nonneg _)
    _ = D * ‖f‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hD]

/-- Positive-weight identification with `Y_1` is operator-norm continuous in `L`. -/
theorem continuous_expandingScaleTransfer_from_one (a k : ℝ) (ha : 0 < a) (hk : 8 < k) :
    Continuous (fun L : {L : ℝ // 1 ≤ L} =>
      expandingScaleTransfer a k 1 L.1 ha hk le_rfl L.2) := by
  have hlo : Continuous (fun L : {L : ℝ // 1 ≤ L} => L.1 ^ a) :=
    continuous_subtype_val.rpow_const (fun L => Or.inl (by linarith [L.2] : L.1 ≠ 0))
  have hhi : Continuous (fun L : {L : ℝ // 1 ≤ L} => L.1 ^ (6 - k)) :=
    continuous_subtype_val.rpow_const (fun L => Or.inl (by linarith [L.2] : L.1 ≠ 0))
  rw [continuous_iff_continuousAt]
  intro L₀
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have hd : Tendsto (fun L : {L : ℝ // 1 ≤ L} =>
      |L.1 ^ a - L₀.1 ^ a| + |L.1 ^ (6 - k) - L₀.1 ^ (6 - k)|) (𝓝 L₀) (𝓝 0) := by
    have hc : Continuous (fun L : {L : ℝ // 1 ≤ L} =>
        |L.1 ^ a - L₀.1 ^ a| + |L.1 ^ (6 - k) - L₀.1 ^ (6 - k)|) :=
      ((hlo.sub continuous_const).abs).add ((hhi.sub continuous_const).abs)
    simpa only [sub_self, abs_zero, zero_add] using (hc.continuousAt (x := L₀)).tendsto
  exact squeeze_zero (fun _ => norm_nonneg _)
    (fun L => expandingScaleTransfer_from_one_sub_norm_le a k L.1 L₀.1 ha hk L.2 L₀.2) hd

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingWeightIdentification
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The two-sided identification between exact expanding Sobolev spaces

The radius-one weight identifies every `Y_L`, `L ≥ 1`, with the same Hilbert
space.  Both this identification and its inverse depend continuously on `L`.
-/

open Filter Topology
open scoped ENNReal

namespace DefocusingNLS

/-- The inverse identification loses at most the explicit high-frequency scale factor. -/
theorem expandingSobolevWeight_one_le (a k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (n : frequencyLattice) :
    expandingSobolevWeight a k 1 n ≤ L ^ (k - 6) * expandingSobolevWeight a k L n := by
  have hLp : 0 < L := by linarith
  have hcancel : L ^ (2 * k - 12) * L ^ (12 - 2 * k) = 1 := by
    rw [← Real.rpow_add hLp,
      show (2 * k - 12) + (12 - 2 * k) = 0 by ring, Real.rpow_zero]
  have hlo : 1 ≤ L ^ (2 * k - 12) * L ^ (2 * a) := by
    rw [← Real.rpow_add hLp]
    exact Real.one_le_rpow hL (by linarith)
  have hsq : expandingSobolevWeightSq a k 1 n ≤
      L ^ (2 * k - 12) * expandingSobolevWeightSq a k L n := by
    unfold expandingSobolevWeightSq
    simp only [Real.one_rpow, one_mul]
    rw [mul_add, ← mul_assoc, ← mul_assoc, hcancel, one_mul]
    exact add_le_add (le_mul_of_one_le_left (by positivity) hlo) le_rfl
  have hp : (L ^ (k - 6)) ^ 2 = L ^ (2 * k - 12) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hLp.le]
    congr 1
    ring
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [← hp, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (Real.rpow_nonneg hLp.le _)] at hsqrt
  unfold expandingSobolevWeight
  nlinarith [mul_le_mul_of_nonneg_left hsqrt
    (show 0 ≤ (2 * Real.pi) ^ 6 by positivity)]

noncomputable def expandingInverseRatio (a k L : ℝ) (n : frequencyLattice) : ℝ :=
  expandingSobolevWeight a k 1 n / expandingSobolevWeight a k L n

theorem expandingInverseRatio_nonneg (a k L : ℝ) (hL : 1 ≤ L) (n : frequencyLattice) :
    0 ≤ expandingInverseRatio a k L n := by
  exact (div_pos (expandingSobolevWeight_pos a k 1 le_rfl n)
    (expandingSobolevWeight_pos a k L hL n)).le

theorem expandingInverseRatio_le (a k L : ℝ) (ha : 0 < a) (hk : 8 < k)
    (hL : 1 ≤ L) (n : frequencyLattice) : expandingInverseRatio a k L n ≤ L ^ (k - 6) := by
  apply (div_le_iff₀ (expandingSobolevWeight_pos a k L hL n)).2
  exact expandingSobolevWeight_one_le a k L ha hk hL n

noncomputable def expandingInverseVector (a k L : ℝ) (ha : 0 < a) (hk : 8 < k)
    (hL : 1 ≤ L) (f : FourierL2) : FourierL2 :=
  ⟨fun n => (expandingInverseRatio a k L n : ℂ) * f n, by
    apply (lp.memℓp ((L ^ (k - 6) : ℝ) • f)).mono'
    intro n
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, norm_mul,
      Complex.norm_real, abs_of_nonneg (expandingInverseRatio_nonneg a k L hL n)]
    exact mul_le_mul_of_nonneg_right ((expandingInverseRatio_le a k L ha hk hL n).trans
      (le_abs_self _)) (norm_nonneg _)⟩

theorem expandingInverseVector_norm_le (a k L : ℝ) (ha : 0 < a) (hk : 8 < k)
    (hL : 1 ≤ L) (f : FourierL2) :
    ‖expandingInverseVector a k L ha hk hL f‖ ≤ L ^ (k - 6) * ‖f‖ := by
  calc
    _ ≤ ‖(L ^ (k - 6) : ℝ) • f‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖(expandingInverseRatio a k L n : ℂ) * f n‖ ≤ ‖(L ^ (k - 6) : ℝ) • f n‖
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (expandingInverseRatio_nonneg a k L hL n), norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right ((expandingInverseRatio_le a k L ha hk hL n).trans
        (le_abs_self _)) (norm_nonneg _)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg (by linarith : 0 ≤ L) _)]

noncomputable def expandingInverseTransfer (a k L : ℝ) (ha : 0 < a) (hk : 8 < k)
    (hL : 1 ≤ L) : FourierL2 →L[ℂ] FourierL2 :=
  LinearMap.mkContinuous
    { toFun := expandingInverseVector a k L ha hk hL
      map_add' := by
        intro f g
        ext n
        change (expandingInverseRatio a k L n : ℂ) * (f n + g n) = _
        simp only [mul_add]
        rfl
      map_smul' := by
        intro c f
        ext n
        change (expandingInverseRatio a k L n : ℂ) * (c * f n) =
          c * ((expandingInverseRatio a k L n : ℂ) * f n)
        ring }
    (L ^ (k - 6)) (expandingInverseVector_norm_le a k L ha hk hL)

/-- Two-sided inverse of the canonical radius-one identification. -/
noncomputable def expandingWeightUnit (a k L : ℝ) (ha : 0 < a) (hk : 8 < k)
    (hL : 1 ≤ L) : (FourierL2 →L[ℂ] FourierL2)ˣ where
  val := expandingScaleTransfer a k 1 L ha hk le_rfl hL
  inv := expandingInverseTransfer a k L ha hk hL
  val_inv := by
    ext f n
    change (expandingScaleRatio a k 1 L n : ℂ) *
      ((expandingInverseRatio a k L n : ℂ) * f n) = f n
    unfold expandingScaleRatio expandingInverseRatio
    push_cast
    have h1 := (Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k 1 le_rfl n).ne')
    have hL' := (Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k L hL n).ne')
    field_simp
  inv_val := by
    ext f n
    change (expandingInverseRatio a k L n : ℂ) *
      ((expandingScaleRatio a k 1 L n : ℂ) * f n) = f n
    unfold expandingScaleRatio expandingInverseRatio
    push_cast
    have h1 := (Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k 1 le_rfl n).ne')
    have hL' := (Complex.ofReal_ne_zero.mpr (expandingSobolevWeight_pos a k L hL n).ne')
    field_simp

theorem continuous_expandingInverseTransfer (a k : ℝ) (ha : 0 < a) (hk : 8 < k) :
    Continuous (fun L : {L : ℝ // 1 ≤ L} => expandingInverseTransfer a k L.1 ha hk L.2) := by
  have heq (L : {L : ℝ // 1 ≤ L}) :
      Ring.inverse (expandingScaleTransfer a k 1 L.1 ha hk le_rfl L.2) =
        expandingInverseTransfer a k L.1 ha hk L.2 :=
    Ring.inverse_unit (expandingWeightUnit a k L.1 ha hk L.2)
  have hc : Continuous (fun L : {L : ℝ // 1 ≤ L} =>
      Ring.inverse (expandingScaleTransfer a k 1 L.1 ha hk le_rfl L.2)) := by
    rw [continuous_iff_continuousAt]
    intro L
    have hi : ContinuousAt (Ring.inverse : (FourierL2 →L[ℂ] FourierL2) →
        (FourierL2 →L[ℂ] FourierL2))
        (expandingScaleTransfer a k 1 L.1 ha hk le_rfl L.2) :=
      NormedRing.inverse_continuousAt (expandingWeightUnit a k L.1 ha hk L.2)
    exact hi.comp ((continuous_expandingScaleTransfer_from_one a k ha hk).continuousAt (x := L))
  simpa only [heq] using hc

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingNonlinearityTransport
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuity of the actual polynomial at a varying torus scale

The coefficient-preserving identification intertwines the exact Fourier
products and conjugation.  Thus the varying-scale nonlinearity is conjugate
to the already smooth radius-one polynomial.
-/

open scoped ComplexConjugate

namespace DefocusingNLS

theorem coefficient_injective_p0 (a k L : ℝ) (hL : 1 ≤ L) :
    Function.Injective (expandingFourierCoefficient a k L) := by
  intro f g h
  ext n
  simpa only [weight_mul_expandingFourierCoefficient a k L hL] using
    congrArg (fun z : ℂ => (expandingSobolevWeight a k L n : ℂ) * z) (congrFun h n)

theorem expandingScaleTransfer_product (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f g : FourierL2) :
    expandingScaleTransfer a k 1 L ha hk le_rfl hL
        (expandingProduct a k 1 ha ha1 hk le_rfl f g) =
      expandingProduct a k L ha ha1 hk hL
        (expandingScaleTransfer a k 1 L ha hk le_rfl hL f)
        (expandingScaleTransfer a k 1 L ha hk le_rfl hL g) := by
  apply coefficient_injective_p0 a k L hL
  funext n
  rw [expandingScaleTransfer_coefficient, expandingProduct_coefficient,
    expandingProduct_coefficient]
  unfold expandingProductCoefficient
  apply tsum_congr
  intro j
  rw [expandingScaleTransfer_coefficient, expandingScaleTransfer_coefficient]

theorem expandingScaleTransfer_conjugate (a k L : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) :
    expandingScaleTransfer a k 1 L ha hk le_rfl hL (fourierConjugate f) =
      fourierConjugate (expandingScaleTransfer a k 1 L ha hk le_rfl hL f) := by
  apply coefficient_injective_p0 a k L hL
  funext n
  rw [expandingScaleTransfer_coefficient, expandingFourierCoefficient_conjugate,
    expandingFourierCoefficient_conjugate, expandingScaleTransfer_coefficient]

theorem expandingScaleTransfer_oddPower (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) (f : FourierL2) :
    expandingScaleTransfer a k 1 L ha hk le_rfl hL
        (expandingOddPower a k 1 ha ha1 hk le_rfl m f) =
      expandingOddPower a k L ha ha1 hk hL m
        (expandingScaleTransfer a k 1 L ha hk le_rfl hL f) := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [expandingOddPower, expandingScaleTransfer_product,
        expandingScaleTransfer_conjugate, ih]

theorem transfer_inverse_apply (a k L : ℝ) (ha : 0 < a) (hk : 8 < k)
    (hL : 1 ≤ L) (f : FourierL2) :
    expandingScaleTransfer a k 1 L ha hk le_rfl hL
      (expandingInverseTransfer a k L ha hk hL f) = f := by
  have h := (expandingWeightUnit a k L ha hk hL).val_inv
  exact congrArg (fun A : FourierL2 →L[ℂ] FourierL2 => A f) h

/-- Exact conjugation of the actual polynomial by the weight identification. -/
theorem expandingOddPower_transport (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) (f : FourierL2) :
    expandingOddPower a k L ha ha1 hk hL m f =
      expandingScaleTransfer a k 1 L ha hk le_rfl hL
        (expandingOddPower a k 1 ha ha1 hk le_rfl m
          (expandingInverseTransfer a k L ha hk hL f)) := by
  rw [expandingScaleTransfer_oddPower, transfer_inverse_apply]

/-- The polynomial is jointly continuous in scale and input in the exact norms. -/
theorem continuous_expandingOddPower_scale (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) :
    Continuous (fun p : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingOddPower a k p.1.1 ha ha1 hk p.1.2 m p.2) := by
  have heq : (fun p : {L : ℝ // 1 ≤ L} × FourierL2 =>
      expandingOddPower a k p.1.1 ha ha1 hk p.1.2 m p.2) =
      (fun p => expandingScaleTransfer a k 1 p.1.1 ha hk le_rfl p.1.2
        (expandingOddPower a k 1 ha ha1 hk le_rfl m
          (expandingInverseTransfer a k p.1.1 ha hk p.1.2 p.2))) :=
    funext (fun p => expandingOddPower_transport a k p.1.1 ha ha1 hk p.1.2 m p.2)
  rw [heq]
  exact ((continuous_expandingScaleTransfer_from_one a k ha hk).comp continuous_fst).clm_apply
    ((contDiff_expandingOddPower a k 1 ha ha1 hk le_rfl m).continuous.comp
      (((continuous_expandingInverseTransfer a k ha hk).comp continuous_fst).clm_apply
        continuous_snd))

/-- The linearization is the derivative of the same conjugated polynomial. -/
theorem fderiv_expandingOddPower_transport (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (m : ℕ) (q v : FourierL2) :
    fderiv ℝ (expandingOddPower a k L ha ha1 hk hL m) q v =
      expandingScaleTransfer a k 1 L ha hk le_rfl hL
        (fderiv ℝ (expandingOddPower a k 1 ha ha1 hk le_rfl m)
          (expandingInverseTransfer a k L ha hk hL q)
          (expandingInverseTransfer a k L ha hk hL v)) := by
  let T := (expandingScaleTransfer a k 1 L ha hk le_rfl hL).restrictScalars ℝ
  let S := (expandingInverseTransfer a k L ha hk hL).restrictScalars ℝ
  have hN := (contDiff_expandingOddPower a k 1 ha ha1 hk le_rfl m).differentiable
    (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top) (S q)
  have h := T.hasFDerivAt.comp q (hN.hasFDerivAt.comp q S.hasFDerivAt)
  have heq : (fun x => T (expandingOddPower a k 1 ha ha1 hk le_rfl m (S x))) =
      expandingOddPower a k L ha ha1 hk hL m := by
    funext x
    exact (expandingOddPower_transport a k L ha ha1 hk hL m x).symm
  simp only [Function.comp_def] at h
  rw [heq] at h
  exact congrArg (fun A : FourierL2 →L[ℝ] FourierL2 => A v) h.fderiv

/-- Joint strong continuity of the actual linearized potential in scale, profile and input. -/
theorem continuous_expandingLinearization_scale (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) :
    Continuous (fun p : {L : ℝ // 1 ≤ L} × (FourierL2 × FourierL2) =>
      fderiv ℝ (expandingOddPower a k p.1.1 ha ha1 hk p.1.2 m) p.2.1 p.2.2) := by
  have heq : (fun p : {L : ℝ // 1 ≤ L} × (FourierL2 × FourierL2) =>
      fderiv ℝ (expandingOddPower a k p.1.1 ha ha1 hk p.1.2 m) p.2.1 p.2.2) =
      (fun p => expandingScaleTransfer a k 1 p.1.1 ha hk le_rfl p.1.2
        (fderiv ℝ (expandingOddPower a k 1 ha ha1 hk le_rfl m)
          (expandingInverseTransfer a k p.1.1 ha hk p.1.2 p.2.1)
          (expandingInverseTransfer a k p.1.1 ha hk p.1.2 p.2.2))) :=
    funext (fun p => fderiv_expandingOddPower_transport a k p.1.1 ha ha1 hk p.1.2 m p.2.1 p.2.2)
  rw [heq]
  have hT := (continuous_expandingScaleTransfer_from_one a k ha hk).comp
    (continuous_fst : Continuous (fun p : {L : ℝ // 1 ≤ L} × (FourierL2 × FourierL2) => p.1))
  have hS := (continuous_expandingInverseTransfer a k ha hk).comp
    (continuous_fst : Continuous (fun p : {L : ℝ // 1 ≤ L} × (FourierL2 × FourierL2) => p.1))
  exact hT.clm_apply
    ((((contDiff_expandingOddPower a k 1 ha ha1 hk le_rfl m).continuous_fderiv
      (by first | (simp; done) | exact WithTop.coe_le_coe.2 le_top | exact_mod_cast le_top)).comp (hS.clm_apply (continuous_fst.comp continuous_snd))).clm_apply
        (hS.clm_apply (continuous_snd.comp continuous_snd)))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPotentialContinuity
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual nonautonomous linearized potential

A continuous profile and a continuous expanding radius give the potential
`-i D(|u|^(2m)u)|q(t)`.  Its short-time construction uses the uniform exact
`Y_L` derivative bounds already proved, not a separately assumed potential.
-/

namespace DefocusingNLS

/-- The actual real-linearized odd-power reaction along a moving profile. -/
noncomputable def expandingProfileReaction (a k T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ)
    (l : C(Set.Icc (0 : ℝ) T, {L : ℝ // 1 ≤ L}))
    (q g : C(Set.Icc (0 : ℝ) T, FourierL2)) :
    C((Set.Icc (0 : ℝ) T) × FourierL2, FourierL2) where
  toFun p := -Complex.I •
    fderiv ℝ (expandingOddPower a k (l p.1).1 ha ha1 hk (l p.1).2 m) (q p.1) p.2 + g p.1
  continuous_toFun := by
    have hp : Continuous (fun p : (Set.Icc (0 : ℝ) T) × FourierL2 =>
        (l p.1, (q p.1, p.2))) :=
      (l.continuous.comp continuous_fst).prodMk
        ((q.continuous.comp continuous_fst).prodMk continuous_snd)
    exact (((continuous_expandingLinearization_scale a k ha ha1 hk m).comp hp).const_smul
      (-Complex.I : ℂ)).add (g.continuous.comp continuous_fst)

/-- One Lipschitz bound applies to every starting scale and every bounded profile. -/
theorem exists_expandingProfileReaction_lipschitz (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (T : ℝ)
      (l : C(Set.Icc (0 : ℝ) T, {L : ℝ // 1 ≤ L}))
      (q g : C(Set.Icc (0 : ℝ) T, FourierL2)),
      (∀ t, ‖q t‖ ≤ R) → ∀ t x y,
      ‖expandingProfileReaction a k T ha ha1 hk m l q g (t, x) -
        expandingProfileReaction a k T ha ha1 hk m l q g (t, y)‖ ≤ K * ‖x - y‖ := by
  obtain ⟨K, hK, hbound⟩ := exists_expandingOddPower_two_jet_bound a k ha ha1 hk m R hR
  refine ⟨K, hK, ?_⟩
  intro T l q g hq t x y
  have hD : ‖fderiv ℝ (expandingOddPower a k (l t).1 ha ha1 hk (l t).2 m) (q t)‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one]
    exact hbound (l t).1 (l t).2 (q t) (hq t) 1 (by decide)
  change ‖(-Complex.I •
      fderiv ℝ (expandingOddPower a k (l t).1 ha ha1 hk (l t).2 m) (q t) x + g t) -
    (-Complex.I •
      fderiv ℝ (expandingOddPower a k (l t).1 ha ha1 hk (l t).2 m) (q t) y + g t)‖ ≤ _
  rw [add_sub_add_right_eq_sub, ← smul_sub, ← map_sub, norm_smul]
  simp only [norm_neg, Complex.norm_I, one_mul]
  exact ((fderiv ℝ (expandingOddPower a k (l t).1 ha ha1 hk (l t).2 m) (q t)).le_opNorm
    (x - y)).trans (mul_le_mul_of_nonneg_right hD (norm_nonneg _))

/-- The radius follows exactly the manuscript's moving family `L exp(t/2)`. -/
noncomputable def expandingRadiusCurve (L T : ℝ) (hL : 1 ≤ L) :
    C(Set.Icc (0 : ℝ) T, {M : ℝ // 1 ≤ M}) where
  toFun t := ⟨expandingRadius L t, hL.trans (expandingRadius_ge L t hL t.2.1)⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact continuous_const.mul (Real.continuous_exp.comp (continuous_subtype_val.div_const 2))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFiniteSlab
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform finite-slab bounds for the actual moving potential

The Bielecki construction applies on every finite interval.  Its initial-data
bound depends only on the slab length and the uniform bound on the profile,
not on the initial radius of the expanding torus.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

/-- The actual odd-power linearization along a bounded profile has a unique
solution on every finite slab, at every permitted starting radius. -/
theorem existsUnique_expandingProfile_finiteSlab (a b k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (hT : 0 ≤ T)
    (m : ℕ) (R : ℝ) (hR : 0 ≤ R)
    (q g : C(Icc (0 : ℝ) T, FourierL2)) (u₀ : FourierL2) (hq : ∀ t, ‖q t‖ ≤ R) :
    ∃! u : C(Icc (0 : ℝ) T, FourierL2), ∀ t : Icc (0 : ℝ) T,
      u t = expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
        expandingDuhamel a b k L ha hk hL t
          (expandingReactionHistory T hT
            (expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q g) u) := by
  obtain ⟨K, hK, hbound⟩ := exists_expandingProfileReaction_lipschitz a k ha ha1 hk m R hR
  exact existsUnique_expandingMildSolution_finiteSlab a b k L T ha hk hL hT _ u₀ K hK
    (hbound T (expandingRadiusCurve L T hL) q g hq)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodization
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierContraction_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.lowerSobolevGenerator_apply _root_.OAI.DefocusingNLS.lowerSobolevInclusion_apply _root_.OAI.DefocusingNLS.schrodingerFlow_apply _root_.OAI.DefocusingNLS.schrodingerFlow_zero _root_.OAI.DefocusingNLS.schrodingerMultiplier_norm _root_.OAI.DefocusingNLS.schrodingerMultiplier_zero _root_.OAI.DefocusingNLS.schrodingerUnitary_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevTorusEmbedding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.torusCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm_apply _root_.OAI.DefocusingNLS.torusCharacter_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform periodization bounds for the localization kernel

Fourteen powers of decay suffice in twelve dimensions. Lattice translation
reduces each continuous frequency to a bounded fundamental cell, and the
already proved lattice p-series controls the remaining sum.
-/

open scoped SchwartzMap

namespace DefocusingNLS

theorem summable_localization_majorant :
    Summable (fun n : frequencyLattice => ((1 + ‖n‖ ^ 2) ^ (7 : ℕ))⁻¹) := by
  have h := summable_sobolev_variances 0 7 (by norm_num)
  convert h using 1
  all_goals try with_reducible_and_instances rfl
  ext n
  norm_num [Real.rpow_neg]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzLocalizationKernel
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz kernels in the mixed Fourier localization estimate

The actual localization kernel is the Fourier transform of a smooth cutoff.
Its Bessel-weighted versions remain Schwartz, so the lattice-to-continuum
bound applies at both Sobolev orders used in the manuscript.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

/-- Applying any real Bessel weight preserves the Schwartz localization kernel. -/
noncomputable def weightedSchwartzKernel (s : ℝ)
    (K : 𝓢(EuclideanSpace ℝ (Fin 12), ℂ)) : 𝓢(EuclideanSpace ℝ (Fin 12), ℂ) :=
  SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin 12) =>
    (1 + ‖x‖ ^ 2) ^ (s / 2)) K

@[simp] theorem weightedSchwartzKernel_apply (s : ℝ)
    (K : 𝓢(EuclideanSpace ℝ (Fin 12), ℂ)) (x : EuclideanSpace ℝ (Fin 12)) :
    weightedSchwartzKernel s K x = ((1 + ‖x‖ ^ 2) ^ (s / 2) : ℝ) • K x :=
  SchwartzMap.smulLeftCLM_apply_apply
    (Function.hasTemperateGrowth_one_add_norm_sq_rpow _ _) K x

theorem weightedSchwartzKernel_norm (s : ℝ)
    (K : 𝓢(EuclideanSpace ℝ (Fin 12), ℂ)) (x : EuclideanSpace ℝ (Fin 12)) :
    ‖weightedSchwartzKernel s K x‖ = (1 + ‖x‖ ^ 2) ^ (s / 2) * ‖K x‖ := by
  rw [weightedSchwartzKernel_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Exact radian Fourier normalization for a localized Fourier polynomial

The torus characters in the manuscript are exp(i n·y/L), while Mathlib's
Fourier transform uses exp(-2π i y·ξ). We rescale the transform explicitly.
-/

open MeasureTheory
open scoped SchwartzMap FourierTransform RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def radianFourierIntegral (f : E → ℂ) (ξ : E) : ℂ :=
  ∫ y, Complex.exp ((-⟪y, ξ⟫ : ℝ) * Complex.I) * f y

/-- The radian-normalized Fourier transform of a cutoff is still Schwartz. -/
noncomputable def radianFourierKernel (χ : 𝓢(E, ℂ)) : 𝓢(E, ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((Units.mk0 ((2 * Real.pi)⁻¹) (by positivity)) • ContinuousLinearEquiv.refl ℝ E) (𝓕 χ)

/-- The localized physical Fourier polynomial, before zero extension is needed. -/
noncomputable def localizedFourierPolynomial (L : ℝ) (χ : 𝓢(E, ℂ))
    (S : Finset frequencyLattice) (v : frequencyLattice → ℂ) (y : E) : ℂ :=
  χ (L⁻¹ • y) * ∑ n ∈ S, v n * Complex.exp ((⟪L⁻¹ • y, (n : E)⟫ : ℝ) * Complex.I)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Profile_RadianFourierSeries
attribute [-instance] _root_.OAI.DefocusingNLS.instBorelSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions _root_.OAI.DefocusingNLS.instMeasurableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2 _root_.OAI.DefocusingNLS.instSeparableSpaceSubtypePreLpEuclideanSpaceRealFinOfNatNatMemSubmoduleIntFrequencyLatticeComplexAddSubgroupFourierL2
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierAbsolute_apply _root_.OAI.DefocusingNLS.fourierAbsolute_norm _root_.OAI.DefocusingNLS.fourierConjugate_apply _root_.OAI.DefocusingNLS.fourierConjugate_involutive _root_.OAI.DefocusingNLS.fourierConjugate_norm _root_.OAI.DefocusingNLS.fourierContraction_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.fourierTranslateVector_apply _root_.OAI.DefocusingNLS.fourierTranslation_apply _root_.OAI.DefocusingNLS.lowerSobolevGenerator_apply _root_.OAI.DefocusingNLS.lowerSobolevInclusion_apply _root_.OAI.DefocusingNLS.schrodingerFlow_apply _root_.OAI.DefocusingNLS.schrodingerFlow_zero _root_.OAI.DefocusingNLS.schrodingerMultiplier_norm _root_.OAI.DefocusingNLS.schrodingerMultiplier_zero _root_.OAI.DefocusingNLS.schrodingerUnitary_apply _root_.OAI.DefocusingNLS.sobolevBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevConjugation_apply _root_.OAI.DefocusingNLS.sobolevProduct_apply _root_.OAI.DefocusingNLS.sobolevRealBilinearProduct_apply _root_.OAI.DefocusingNLS.sobolevTorusEmbedding_apply _root_.OAI.DefocusingNLS.sobolevTranslation_apply _root_.OAI.DefocusingNLS.sobolevTranslation_zero _root_.OAI.DefocusingNLS.torusCharacter_norm _root_.OAI.DefocusingNLS.torusCharacter_norm_apply _root_.OAI.DefocusingNLS.torusCharacter_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical localized Fourier series

Absolute summability gives the actual continuous periodic function on Euclidean
space. Its localized Fourier transform is the limit of the exact finite-cutoff
formula; domination is supplied by the integrable Schwartz cutoff.
-/

open Filter MeasureTheory Topology
open scoped SchwartzMap RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def spatialFourierCharacter (n : frequencyLattice) (y : E) : ℂ :=
  Complex.exp ((⟪y, (n : E)⟫ : ℝ) * Complex.I)

@[simp] theorem spatialFourierCharacter_norm (n : frequencyLattice) (y : E) :
    ‖spatialFourierCharacter n y‖ = 1 := Complex.norm_exp_ofReal_mul_I _

noncomputable def spatialFourierSeries (v : frequencyLattice → ℂ) (y : E) : ℂ :=
  ∑' n, v n * spatialFourierCharacter n y

noncomputable def localizedFourierSeries (L : ℝ) (χ : 𝓢(E, ℂ))
    (v : frequencyLattice → ℂ) (y : E) : ℂ :=
  χ (L⁻¹ • y) * spatialFourierSeries v (L⁻¹ • y)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFourierTest
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded Schwartz frequency tests on the expanding Fourier space -/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem summable_expandingFourierTest (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (φ : 𝓢(E, ℂ)) (f : FourierL2) :
    Summable (fun n => expandingFourierCoefficient a k L f n * φ (L⁻¹ • (n : E))) := by
  apply ((summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f).mul_right
    (SchwartzMap.seminorm ℂ 0 0 φ)).of_norm_bounded
  intro n
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℂ _) (norm_nonneg _)

noncomputable def expandingFourierTest (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (φ : 𝓢(E, ℂ)) : FourierL2 →L[ℂ] ℂ := by
  let F : FourierL2 →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∑' n, expandingFourierCoefficient a k L f n * φ (L⁻¹ • (n : E))
      map_add' := by
        intro f g
        simp only [expandingFourierCoefficient_add, add_mul]
        exact (summable_expandingFourierTest a k L ha ha1 hk hL φ f).tsum_add
          (summable_expandingFourierTest a k L ha ha1 hk hL φ g)
      map_smul' := by
        intro c f
        simp only [expandingFourierCoefficient_smul, mul_assoc, tsum_mul_left,
          smul_eq_mul, RingHom.id_apply] }
  refine F.mkContinuous (expandingEmbeddingBound a k * SchwartzMap.seminorm ℂ 0 0 φ) ?_
  intro f
  change ‖∑' n, expandingFourierCoefficient a k L f n * φ (L⁻¹ • (n : E))‖ ≤ _
  apply (norm_tsum_le_tsum_norm
    (summable_expandingFourierTest a k L ha ha1 hk hL φ f).norm).trans
  calc
    _ ≤ ∑' n, ‖expandingFourierCoefficient a k L f n‖ * SchwartzMap.seminorm ℂ 0 0 φ := by
      apply Summable.tsum_le_tsum
        (fun n => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (φ.norm_le_seminorm ℂ _) (norm_nonneg _))
        (summable_expandingFourierTest a k L ha ha1 hk hL φ f).norm
        ((summable_norm_expandingFourierCoefficient a k L ha ha1 hk hL f).mul_right _)
    _ = (∑' n, ‖expandingFourierCoefficient a k L f n‖) * SchwartzMap.seminorm ℂ 0 0 φ :=
      tsum_mul_right
    _ ≤ _ := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right
          (tsum_norm_expandingFourierCoefficient_le a k L ha ha1 hk hL f)
          (apply_nonneg (SchwartzMap.seminorm ℂ 0 0) φ)

@[simp] theorem expandingFourierTest_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (φ : 𝓢(E, ℂ)) (f : FourierL2) :
    expandingFourierTest a k L ha ha1 hk hL φ f =
      ∑' n, expandingFourierCoefficient a k L f n * φ (L⁻¹ • (n : E)) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFreeInverse
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The bounded inverse of each finite-time expanding free step

This inverse is only used on finite slabs, to remove the free evolution
before differentiating a continuous forced solution in its energy norm.
-/

open Set Filter Topology

namespace DefocusingNLS

noncomputable def expandingFreeInverse (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t) :
    FourierL2 →L[ℂ] FourierL2 :=
  (expandingFreeAmplitude a b t)⁻¹ •
    ((schrodingerFlow (-expandingFreeTime L t)).toContinuousLinearMap.comp
      ((expandingScaleTransfer a k 1 L ha hk le_rfl hL).comp
        (expandingInverseTransfer a k (expandingRadius L t) ha hk
          (hL.trans (expandingRadius_ge L t hL ht)))))

theorem expandingFreeInverse_apply (a b k L t : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L) (ht : 0 ≤ t) (f : FourierL2) :
    expandingFreeInverse a b k L t ha hk hL ht f =
      (expandingFreeAmplitude a b t)⁻¹ • schrodingerFlow (-expandingFreeTime L t)
        (expandingScaleTransfer a k 1 L ha hk le_rfl hL
          (expandingInverseTransfer a k (expandingRadius L t) ha hk
            (hL.trans (expandingRadius_ge L t hL ht)) f)) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalLocalization
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The actual torus cutoff in Euclidean coordinates

This identifies the Euclidean Fourier-series localization with χ(y/L)v(y)
for the previously constructed continuous function on the expanding torus.
-/

open MeasureTheory
open scoped SchwartzMap RealInnerProductSpace

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def euclideanToTorus (y : E) : SchrodingerTorus :=
  fun j => (y j : AddCircle (2 * Real.pi))

theorem torusCharacter_euclidean (n : frequencyLattice) (y : E) :
    torusCharacter n (euclideanToTorus y) = spatialFourierCharacter n y := by
  have hcoordinate (j : Fin 12) :
      fourier (frequencyCoordinates n j) (y j : AddCircle (2 * Real.pi)) =
        Complex.exp (((y j * (n : E) j : ℝ) : ℂ) * Complex.I) := by
    rw [fourier_coe_apply]
    congr 1
    have hn : (frequencyCoordinates n j : ℂ) = (((n : E) j : ℝ) : ℂ) := by
      exact_mod_cast frequencyCoordinates_coe n j
    rw [hn]
    push_cast
    field_simp
  change (∏ j : Fin 12, fourier (frequencyCoordinates n j)
    (y j : AddCircle (2 * Real.pi))) = _
  simp_rw [hcoordinate]
  rw [← Complex.exp_sum]
  unfold spatialFourierCharacter
  congr 1
  rw [← Finset.sum_mul, ← Complex.ofReal_sum]
  congr 1
  simp only [PiLp.inner_apply, RCLike.inner_apply', conj_trivial]

/-- χ(y/L) times the genuine continuous expanding-torus function. -/
noncomputable def expandingPhysicalLocalization (a k L : ℝ) (χ : 𝓢(E, ℂ))
    (f : FourierL2) (y : E) : ℂ :=
  χ (L⁻¹ • y) * expandingTorusFunction a k L f (euclideanToTorus (L⁻¹ • y))

theorem expandingPhysicalLocalization_eq_series (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (χ : 𝓢(E, ℂ)) (f : FourierL2) :
    expandingPhysicalLocalization a k L χ f =
      localizedFourierSeries L χ (expandingFourierCoefficient a k L f) := by
  funext y
  unfold expandingPhysicalLocalization localizedFourierSeries spatialFourierSeries
  rw [expandingTorusFunction_apply a k L ha ha1 hk hL]
  simp only [torusCharacter_euclidean]

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzPeriodizationFunction
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Actual continuous periodization in twelve dimensions

Schwartz decay gives local normal convergence of lattice translates.  The
resulting function descends to the genuine product torus.
-/

open Set Filter Topology TopologicalSpace
open scoped SchwartzMap

namespace DefocusingNLS

noncomputable def frequencyCoordinatesEquiv : frequencyLattice ≃ₗ[ℤ] (Fin 12 → ℤ) :=
  ((EuclideanSpace.basisFun (Fin 12) ℝ).toBasis.restrictScalars ℤ).repr.trans
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin 12))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzLatticeSampling
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Uniform sampling of Schwartz Fourier kernels

The normalized sampling sum has a bound independent of the expanding
period.  The same statement holds with either Sobolev weight.
-/

open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem schwartz_sampling_decay (K : 𝓢(E, ℂ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x : E,
      ‖K x‖ ^ 2 ≤ D ^ 2 * ((1 + ‖x‖ ^ 2) ^ (12 : ℕ))⁻¹ := by
  let M : ℝ := 2 ^ (12 : ℕ) *
    (Finset.Iic (12, 0)).sup (fun m => SchwartzMap.seminorm ℂ m.1 m.2) K
  let D := max M 1
  have hD : 0 ≤ D := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_right _ _)
  refine ⟨D, hD, ?_⟩
  intro x
  have hbase := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ)
    (m := (12, 0)) (k := 12) (n := 0) (by decide) (by decide) K x
  have hb : (1 + ‖x‖) ^ 12 * ‖K x‖ ≤ D := by
    have h : (1 + ‖x‖) ^ 12 * ‖K x‖ ≤ M := by
      simpa only [norm_iteratedFDeriv_zero] using hbase
    exact h.trans (le_max_left _ _)
  have hw : (1 + ‖x‖ ^ 2) ^ 6 ≤ (1 + ‖x‖) ^ 12 := by
    calc
      _ ≤ ((1 + ‖x‖) ^ 2) ^ 6 :=
        pow_le_pow_left₀ (by positivity) (by nlinarith [norm_nonneg x]) _
      _ = _ := by ring
  have he := (mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans hb
  have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (1 + ‖x‖ ^ 2) ^ 6 * ‖K x‖) he 2
  rw [← div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity : 0 < (1 + ‖x‖ ^ 2) ^ (12 : ℕ))).mpr
  nlinarith [show ((1 + ‖x‖ ^ 2) ^ 6 * ‖K x‖) ^ 2 =
    ‖K x‖ ^ 2 * (1 + ‖x‖ ^ 2) ^ (12 : ℕ) by ring]

theorem exists_schwartz_scaledLattice_l2_bound (K : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      Summable (fun n : frequencyLattice => ‖K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2) ∧
        (∑' n : frequencyLattice, ‖K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2) ≤ C * L ^ (12 : ℕ) := by
  obtain ⟨D, _hD, hb⟩ := schwartz_sampling_decay K
  refine ⟨D ^ 2 * (1 + 2 * Real.pi) ^ (12 : ℕ), by positivity, ?_⟩
  intro L hL
  obtain ⟨hs, hsum⟩ := scaledRadialKernel_sum L hL
  have hmajor := hs.mul_left (D ^ 2)
  have hS : Summable (fun n : frequencyLattice => ‖K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => hb _) hmajor
  refine ⟨hS, ?_⟩
  calc
    _ ≤ ∑' n : frequencyLattice,
        D ^ 2 * ((1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ))⁻¹ :=
      hS.tsum_le_tsum (fun n => hb _) hmajor
    _ = D ^ 2 * ∑' n : frequencyLattice,
        ((1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (12 : ℕ))⁻¹ := tsum_mul_left
    _ ≤ D ^ 2 * (((1 + 2 * Real.pi) * L) ^ (12 : ℕ)) :=
      mul_le_mul_of_nonneg_left hsum (sq_nonneg D)
    _ = _ := by rw [mul_pow]; ring

theorem exists_weightedSchwartz_scaledLattice_l2_bound (s : ℝ) (K : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      Summable (fun n : frequencyLattice =>
        (1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ s * ‖K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2) ∧
        (∑' n : frequencyLattice,
          (1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ s * ‖K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2) ≤
          C * L ^ (12 : ℕ) := by
  have he (x : E) : ‖weightedSchwartzKernel s K x‖ ^ 2 =
      (1 + ‖x‖ ^ 2) ^ s * ‖K x‖ ^ 2 := by
    rw [weightedSchwartzKernel_norm, mul_pow, ← Real.rpow_natCast,
      ← Real.rpow_mul (by positivity)]
    congr 2
    ring
  simpa only [he] using exists_schwartz_scaledLattice_l2_bound (weightedSchwartzKernel s K)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzTorusSampling
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Schwartz Fourier sampling in the exact expanding-torus space

The sampled coefficients carry the physical volume factor `(2πL)⁻¹²`.
Their exact `Y_L` vectors have norms bounded independently of `L ≥ 1`.
-/

open scoped SchwartzMap ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def schwartzLatticeCoefficient (L : ℝ) (K : 𝓢(E, ℂ))
    (n : frequencyLattice) : ℂ :=
  (((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ : ℝ) * K ((L⁻¹ : ℝ) • (n : E))

noncomputable def weightedSchwartzLatticeCoefficient (a k L : ℝ) (K : 𝓢(E, ℂ))
    (n : frequencyLattice) : ℂ :=
  (expandingSobolevWeight a k L n : ℂ) * schwartzLatticeCoefficient L K n

theorem weightedSchwartzLatticeCoefficient_norm_sq (a k L : ℝ) (hL : 1 ≤ L)
    (K : 𝓢(E, ℂ)) (n : frequencyLattice) :
    ‖weightedSchwartzLatticeCoefficient a k L K n‖ ^ 2 =
      ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ *
        ((L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) + (‖n‖ / L) ^ (2 * k)) *
          ‖K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2 := by
  have hLp : 0 < L := by linarith
  have hP : 0 < (2 * Real.pi * L) ^ (12 : ℕ) := by positivity
  have hw : expandingSobolevWeight a k L n ^ 2 =
      (2 * Real.pi * L) ^ (12 : ℕ) *
        ((L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) + (‖n‖ / L) ^ (2 * k)) := by
    rw [expandingSobolevWeight_sq a k L hL]
    exact (expandingSobolevWeightSq_original a k L hL n).symm
  have hc : ‖schwartzLatticeCoefficient L K n‖ ^ 2 =
      (((2 * Real.pi * L) ^ (12 : ℕ))⁻¹) ^ 2 *
        ‖K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2 := by
    change ‖(((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ : ℝ) •
      K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2 = _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hP), mul_pow]
  unfold weightedSchwartzLatticeCoefficient
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (expandingSobolevWeight_pos a k L hL n), mul_pow, hc, hw]
  field_simp

theorem sampling_density_le (a k L : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (hL : 1 ≤ L) (n : frequencyLattice) :
    (L ^ (-2 : ℝ) + (‖n‖ / L) ^ 2) ^ (6 - a) + (‖n‖ / L) ^ (2 * k) ≤
      (1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (6 - a) +
        (1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ k := by
  have hLp : 0 < L := by linarith
  have hn : ‖(L⁻¹ : ℝ) • (n : E)‖ = ‖n‖ / L := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hLp, div_eq_inv_mul,
      Submodule.norm_coe]
  rw [hn]
  apply add_le_add
  · exact Real.rpow_le_rpow (by positivity)
      (add_le_add (Real.rpow_le_one_of_one_le_of_nonpos (z := -2) hL (by norm_num)) le_rfl)
      (by linarith)
  · calc
      _ = ((‖n‖ / L) ^ (2 : ℕ)) ^ k := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      _ ≤ (1 + (‖n‖ / L) ^ (2 : ℕ)) ^ k :=
        Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)

theorem exists_weightedSchwartz_torus_sampling_bound (a k : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (K : 𝓢(E, ℂ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L : ℝ, 1 ≤ L →
      Summable (fun n => ‖weightedSchwartzLatticeCoefficient a k L K n‖ ^ 2) ∧
        (∑' n, ‖weightedSchwartzLatticeCoefficient a k L K n‖ ^ 2) ≤ C := by
  obtain ⟨C₀, hC₀, h₀⟩ := exists_weightedSchwartz_scaledLattice_l2_bound (6 - a) K
  obtain ⟨C₁, hC₁, h₁⟩ := exists_weightedSchwartz_scaledLattice_l2_bound k K
  refine ⟨((2 * Real.pi) ^ (12 : ℕ))⁻¹ * (C₀ + C₁), by positivity, ?_⟩
  intro L hL
  have hLp : 0 < L := by linarith
  obtain ⟨hs₀, hb₀⟩ := h₀ L hL
  obtain ⟨hs₁, hb₁⟩ := h₁ L hL
  let g : frequencyLattice → ℝ := fun n =>
    (1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ (6 - a) * ‖K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2 +
      (1 + ‖(L⁻¹ : ℝ) • (n : E)‖ ^ 2) ^ k * ‖K ((L⁻¹ : ℝ) • (n : E))‖ ^ 2
  have hgs : Summable g := hs₀.add hs₁
  have hgb : (∑' n, g n) ≤ (C₀ + C₁) * L ^ (12 : ℕ) := by
    dsimp only [g]
    rw [hs₀.tsum_add hs₁]
    nlinarith
  have hmajor (n : frequencyLattice) :
      ‖weightedSchwartzLatticeCoefficient a k L K n‖ ^ 2 ≤
        ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * g n := by
    rw [weightedSchwartzLatticeCoefficient_norm_sq a k L hL]
    have h := mul_le_mul_of_nonneg_right (sampling_density_le a k L ha1 hk hL n)
      (sq_nonneg ‖K ((L⁻¹ : ℝ) • (n : E))‖)
    simpa only [g, add_mul, mul_assoc] using
      mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹)
  have hs := Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hmajor
    (hgs.mul_left (((2 * Real.pi * L) ^ (12 : ℕ))⁻¹))
  refine ⟨hs, ?_⟩
  calc
    _ ≤ ∑' n, ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * g n :=
      hs.tsum_le_tsum hmajor (hgs.mul_left _)
    _ = ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * ∑' n, g n := tsum_mul_left
    _ ≤ ((2 * Real.pi * L) ^ (12 : ℕ))⁻¹ * ((C₀ + C₁) * L ^ (12 : ℕ)) :=
      mul_le_mul_of_nonneg_left hgb (by positivity)
    _ = _ := by
      rw [mul_pow]
      field_simp

noncomputable def schwartzTorusSample (a k L : ℝ) (ha1 : a < 1) (hk : 8 < k)
    (hL : 1 ≤ L) (K : 𝓢(E, ℂ)) : FourierL2 :=
  ⟨weightedSchwartzLatticeCoefficient a k L K, by
    apply memℓp_gen
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
      ((exists_weightedSchwartz_torus_sampling_bound a k ha1 hk K).choose_spec.2 L hL).1⟩

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPolynomial
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Polynomial coefficient fields for the exact scalar linearization -/

open scoped ComplexConjugate

namespace DefocusingNLS

noncomputable def expandingConstant (a k L : ℝ) (c : ℂ) : FourierL2 :=
  lp.single 2 0 ((expandingSobolevWeight a k L 0 : ℂ) * c)

noncomputable def expandingPower (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L)
    (q : FourierL2) : ℕ → FourierL2
  | 0 => expandingConstant a k L 1
  | n + 1 => expandingProduct a k L ha ha1 hk hL q (expandingPower a k L ha ha1 hk hL q n)

noncomputable def expandingCircularCoefficient (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) (q : FourierL2) : FourierL2 :=
  ((m + 1 : ℕ) : ℂ) • expandingProduct a k L ha ha1 hk hL
    (expandingPower a k L ha ha1 hk hL q m)
    (expandingPower a k L ha ha1 hk hL (fourierConjugate q) m)

noncomputable def expandingAnticircularCoefficient (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) (q : FourierL2) : FourierL2 :=
  (m : ℂ) • expandingProduct a k L ha ha1 hk hL
    (expandingPower a k L ha ha1 hk hL q (m + 1))
    (expandingPower a k L ha ha1 hk hL (fourierConjugate q) (m - 1))

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousFourierMeasure
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The Fourier measure of the manuscript's homogeneous Hilbert space

Its L² norm is exactly the sum of the two homogeneous Sobolev energies,
with the radian Plancherel factor (2π)^(-12). The measure is locally finite
and has temperate growth, which permits the library's Schwartz density theorem.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousFourierWeight (a k : ℝ) (ξ : E) : ℝ :=
  ((2 * Real.pi) ^ (12 : ℕ))⁻¹ * (‖ξ‖ ^ (2 * (6 - a)) + ‖ξ‖ ^ (2 * k))

noncomputable def homogeneousFourierMeasure (a k : ℝ) : Measure E :=
  volume.withDensity (fun ξ => ENNReal.ofReal (homogeneousFourierWeight a k ξ))

theorem homogeneousFourierWeight_nonneg (a k : ℝ) (ξ : E) :
    0 ≤ homogeneousFourierWeight a k ξ := by unfold homogeneousFourierWeight; positivity

theorem continuous_homogeneousFourierWeight (a k : ℝ) (ha1 : a < 1) (hk : 8 < k) :
    Continuous (homogeneousFourierWeight a k) := by
  have hlow : Continuous (fun ξ : E => ‖ξ‖ ^ (2 * (6 - a))) :=
    continuous_norm.rpow_const (fun _ => Or.inr (by linarith))
  have hhigh : Continuous (fun ξ : E => ‖ξ‖ ^ (2 * k)) :=
    continuous_norm.rpow_const (fun _ => Or.inr (by linarith))
  exact continuous_const.mul (hlow.add hhigh)

theorem homogeneousFourierWeight_le (a k : ℝ) (ha : 0 < a) (ha1 : a < 1)
    (hk : 8 < k) (ξ : E) :
    homogeneousFourierWeight a k ξ ≤
      (2 * ((2 * Real.pi) ^ (12 : ℕ))⁻¹) * (1 + ‖ξ‖) ^ (2 * k) := by
  have hlow : ‖ξ‖ ^ (2 * (6 - a)) ≤ (1 + ‖ξ‖) ^ (2 * k) := by
    exact (Real.rpow_le_rpow (norm_nonneg ξ) (by linarith) (by linarith)).trans
      (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) (by linarith))
  have hhigh : ‖ξ‖ ^ (2 * k) ≤ (1 + ‖ξ‖) ^ (2 * k) :=
    Real.rpow_le_rpow (norm_nonneg ξ) (by linarith) (by linarith)
  unfold homogeneousFourierWeight
  calc
    _ ≤ ((2 * Real.pi) ^ (12 : ℕ))⁻¹ *
        ((1 + ‖ξ‖) ^ (2 * k) + (1 + ‖ξ‖) ^ (2 * k)) := by gcongr
    _ = _ := by ring

/-- The exact Fourier measure has the growth property required for Schwartz density. -/
theorem homogeneousFourierMeasure_temperate (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) :
    (homogeneousFourierMeasure a k).HasTemperateGrowth := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * k + 13)
  refine ⟨⟨N, ?_⟩⟩
  have hbase : Integrable (fun ξ : E => (1 + ‖ξ‖) ^ (-(13 : ℝ))) := by
    apply integrable_one_add_norm
    norm_num
  have hmajor := hbase.const_mul (2 * ((2 * Real.pi) ^ (12 : ℕ))⁻¹)
  have hweighted : Integrable (fun ξ : E => homogeneousFourierWeight a k ξ *
      (1 + ‖ξ‖) ^ (-(N : ℝ))) := by
    have hp : Continuous (fun ξ : E => (1 + ‖ξ‖) ^ (-(N : ℝ))) :=
      (continuous_const.add continuous_norm).rpow_const (fun ξ => Or.inl (by
        change 1 + ‖ξ‖ ≠ 0
        positivity))
    apply hmajor.mono' ((continuous_homogeneousFourierWeight a k ha1 hk).mul hp).aestronglyMeasurable
    filter_upwards [] with ξ
    change ‖homogeneousFourierWeight a k ξ * (1 + ‖ξ‖) ^ (-(N : ℝ))‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg
      (homogeneousFourierWeight_nonneg a k ξ) (Real.rpow_nonneg (by positivity) _))]
    calc
      _ ≤ ((2 * ((2 * Real.pi) ^ (12 : ℕ))⁻¹) * (1 + ‖ξ‖) ^ (2 * k)) *
          (1 + ‖ξ‖) ^ (-(N : ℝ)) := mul_le_mul_of_nonneg_right
        (homogeneousFourierWeight_le a k ha ha1 hk ξ) (by positivity)
      _ = (2 * ((2 * Real.pi) ^ (12 : ℕ))⁻¹) *
          (1 + ‖ξ‖) ^ (2 * k - N) := by
        rw [mul_assoc, ← Real.rpow_add (by positivity)]
        congr 2
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith [norm_nonneg ξ]) (by linarith))
        (by positivity)
  unfold homogeneousFourierMeasure
  rw [integrable_withDensity_iff_integrable_smul'
    (continuous_homogeneousFourierWeight a k ha1 hk).measurable.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simpa only [ENNReal.toReal_ofReal (homogeneousFourierWeight_nonneg a k _), smul_eq_mul] using hweighted

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousYSpace
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The homogeneous space Y as a completed Fourier Hilbert space

The weighted L² model is complete. The radian Fourier image of Schwartz is
dense and injective, so this is precisely a completion of the Schwartz domain
with the homogeneous norm, rather than an added global L² requirement.
-/

open MeasureTheory
open scoped SchwartzMap FourierTransform ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable abbrev HomogeneousY (a k : ℝ) := Lp ℂ 2 (homogeneousFourierMeasure a k)

noncomputable def radianFourierCLM : 𝓢(E, ℂ) →L[ℂ] 𝓢(E, ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    ((Units.mk0 ((2 * Real.pi)⁻¹) (by positivity)) • ContinuousLinearEquiv.refl ℝ E)).comp
    (SchwartzMap.fourierTransformCLM ℂ)

@[simp] theorem radianFourierCLM_apply (χ : 𝓢(E, ℂ)) :
    radianFourierCLM χ = radianFourierKernel χ := rfl

noncomputable def homogeneousSchwartzEmbedding (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) : 𝓢(E, ℂ) →L[ℂ] HomogeneousY a k := by
  let := homogeneousFourierMeasure_temperate a k ha ha1 hk
  exact (SchwartzMap.toLpCLM ℂ ℂ 2 (homogeneousFourierMeasure a k)).comp radianFourierCLM

@[simp] theorem homogeneousSchwartzEmbedding_apply (a k : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (χ : 𝓢(E, ℂ)) :
    let := homogeneousFourierMeasure_temperate a k ha ha1 hk
    homogeneousSchwartzEmbedding a k ha ha1 hk χ =
      (radianFourierKernel χ).toLp 2 (homogeneousFourierMeasure a k) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSobolevLocalization
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Weighted finite Fourier localization

This proves the weighted mixed Fourier bound in the verification of (lin:J-bound).
The kernel is a genuine Schwartz function; its positive Bessel-weighted modulus
is used only inside the Schur estimate. The later Fourier change of variables
must still carry the chosen Fourier normalization.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

theorem localization_bessel_square (s : ℝ) (x : EuclideanSpace ℝ (Fin 12)) :
    ((1 + ‖x‖ ^ 2) ^ (s / 2)) ^ 2 = (1 + ‖x‖ ^ 2) ^ s := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  congr 1
  ring

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_LocalizationFourierEnergy
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The exact homogeneous Fourier energy of a finite localized polynomial

The dilation identity supplies the factor L^(12-2s). The weighted mixed
estimate then controls both orders of Y by the exact Y_L coefficient norm.
-/

open MeasureTheory
open scoped SchwartzMap

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousFourierEnergy (s : ℝ) (f : E → ℂ) : ℝ :=
  ∫ ξ, ‖ξ‖ ^ (2 * s) * ‖radianFourierIntegral f ξ‖ ^ 2

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzSamplingSum
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite sums of sampled physical annuli

Sampling respects the actual physical Fourier transform.  Consequently the
uniform annular estimate can be summed before passing to a full cutoff profile.
-/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def schwartzTorusSamplingLinear (a k L : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) : 𝓢(E, ℂ) →ₗ[ℂ] FourierL2 where
  toFun := schwartzTorusSample a k L ha1 hk hL
  map_add' := by
    intro K J
    ext n
    change (expandingSobolevWeight a k L n : ℂ) *
        schwartzLatticeCoefficient L (K + J) n =
      (expandingSobolevWeight a k L n : ℂ) * schwartzLatticeCoefficient L K n +
        (expandingSobolevWeight a k L n : ℂ) * schwartzLatticeCoefficient L J n
    simp only [schwartzLatticeCoefficient, add_apply]
    ring
  map_smul' := by
    intro c K
    ext n
    change (expandingSobolevWeight a k L n : ℂ) *
        schwartzLatticeCoefficient L (c • K) n =
      c * ((expandingSobolevWeight a k L n : ℂ) * schwartzLatticeCoefficient L K n)
    simp only [schwartzLatticeCoefficient, smul_apply, smul_eq_mul]
    ring

noncomputable def physicalSchwartzTorusSamplingLinear (a k L : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) : 𝓢(E, ℂ) →ₗ[ℂ] FourierL2 :=
  (schwartzTorusSamplingLinear a k L ha1 hk hL).comp radianFourierCLM.toLinearMap

@[simp] theorem physicalSchwartzTorusSamplingLinear_apply (a k L : ℝ)
    (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (ψ : 𝓢(E, ℂ)) :
    physicalSchwartzTorusSamplingLinear a k L ha1 hk hL ψ =
      schwartzTorusSample a k L ha1 hk hL (radianFourierKernel ψ) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousCommutatorSymbol
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # One frequency gain in the actual ordered derivative commutator

The difference of the two ordered Fourier symbols loses one power of the
large frequency. This is the algebraic input for the high-energy compact
commutator; no compactness or operator estimate is assumed here.
-/

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousOrderedSymbol (N : ℕ) (j : Fin N → Fin 12) (ξ : E) : ℂ :=
  ∏ i, ((ξ (j i) : ℂ) * Complex.I)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingOrderedEnergy
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Ordered derivative components of the exact torus high energy -/

open scoped ENNReal

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

theorem homogeneousOrderedSymbol_sq_sum (N : ℕ) (ξ : E) :
    (∑ j : Fin N → Fin 12, ‖homogeneousOrderedSymbol N j ξ‖ ^ 2) = ‖ξ‖ ^ (2 * N) := by
  have he (j : Fin N → Fin 12) : ‖homogeneousOrderedSymbol N j ξ‖ ^ 2 =
      ∏ i, (ξ (j i)) ^ 2 := by
    rw [homogeneousOrderedSymbol, norm_prod, ← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro i _
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, sq_abs]
  simp_rw [he]
  rw [← Fintype.sum_pow (fun i : Fin 12 => (ξ i) ^ 2) N,
    ← EuclideanSpace.real_norm_sq_eq, pow_mul]

noncomputable def expandingOrderedMultiplier (a L : ℝ) (N : ℕ)
    (j : Fin N → Fin 12) (n : frequencyLattice) : ℂ :=
  (((2 * Real.pi) ^ 6 * L ^ (6 - (N : ℝ)) /
    expandingSobolevWeight a N L n : ℝ) : ℂ) * homogeneousOrderedSymbol N j n

theorem expandingOrderedMultiplier_sq_sum (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (n : frequencyLattice) :
    (∑ j : Fin N → Fin 12, ‖expandingOrderedMultiplier a L N j n‖ ^ 2) =
      1 - expandingLowFraction a N L n := by
  have hc : ((2 * Real.pi) ^ 6 * L ^ (6 - (N : ℝ)) /
      expandingSobolevWeight a N L n) ^ 2 =
      L ^ (12 - 2 * (N : ℝ)) / expandingSobolevWeightSq a N L n := by
    rw [div_pow, mul_pow, ← pow_mul, expandingSobolevWeight_sq a N L hL]
    have hpow : (L ^ (6 - (N : ℝ))) ^ 2 = L ^ (12 - 2 * (N : ℝ)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ L)]
      congr 1
      ring
    rw [hpow]
    norm_num only [Nat.reduceMul]
    have hP : (2 * Real.pi) ^ 12 ≠ 0 := by positivity
    field_simp
  simp only [expandingOrderedMultiplier, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs]
  simp only [mul_pow] at hc
  rw [← Finset.mul_sum, homogeneousOrderedSymbol_sq_sum, hc,
    expandingHighFraction_eq a N L hL]
  have hpow : ‖n‖ ^ (2 * (N : ℝ)) = ‖n‖ ^ (2 * N) := by
    rw [show (2 : ℝ) * (N : ℝ) = ((2 * N : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
  rw [hpow]
  rw [Submodule.norm_coe]
  ring

theorem expandingOrderedMultiplier_norm_le (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (n : frequencyLattice) :
    ‖expandingOrderedMultiplier a L N j n‖ ≤ 1 := by
  have hi : ‖expandingOrderedMultiplier a L N j n‖ ^ 2 ≤
      ∑ i : Fin N → Fin 12, ‖expandingOrderedMultiplier a L N i n‖ ^ 2 :=
    Finset.single_le_sum (f := fun i => ‖expandingOrderedMultiplier a L N i n‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  rw [expandingOrderedMultiplier_sq_sum a L N hL n] at hi
  have hf := (expandingLowFraction_bounds a N L hL n).1
  nlinarith [norm_nonneg (expandingOrderedMultiplier a L N j n)]

noncomputable def expandingOrderedFourierEnergy (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) : FourierL2 →L[ℂ] FourierL2 :=
  let F : FourierL2 → FourierL2 := fun f =>
    ⟨fun n => expandingOrderedMultiplier a L N j n * f n, by
      apply (lp.memℓp f).mono'
      intro n
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (expandingOrderedMultiplier_norm_le a L N hL j n)⟩
  LinearMap.mkContinuous
    { toFun := F
      map_add' := by intro f g; ext n; exact mul_add _ _ _
      map_smul' := by intro c f; ext n; change _ * (c * _) = c * (_ * _); ring }
    1 (by
      intro f
      rw [one_mul]
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖expandingOrderedMultiplier a L N j n * f n‖ ≤ ‖f n‖
      rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (expandingOrderedMultiplier_norm_le a L N hL j n))

@[simp] theorem expandingOrderedFourierEnergy_apply (a L : ℝ) (N : ℕ) (hL : 1 ≤ L)
    (j : Fin N → Fin 12) (f : FourierL2) (n : frequencyLattice) :
    expandingOrderedFourierEnergy a L N hL j f n = expandingOrderedMultiplier a L N j n * f n := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_TorusFourierIsometry
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The physical L² realization of the frequency lattice

Reindexing the existing torus Fourier Hilbert basis gives an exact isometry
from the Euclidean lattice model into physical torus L².
-/

open MeasureTheory Set

namespace DefocusingNLS

local notation "T" => UnitAddTorus (Fin 12)

noncomputable local instance torusFourierIsometryMeasureSpace : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance torusFourierIsometryProbability_r58f0ba_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def torusLatticeBasis : HilbertBasis frequencyLattice ℂ (Lp ℂ 2 (volume : Measure T)) :=
  HilbertBasis.mk
    (UnitAddTorus.mFourierBasis.orthonormal.comp frequencyCoordinatesEquiv
      frequencyCoordinatesEquiv.injective)
    (by
      have he : range (⇑(UnitAddTorus.mFourierBasis (d := Fin 12)) ∘
          ⇑frequencyCoordinatesEquiv) =
            range (UnitAddTorus.mFourierBasis (d := Fin 12)) :=
        frequencyCoordinatesEquiv.surjective.range_comp _
      rw [he]
      exact UnitAddTorus.mFourierBasis.dense_span.ge)

@[simp] theorem torusLatticeBasis_apply (n : frequencyLattice) :
    torusLatticeBasis n = UnitAddTorus.mFourierLp 2 (frequencyCoordinates n) := by
  rw [torusLatticeBasis, HilbertBasis.coe_mk, UnitAddTorus.coe_mFourierBasis]
  rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingFrequencyCutoff
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Small high-frequency tails for the actual physical commutator -/

open scoped ENNReal

namespace DefocusingNLS

noncomputable def expandingFrequencyLow (L R : ℝ) : FourierL2 →L[ℂ] FourierL2 :=
  let F : FourierL2 → FourierL2 := fun f =>
    ⟨fun n => if ‖n‖ < R * L then f n else 0, by
      apply (lp.memℓp f).mono'
      intro n
      split_ifs <;> simp⟩
  LinearMap.mkContinuous
    { toFun := F
      map_add' := by
        intro f g
        ext n
        change (if ‖n‖ < R * L then f n + g n else 0) =
          (if ‖n‖ < R * L then f n else 0) + (if ‖n‖ < R * L then g n else 0)
        split_ifs <;> simp
      map_smul' := by
        intro c f
        ext n
        change (if ‖n‖ < R * L then c * f n else 0) = c * (if ‖n‖ < R * L then f n else 0)
        split_ifs <;> simp }
    1 (by
      intro f
      rw [one_mul]
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖if ‖n‖ < R * L then f n else 0‖ ≤ ‖f n‖
      split_ifs <;> simp)

@[simp] theorem expandingFrequencyLow_apply (L R : ℝ) (f : FourierL2) (n : frequencyLattice) :
    expandingFrequencyLow L R f n = if ‖n‖ < R * L then f n else 0 := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingModeDuhamel
attribute [-simp] _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Fourier-mode variation of constants on the moving torus

The normalized Hilbert-space Duhamel construction has the exact physical
Fourier integrating factor.  The Fourier modes refer to fixed `y/L_s`, as
in the manuscript's interpretation of the expanding-torus equation.
-/

open Set MeasureTheory

namespace DefocusingNLS

/-- Physical coefficient evaluation at a fixed radius is continuous linear. -/
noncomputable def expandingCoefficientCLM (a k L : ℝ) (n : frequencyLattice) :
    FourierL2 →L[ℂ] ℂ :=
  (((expandingSobolevWeight a k L n)⁻¹ : ℝ) : ℂ) •
    lp.evalCLM ℂ (fun _ : frequencyLattice => ℂ) 2 n

@[simp] theorem expandingCoefficientCLM_apply (a k L : ℝ)
    (n : frequencyLattice) (f : FourierL2) :
    expandingCoefficientCLM a k L n f = expandingFourierCoefficient a k L f n := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalPath
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous identification with a fixed Fourier Sobolev space

Inverse weight transfer keeps physical Fourier coefficients unchanged.
It permits strong time derivatives to be stated in one fixed Banach space.
-/

open Set Filter Topology

namespace DefocusingNLS

noncomputable def expandingPhysicalPath (a k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) : C(Icc (0 : ℝ) T, FourierL2) where
  toFun t := expandingInverseTransfer a k (expandingRadius L t) ha hk
    (hL.trans (expandingRadius_ge L t hL t.2.1)) (u t)
  continuous_toFun :=
    ((continuous_expandingInverseTransfer a k ha hk).comp
      (expandingRadiusCurve L T hL).continuous).clm_apply u.continuous

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingInversePath
attribute [-simp] _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Continuous free pullback on a finite expanding slab -/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeInverse expandingInverseTransfer
  expandingScaleTransfer

theorem continuous_schrodinger_apply :
    Continuous (fun p : ℝ × FourierL2 => schrodingerFlow p.1 p.2) := by
  apply continuous_operator_apply_of_uniform_bound
    (fun t => (schrodingerFlow t).toContinuousLinearMap.restrictScalars ℝ) 1
  · intro t
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro f
    change ‖schrodingerFlow t f‖ ≤ 1 * ‖f‖
    simp only [(schrodingerFlow t).norm_map, one_mul, le_refl]
  · exact continuous_schrodingerFlow

noncomputable def expandingInversePath (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) : C(Icc (0 : ℝ) T, FourierL2) where
  toFun t := expandingFreeInverse a b k L t ha hk hL t.2.1 (u t)
  continuous_toFun := by
    simp_rw [expandingFreeInverse_apply]
    have hr := (expandingPhysicalPath a k L T ha hk hL u).continuous
    have hx : Continuous (fun t : Icc (0 : ℝ) T =>
        expandingScaleTransfer a k 1 L ha hk le_rfl hL
          (expandingPhysicalPath a k L T ha hk hL u t)) :=
      (expandingScaleTransfer a k 1 L ha hk le_rfl hL).continuous.comp hr
    have ht : Continuous (fun t : Icc (0 : ℝ) T => -expandingFreeTime L t) := by
      unfold expandingFreeTime
      fun_prop
    have hA : Continuous (fun t : Icc (0 : ℝ) T => (expandingFreeAmplitude a b t)⁻¹) := by
      apply Continuous.inv₀
      · unfold expandingFreeAmplitude
        fun_prop
      · intro t
        exact Complex.exp_ne_zero _
    exact hA.smul (continuous_schrodinger_apply.comp (ht.prodMk hx))

@[simp] theorem expandingInversePath_apply (a b k L T : ℝ)
    (ha : 0 < a) (hk : 8 < k) (hL : 1 ≤ L)
    (u : C(Icc (0 : ℝ) T, FourierL2)) (t : Icc (0 : ℝ) T) :
    expandingInversePath a b k L T ha hk hL u t =
      expandingFreeInverse a b k L t ha hk hL t.2.1 (u t) := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_FourierBoundedMultiplier
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Bounded Fourier multipliers in the exact normalized torus space -/

open scoped ENNReal

namespace DefocusingNLS

noncomputable def fourierMultiplierVector (c : ℝ) (hc : 0 ≤ c)
    (w : frequencyLattice → ℂ) (hw : ∀ n, ‖w n‖ ≤ c) (f : FourierL2) : FourierL2 :=
  ⟨fun n => w n * f n, by
    apply (lp.memℓp (c • f)).mono'
    intro n
    simp only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      norm_mul, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)⟩

theorem fourierMultiplierVector_norm_le (c : ℝ) (hc : 0 ≤ c)
    (w : frequencyLattice → ℂ) (hw : ∀ n, ‖w n‖ ≤ c) (f : FourierL2) :
    ‖fourierMultiplierVector c hc w hw f‖ ≤ c * ‖f‖ := by
  calc
    _ ≤ ‖c • f‖ := by
      apply lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      intro n
      change ‖w n * f n‖ ≤ ‖c • f n‖
      rw [norm_mul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]
      exact mul_le_mul_of_nonneg_right (hw n) (norm_nonneg _)
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hc]

noncomputable def fourierBoundedMultiplier (c : ℝ) (hc : 0 ≤ c)
    (w : frequencyLattice → ℂ) (hw : ∀ n, ‖w n‖ ≤ c) : FourierL2 →L[ℂ] FourierL2 :=
  LinearMap.mkContinuous
    { toFun := fourierMultiplierVector c hc w hw
      map_add' := by
        intro f g
        ext n
        change w n * (f n + g n) = w n * f n + w n * g n
        ring
      map_smul' := by
        intro z f
        ext n
        change w n * (z * f n) = z * (w n * f n)
        ring }
    c (fourierMultiplierVector_norm_le c hc w hw)

@[simp] theorem fourierBoundedMultiplier_apply (c : ℝ) (hc : 0 ≤ c)
    (w : frequencyLattice → ℂ) (hw : ∀ n, ‖w n‖ ≤ c) (f : FourierL2) (n : frequencyLattice) :
    fourierBoundedMultiplier c hc w hw f n = w n * f n := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingPhysicalFourier
attribute [-simp] _root_.OAI.DefocusingNLS.expandingBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelIntegrand_of_mem _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingDuhamel_zero _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingNonlinearRemainder_zero _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingRealBilinearProduct_apply _root_.OAI.DefocusingNLS.expandingTimeWeight_cancel _root_.OAI.DefocusingNLS.expandingTransferVector_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The unweighted physical Fourier vector and volume-normalized mass -/

open MeasureTheory
open scoped ENNReal

namespace DefocusingNLS

noncomputable local instance expandingPhysicalFourierMeasure_r58f0ba_1 : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance expandingPhysicalFourierProbability_r58f0ba_1 : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)
noncomputable def expandingPhysicalFourier (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) : FourierL2 →L[ℂ] FourierL2 :=
  fourierBoundedMultiplier ‖expandingObservationVector a k L ha ha1 hk hL‖ (norm_nonneg _)
    (fun n => ((expandingSobolevWeight a k L n)⁻¹ : ℝ))
    (fun n => lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (expandingObservationVector a k L ha ha1 hk hL) n)

@[simp] theorem expandingPhysicalFourier_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (n : frequencyLattice) :
    expandingPhysicalFourier a k L ha ha1 hk hL f n = expandingFourierCoefficient a k L f n := rfl

noncomputable def expandingPhysicalMassVector (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) : FourierL2 :=
  ((2 * Real.pi * L) ^ 6 : ℝ) • expandingPhysicalFourier a k L ha ha1 hk hL f

@[simp] theorem expandingPhysicalMassVector_apply (a k L : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (f : FourierL2) (n : frequencyLattice) :
    expandingPhysicalMassVector a k L ha ha1 hk hL f n =
      ((2 * Real.pi * L) ^ 6 : ℝ) • expandingFourierCoefficient a k L f n := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingProfilePropagator
attribute [-simp] _root_.OAI.DefocusingNLS.expandingCoefficientCLM_apply _root_.OAI.DefocusingNLS.expandingDuhamelSlab_apply _root_.OAI.DefocusingNLS.expandingFourierTest_apply _root_.OAI.DefocusingNLS.expandingFrequencyLow_apply _root_.OAI.DefocusingNLS.expandingInversePath_apply _root_.OAI.DefocusingNLS.expandingOrderedFourierEnergy_apply _root_.OAI.DefocusingNLS.expandingPhysicalFourier_apply _root_.OAI.DefocusingNLS.expandingPhysicalMassVector_apply _root_.OAI.DefocusingNLS.fourierBoundedMultiplier_apply _root_.OAI.DefocusingNLS.fourierEnergyComponent_apply _root_.OAI.DefocusingNLS.physicalSchwartzTorusSamplingLinear_apply _root_.OAI.DefocusingNLS.spatialFourierCharacter_norm _root_.OAI.DefocusingNLS.torusLatticeBasis_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # The finite-slab propagator for the actual linearized profile

The solution operator is real-linear and bounded in the exact expanding
Sobolev coordinates. Its bound depends on the profile bound and elapsed
time, and is independent of the starting radius.
-/

open Set

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

section Trajectory

variable (a b k L T : ℝ) (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k)
  (hL : 1 ≤ L) (hT : 0 ≤ T) (m : ℕ) (R : ℝ) (hR : 0 ≤ R)
  (q : C(Icc (0 : ℝ) T, FourierL2)) (hq : ∀ t, ‖q t‖ ≤ R)

local notation "F" => expandingProfileReaction a k T ha ha1 hk m (expandingRadiusCurve L T hL) q 0

noncomputable def expandingProfileTrajectory (u₀ : FourierL2) :
    C(Icc (0 : ℝ) T, FourierL2) :=
  Classical.choose (existsUnique_expandingProfile_finiteSlab a b k L T ha ha1 hk hL hT
    m R hR q 0 u₀ hq).exists

local notation "S" => expandingProfileTrajectory a b k L T ha ha1 hk hL hT m R hR q hq

theorem expandingProfileTrajectory_eq (u₀ : FourierL2) (t : Icc (0 : ℝ) T) :
    S u₀ t = expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F (S u₀)) :=
  Classical.choose_spec (existsUnique_expandingProfile_finiteSlab a b k L T ha ha1 hk hL hT
    m R hR q 0 u₀ hq).exists t

theorem expandingProfileTrajectory_unique (u₀ : FourierL2)
    (u : C(Icc (0 : ℝ) T, FourierL2))
    (hu : ∀ t : Icc (0 : ℝ) T, u t = expandingFreeStep a b k L t ha hk hL t.2.1 u₀ +
      expandingDuhamel a b k L ha hk hL t (expandingReactionHistory T hT F u)) :
    u = S u₀ :=
  (existsUnique_expandingProfile_finiteSlab a b k L T ha ha1 hk hL hT m R hR q 0 u₀ hq).unique
    hu (expandingProfileTrajectory_eq a b k L T ha ha1 hk hL hT m R hR q hq u₀)

theorem profile_history_zero : expandingReactionHistory T hT F 0 = fun _ => 0 := by
  funext τ
  let τ' := projIcc 0 T hT τ
  let l := expandingRadiusCurve L T hL
  let D : FourierL2 →L[ℝ] FourierL2 :=
    fderiv ℝ (expandingOddPower a k (l τ').1 ha ha1 hk (l τ').2 m) (q τ')
  change -Complex.I • D 0 + 0 = 0
  simp only [map_zero, smul_zero, add_zero]

@[simp] theorem expandingProfileTrajectory_zero : S 0 = 0 := by
  symm
  apply expandingProfileTrajectory_unique a b k L T ha ha1 hk hL hT m R hR q hq
  intro t
  rw [profile_history_zero a k L T ha ha1 hk hL hT m q,
    expandingDuhamel_zero, map_zero, add_zero]
  rfl

end Trajectory

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_ExpandingResidualStability
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Short-slab stability from the actual nonlinear mild defect

The Lipschitz estimate is required only along the two bounded trajectories.
No global Lipschitz hypothesis is imposed on the odd-power polynomial.
-/

open Set Metric

namespace DefocusingNLS

attribute [local irreducible] expandingFreeStep

noncomputable def expandingNonlinearReaction (a k L T : ℝ)
    (ha : 0 < a) (ha1 : a < 1) (hk : 8 < k) (hL : 1 ≤ L) (m : ℕ) :
    C((Icc (0 : ℝ) T) × FourierL2, FourierL2) where
  toFun p := (-Complex.I) • expandingOddPower a k (expandingRadiusCurve L T hL p.1).1
    ha ha1 hk (expandingRadiusCurve L T hL p.1).2 m p.2
  continuous_toFun := ((continuous_expandingOddPower_scale a k ha ha1 hk m).comp
    (((expandingRadiusCurve L T hL).continuous.comp continuous_fst).prodMk continuous_snd)).const_smul
      (-Complex.I)

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_HomogeneousDyadicPartition
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # A concrete smooth dyadic partition in twelve dimensions -/

open Filter
open scoped SchwartzMap Topology

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def homogeneousCoreBump : ContDiffBump (0 : E) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Linear_SchwartzDyadicCutoff
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! # Finite physical dyadic assembly of a cutoff profile -/

open scoped SchwartzMap ContDiff

namespace DefocusingNLS

local notation "E" => EuclideanSpace ℝ (Fin 12)

noncomputable def cutoffProfileSchwartz (L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) : 𝓢(E, ℂ) :=
  ((hχ.comp_homeomorph
    (((Units.mk0 L⁻¹ (inv_ne_zero hL.ne')) • ContinuousLinearEquiv.refl ℝ E).toHomeomorph)).mul_right
      (f' := Q)).toSchwartzMap ((χ.smooth'.comp (contDiff_id.const_smul L⁻¹)).mul hQ)

@[simp] theorem cutoffProfileSchwartz_apply (L : ℝ) (hL : 0 < L)
    (χ : 𝓢(E, ℂ)) (hχ : HasCompactSupport (χ : E → ℂ))
    (Q : E → ℂ) (hQ : ContDiff ℝ ∞ Q) (y : E) :
    cutoffProfileSchwartz L hL χ hχ Q hQ y = χ (L⁻¹ • y) * Q y := rfl

end DefocusingNLS

end OAI
end

section
-- module Solutions.OAIQ533NLS.DefocusingNLS_Spectrum_SpectralCircularTail
attribute [-instance] _root_.OAI.DefocusingNLS.instFactLtRealOfNatHMulPi_solutions
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

namespace OAI

/-! The backward weighted integral for the two circular spectral channels. -/

open scoped BoundedContinuousFunction
namespace DefocusingNLS

abbrev CircularTailSpace := (ℝ →ᵇ ℂ × ℂ) × (ℝ →ᵇ ℂ × ℂ)

end DefocusingNLS

end OAI
end


