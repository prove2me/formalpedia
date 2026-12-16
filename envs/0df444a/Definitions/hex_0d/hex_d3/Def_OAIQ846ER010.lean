-- Prove2me | Definitions.hex_0d.hex_d3.Def_OAIQ846ER010
-- name    : OAIQ846ER010
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:29:41.585286+00:00
-- url     : https://prove2.me/theorems/0dd3431b-9503-590c-9b22-fdeba1b509b8
-- title:
--   Definitions bundle OAIQ846ER010 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2203 declarations of OpenAI's Lean: 2064 definitions, 15 inductive types or structures, 4 instances and 120 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Rows`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.Taps`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.budget`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.rowBudget`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch.tapBudget`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.Source`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.Target`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.base`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.combined`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.combinedSignal`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.finalPrice`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.fullPrice`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.lines`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.original`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.originalSignal`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.out`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.rawPrice`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.Lane.src`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain.Design`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.boostBand`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.empty`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.halfPair`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.places`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.excess`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.mass`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_100`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_102`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_104`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_105`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_106`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_107`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_109`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_11`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_110`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_111`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_112`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_115`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_1316_1_117` and 2039 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_Arch_Bose`, `ExtendedRiemannHypothesis_Activation_Arch_Sensor`, `ExtendedRiemannHypothesis_Activation_Extraction_Amplify`, `ExtendedRiemannHypothesis_Activation_Gain_Global`, `ExtendedRiemannHypothesis_Activation_High_Places`, `ExtendedRiemannHypothesis_Activation_High_Propagate`, `ExtendedRiemannHypothesis_Activation_High_Seed`, `ExtendedRiemannHypothesis_Activation_Low_Accounts`, `ExtendedRiemannHypothesis_Clock_Bits_Chunks`, `ExtendedRiemannHypothesis_Clock_Bits_Expansion`, `ExtendedRiemannHypothesis_Clock_Formula_Assemble`, `Transcendence_Shared_Wave`, `Transcendence_Tensor_Diagonal_Clip`, `Transcendence_Tensor_Diagonal_Disk`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_DiskSpec`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_HostVerify`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_PhaseASpeed`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_SeparatorBlock`, `Transcendence_Tensor_Diagonal_SeparatorDecision`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Diagonal_SocketCharge`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Price_Basic`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Separation`, `Transcendence_Tensor_WireGeometry_Comparison`, `Transcendence_Tensor_WireGeometry_Crossing`, `Transcendence_Tensor_WireGeometry_Defs`, `Transcendence_Tensor_WireGeometry_Kirsz`, `Transcendence_Tensor_WireGeometry_Realize`, `Transcendence_Torsion_ZHat`.
--
--   **Imports.** It imports the bundles `OAIQ846ER000`, `OAIQ846ER001` and `OAIQ846ER002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER018`, `OAIQ846ER019` and `OAIQ846ER023`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_1880_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.leaves_bound_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.mass_bound_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep_q846` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_1880_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.exists_good_freq_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.freq_pos_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.inv_freq_le_q846` and `OAI.NumberTheory.Transcendence.Tensor.WireGeometry.MetricResults.assemblyStep_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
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
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.AddCircle.Defs
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Instances.ZMod
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.WithTop
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001
import Definitions.hex_27.hex_ee.Def_OAIQ846ER002

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Arch_Bose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product formula on a Bose system with budgets for the rows and taps

As an archimedean growth hypothesis we use weighted ℓ¹ bounds just on the
finitely many tap polynomials. The absolute summability lemma then lets us
use the product formula at pressure level.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open Graded NumberField OAI.NumberTheory.Transcendence Arith

variable {K A L X : Type} [Field K] [Field A]

variable (T : Bose (𝓞 K) L X) (a : X → ℝ) (b : T.I → ℝ)

def budget : Deg X T.I →+ ℝ :=
  (T.place (fun x => ⟨0, a x⟩) (fun i => ⟨0, b i⟩)).score 1

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Arch_Sensor
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Product formula with sensor penalties

We apply the weighted ℓ¹ version of the archimedean sector estimate
to the simple affine taps of sensors. The result compares pressures
with the appropriate penalties on intercepts. For raw pressures;
normalization will require separate control of changes of dummies.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch

open NumberField OAI.NumberTheory.Transcendence Tensor Arith
open Real MvPolynomial

variable {K A L : Type} [Field K] [Field A] (S : Sensors (𝓞 K) L)
  (V : View Plane L) (h R δ : S.I → ℝ)

abbrev Rows := Empty ⊕ Σ i, (S.masks i).Y
abbrev Taps := Empty ⊕ Σ i, (S.masks i).Tap

def rowBudget : Rows S → ℝ :=
  Sum.elim Empty.elim fun y => h y.1 + R y.1

def tapBudget : Taps S → ℝ :=
  Sum.elim Empty.elim fun y =>
    h y.1 + R y.1 + Sum.elim (fun _ => exp (-R y.1)) (fun _ => δ y.1) y.2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Arch
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Extraction_Amplify
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Shared-index amplification estimate

Work at finite scale. For the desired copy, combine each original system
with a catalyst, then take powers. These are the target labels. The source
labels also have an auxiliary interpolation index (one across the whole
power).

* Source classical information: add copies of the interpolation index
  at the desired site and extremes of the small range, and copy the
  masked output vector (the values `z' = z + c*w`) at the desired site.
* Source masks: then supply the catalyst masks too at no extra cost.
* Decode the target information via interpolation.
* Apply additivity.
-/

open OAI.NumberTheory.Transcendence.Tensor Real
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction

variable {R K L : Type} [CommRing R] [Field K]

namespace Lane

variable (r : Lane R L)

variable (P : Pricing R K) (t : ℝ)

/-! ### Labels -/

abbrev Target := Fin r.b.B → L × r.b.Z
abbrev Source := r.Target × r.b.C

def out (l : r.Target) (i : Fin r.b.B) := r.w (l i).1

def lines (l : r.Source) (i : Fin r.b.B) :=
  r.b.line (l.1 i).2 l.2 (r.out l.1 i)

variable (V : View Plane L)

def base : View Plane r.Target := (V.prod ⊥).pow r.b.B

def src : View Plane r.Source :=
  (r.base V).comap Prod.fst ⊔
    View.copy (-r.d • axis) Prod.snd ⊔
    View.copy (r.d • axis) Prod.snd ⊔
    View.copy r.s Prod.snd ⊔
    View.copy r.s r.lines

/-! ### Masks and prices at the stages of the construction -/

/-- Amplified masks and signals: original sensors on the label component.
Also used on source via projection. -/
def original : Fin r.b.B × r.S.I → Mask :=
  fun i => r.S.masks i.2

def originalSignal : Fin r.b.B × r.S.I → r.Target → R :=
  fun i l => r.S.z i.2 (l i.1).1

/-- Augment by catalyst masks on `Z`. -/
def combined : Fin r.b.B × (r.S.I ⊕ r.Relevant) → Mask :=
  fun i => Sum.elim r.S.masks r.catalyst i.2

def combinedSignal : Fin r.b.B × (r.S.I ⊕ r.Relevant) → r.Target → R :=
  fun i l => Sum.elim
    (fun j => r.S.z j ∘ Prod.fst)
    (fun _ (p : L × r.b.Z) => (p.2 : R)) i.2 (l i.1)

variable [Finite L]

def rawPrice (U : View Plane r.Source) :=
  P.maskPrice t U r.original (fun i => r.originalSignal i ∘ Prod.fst)

def fullPrice :=
  P.maskPrice t (r.src V) r.combined (fun i => r.combinedSignal i ∘ Prod.fst)

def finalPrice :=
  P.maskPrice t (r.base V ⊔ View.copy r.s r.out) r.combined r.combinedSignal

end Lane
end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Gain_Global
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Deriving activation from thermal comparisons

We design a family of knobs giving small independent profile changes across
the sensors. For each knob we request gains near its center. This defines a
direction on knob space per finite place; a step in the negative direction
can be covered by the tags for that place. Together these directions have
gain at least `h + r` in every knob.

By `Thermal` and product formula we can control penalized cold cost by the
weighted sum of these step costs. The differentiation argument (`penalty_bound`)
then charges the gains against archimedean expenses.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain

open NumberField OAI.NumberTheory.Transcendence Tensor Arith Primes Filter Set
open scoped Topology

variable {K L : Type} [Field K] [NumberField K]
variable {V : View Plane L} {S T : Sensors (𝓞 K) L}
variable {peak goal : ℝ} {d u : T.I → ℝ}

/-- A design of knobs and directions, with a common finite set of places. -/
structure Design (S T : Sensors (𝓞 K) L) (V : View Plane L)
    (d : T.I → ℝ) (peak goal : ℝ) where
  Knob : Type
  [fin : Finite Knob]
  region : Set (Knob → ℝ)
  region_mem : region ∈ 𝓝 0
  tent : (Knob → ℝ) → T.I → Tent
  cut {θ} (h : θ ∈ region) (j) : (tent θ j).ValidCut (d j)
  bound {θ} (h : θ ∈ region) (j s) : (tent θ j).W s ≤ peak
  anchor {θ} (h : θ ∈ region) (j s) (hs : 0 < (T.tent j).W s) :
    (T.tent j).W s ≤ (tent θ j).W s
  mono {θ φ} (h : θ ∈ region) (h' : φ ∈ region) (hle : θ ≤ φ) (j s) :
    (tent θ j).W s ≤ (tent φ j).W s
  shift {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    {r : ℝ} (hr : 0 ≤ r) (hshift : ∀ i, φ i = θ i - r) (j s) :
    ((tent θ j).lower r).W s = (tent φ j).W s
  D : Finset (FinPlace K)
  nonempty : D.Nonempty
  dir : FinPlace K → Knob → ℝ
  gain (i) : goal ≤ ∑ v ∈ D, v.place.weight * dir v i
  cover {θ φ} (h : θ ∈ region) (h' : φ ∈ region)
    (v : FinPlace K) (c : ℝ) (hstep : φ = θ - c • dir v) (j) :
    Covered S V v c (T.z j) (tent θ j) (tent φ j)

attribute [local instance] Design.fin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Gain
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Places
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assigning places and tags at a surplus

Select finite places for the two bands, with a different tag and different
Frobenius rule for each band. This file just verifies the weight accounting.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes OAI.NumberTheory.Transcendence.Arith

variable {K : Type} [Field K] [NumberField K]

open scoped Classical in
def places (B : Band) (g : Gal(K/ℚ)) (x : ℝ) : Finset (FinPlace K) :=
  (B.primes x).biUnion (frobPlaces g)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Propagate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Propagation using an installed pool

Given a pool of installed batches at the previous stage, we can use the union of
their half-cores as a boost band. The two density bounds then guarantee a surplus
for adding an individual batch, whenever sufficiently far out (center sufficiently
negative). Importantly, this works given any intervening history containing the
installed pool. This step requires no uniformity in the band's density bound and
no uniform bound on the budget as the history grows.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real Filter Topology OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {r : Radius} {cap : ℝ} {stage stage' : Stage} {hist : Hist} {centers : Finset ℝ}
variable {q : ℕ} {P : ScaleParams}

def halfPair (r : Radius) (z : ℝ) : ℝ × ℝ :=
  (exp (z - r.inner / 2), exp (z + r.inner / 2))

def boostBand (hp : Pool r cap stage hist centers) : Band where
  intervals := centers.image (halfPair r)
  pos i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_pos _
  lt i hi := by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hi
    exact exp_lt_exp.mpr (by linarith [r.inner_pos])
  separated i hi j hj hne := by
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hj
    have hap := hp.apart hz hy (fun e => hne (congrArg _ e))
    rcases le_abs.mp hap with h | h
    · exact Or.inr (exp_le_exp.mpr (by linarith [r.inner_pos]))
    · exact Or.inl (exp_le_exp.mpr (by linarith [r.inner_pos]))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Seed
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.S_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Seeding the high sensors

Use prime excess to add the first-stage batches together, as a single block. One
center for each logarithmic midpoint of an interval of `H`, shifted back by `log X`.
This is the only stage that needs an explicit bound on the budget of the prior history.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High

open Real OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ} {P : ScaleParams} (s : Scale q P)

def empty : Band := ⟨∅, by simp, by simp, by simp⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_Low_Accounts
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low sensor accounts

Envelope allowances for two comparisons, per low signal:

* Cost of installing its sensors (`install`).
* Loss from lowering all its sensors at once (`lower`), used to bound
  archimedean expenses. This uses the angular budget.

We also bound the entropy error per low signal.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution

open MeasureTheory Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

/-! ### Excess over cell support -/

def excess (C : Cell) (u : ℝ) (P : Plane) : ℝ :=
  max (u * P 0 - C.support P) 0

def mass (C : Cell) (u : ℝ) : ℝ :=
  ∫ P, excess C u P ∂angular

/-! ### Restricting to widened bands -/

/-! ### Installation cost -/

/-! ### Paying for a joint intercept shift -/

/-! ### Entropy error -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Chunks
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frequency bands for the high-digit low signals

One low signal per clock bit and per chunk. The dilation `l` in the tag test
selects a chunk; for that chunk, the scale condition on
the horizontal frequency forces `l * s` inside our low band, as in (a:band) of
the ERH paper. We use ratio 16 instead of 2 for the chunks.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

variable (p : Params)

@[reducible] noncomputable def ec45655_1316_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_3 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false u

@[reducible] noncomputable def ec45655_1316_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_11 :
    Real → Real :=
  fun (l : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false l

@[reducible] noncomputable def ec45655_1316_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_17 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_1316_1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec45655_1316_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_7

@[reducible] noncomputable def ec45655_1316_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) ec45655_1316_1_6

@[reducible] noncomputable def ec45655_1316_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec45655_1316_1_12

@[reducible] noncomputable def ec45655_1316_1_22 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_1316_1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec45655_1316_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) ec45655_1316_1_4

@[reducible] noncomputable def ec45655_1316_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec45655_1316_1_5

@[reducible] noncomputable def ec45655_1316_1_27 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_1316_1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec45655_1316_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_1316_1_2

@[reducible] noncomputable def ec45655_1316_1_29 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) (ec45655_1316_1_14 i)

@[reducible] noncomputable def ec45655_1316_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_28

@[reducible] noncomputable def ec45655_1316_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_26

@[reducible] noncomputable def ec45655_1316_1_32 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ Real.exp (ec45655_1316_1_17 p)

@[reducible] noncomputable def ec45655_1316_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) ec45655_1316_1_16

@[reducible] noncomputable def ec45655_1316_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec45655_1316_1_13

@[reducible] noncomputable def ec45655_1316_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_26

@[reducible] noncomputable def ec45655_1316_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_28

@[reducible] noncomputable def ec45655_1316_1_38 :
    Nat :=
  ec45655_1316_1_30 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) ec45655_1316_1_19

@[reducible] noncomputable def ec45655_1316_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_18

@[reducible] noncomputable def ec45655_1316_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec45655_1316_1_20

@[reducible] noncomputable def ec45655_1316_1_42 :
    Nat :=
  ec45655_1316_1_31 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) ec45655_1316_1_23

@[reducible] noncomputable def ec45655_1316_1_45 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec45655_1316_1_22 p)

@[reducible] noncomputable def ec45655_1316_1_46 :
    Nat :=
  ec45655_1316_1_36 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec45655_1316_1_35

@[reducible] noncomputable def ec45655_1316_1_49 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec45655_1316_1_32 p)

@[reducible] noncomputable def ec45655_1316_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_44

@[reducible] noncomputable def ec45655_1316_1_52 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_41

@[reducible] noncomputable def ec45655_1316_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_44

@[reducible] noncomputable def ec45655_1316_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_41

@[reducible] noncomputable def ec45655_1316_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_39

@[reducible] noncomputable def ec45655_1316_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec45655_1316_1_35

@[reducible] noncomputable def ec45655_1316_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_39

@[reducible] noncomputable def ec45655_1316_1_58 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_1316_1_42

@[reducible] noncomputable def ec45655_1316_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_40

@[reducible] noncomputable def ec45655_1316_1_60 :
    Nat :=
  ec45655_1316_1_54 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_61 :
    Nat :=
  ec45655_1316_1_57 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_62 :
    Nat :=
  ec45655_1316_1_55 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_63 :
    Nat :=
  ec45655_1316_1_52 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_64 :
    Nat :=
  ec45655_1316_1_30 ec45655_1316_1_2

@[reducible] noncomputable def ec45655_1316_1_65 :
    Nat :=
  ec45655_1316_1_50 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_66 :
    Nat :=
  ec45655_1316_1_37 ec45655_1316_1_2

@[reducible] noncomputable def ec45655_1316_1_67 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec45655_1316_1_46

@[reducible] noncomputable def ec45655_1316_1_68 :
    Nat :=
  ec45655_1316_1_53 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_69 :
    Nat :=
  ec45655_1316_1_31 ec45655_1316_1_5

@[reducible] noncomputable def ec45655_1316_1_71 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3104) (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3104))

@[reducible] noncomputable def ec45655_1316_1_72 :
    Nat :=
  Nat.mul (nat_lit 16) ec45655_1316_1_66

@[reducible] noncomputable def ec45655_1316_1_73 :
    Nat :=
  ec45655_1316_1_53 ec45655_1316_1_4

@[reducible] noncomputable def ec45655_1316_1_74 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec45655_1316_1_75 :
    Nat :=
  ec45655_1316_1_57 ec45655_1316_1_6

@[reducible] noncomputable def ec45655_1316_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_59

@[reducible] noncomputable def ec45655_1316_1_77 :
    Nat :=
  ec45655_1316_1_52 ec45655_1316_1_12

@[reducible] noncomputable def ec45655_1316_1_78 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_1316_1_64

@[reducible] noncomputable def ec45655_1316_1_79 :
    Nat :=
  Nat.mul (nat_lit 69) ec45655_1316_1_62

@[reducible] noncomputable def ec45655_1316_1_80 :
    Nat :=
  Nat.mul (nat_lit 69) ec45655_1316_1_63

@[reducible] noncomputable def ec45655_1316_1_81 :
    Nat :=
  ec45655_1316_1_50 ec45655_1316_1_4

@[reducible] noncomputable def ec45655_1316_1_82 :
    Nat :=
  Nat.mul (nat_lit 69) ec45655_1316_1_65

@[reducible] noncomputable def ec45655_1316_1_83 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 476) (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 476))

@[reducible] noncomputable def ec45655_1316_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec45655_1316_1_86 :
    Nat :=
  ec45655_1316_1_55 ec45655_1316_1_6

@[reducible] noncomputable def ec45655_1316_1_87 :
    Nat :=
  ec45655_1316_1_54 ec45655_1316_1_12

@[reducible] noncomputable def ec45655_1316_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) (nat_lit 1) ec45655_1316_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 76001704))

@[reducible] noncomputable def ec45655_1316_1_89 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec45655_1316_1_58

@[reducible] noncomputable def ec45655_1316_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_76

@[reducible] noncomputable def ec45655_1316_1_91 :
    Nat :=
  ec45655_1316_1_53 ec45655_1316_1_23

@[reducible] noncomputable def ec45655_1316_1_92 :
    Nat :=
  ec45655_1316_1_55 ec45655_1316_1_19

@[reducible] noncomputable def ec45655_1316_1_93 :
    Nat :=
  ec45655_1316_1_52 ec45655_1316_1_20

@[reducible] noncomputable def ec45655_1316_1_94 :
    Nat :=
  Nat.mul (nat_lit 100) ec45655_1316_1_87

@[reducible] noncomputable def ec45655_1316_1_95 :
    Nat :=
  ec45655_1316_1_57 ec45655_1316_1_19

@[reducible] noncomputable def ec45655_1316_1_96 :
    Nat :=
  ec45655_1316_1_54 ec45655_1316_1_20

@[reducible] noncomputable def ec45655_1316_1_97 :
    Nat :=
  ec45655_1316_1_50 ec45655_1316_1_23

@[reducible] noncomputable def ec45655_1316_1_98 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec45655_1316_1_78

@[reducible] noncomputable def ec45655_1316_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_90

@[reducible] noncomputable def ec45655_1316_1_100 :
    Nat :=
  Nat.mul (nat_lit 25) ec45655_1316_1_95

@[reducible] noncomputable def ec45655_1316_1_101 :
    Nat :=
  Nat.mul (nat_lit 4) ec45655_1316_1_97

@[reducible] noncomputable def ec45655_1316_1_102 :
    Nat :=
  Nat.mul (nat_lit 100) ec45655_1316_1_91

@[reducible] noncomputable def ec45655_1316_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_99

@[reducible] noncomputable def ec45655_1316_1_105 :
    Nat :=
  Nat.add ec45655_1316_1_67 ec45655_1316_1_69

@[reducible] noncomputable def ec45655_1316_1_106 :
    Nat :=
  Nat.add ec45655_1316_1_72 ec45655_1316_1_38

@[reducible] noncomputable def ec45655_1316_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_104

@[reducible] noncomputable def ec45655_1316_1_109 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) ec45655_1316_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3104) ec45655_1316_1_4 ec45655_1316_1_16 ec45655_1316_1_71

@[reducible] noncomputable def ec45655_1316_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_107

@[reducible] noncomputable def ec45655_1316_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec45655_1316_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec45655_1316_1_108

@[reducible] noncomputable def ec45655_1316_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) ec45655_1316_1_112

@[reducible] noncomputable def ec45655_1316_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_110

@[reducible] noncomputable def ec45655_1316_1_117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) (nat_lit 1) ec45655_1316_1_108 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68))

@[reducible] noncomputable def ec45655_1316_1_119 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec45655_1316_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec45655_1316_1_5 ec45655_1316_1_51 ec45655_1316_1_85

@[reducible] noncomputable def ec45655_1316_1_120 :
    Real → Real → Real :=
  fun (u l : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec45655_1316_1_114 u l)

@[reducible] noncomputable def ec45655_1316_1_121 :
    Nat :=
  Nat.add ec45655_1316_1_77 ec45655_1316_1_96

@[reducible] noncomputable def ec45655_1316_1_122 :
    Nat :=
  Nat.add ec45655_1316_1_92 ec45655_1316_1_75

@[reducible] noncomputable def ec45655_1316_1_123 :
    Nat :=
  Nat.add ec45655_1316_1_80 ec45655_1316_1_94

@[reducible] noncomputable def ec45655_1316_1_124 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_116

@[reducible] noncomputable def ec45655_1316_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_1316_1_124

@[reducible] noncomputable def ec45655_1316_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_1316_1_124

@[reducible] noncomputable def ec45655_1316_1_127 :
    Nat :=
  ec45655_1316_1_126 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_128 :
    Nat :=
  Nat.add ec45655_1316_1_82 ec45655_1316_1_102

@[reducible] noncomputable def ec45655_1316_1_129 :
    Nat :=
  ec45655_1316_1_125 (nat_lit 1)

@[reducible] noncomputable def ec45655_1316_1_130 :
    Nat :=
  Nat.add ec45655_1316_1_79 ec45655_1316_1_100

@[reducible] noncomputable def ec45655_1316_1_131 :
    Nat :=
  Nat.add ec45655_1316_1_101 ec45655_1316_1_73

@[reducible] noncomputable def ec45655_1316_1_132 :
    Nat :=
  ec45655_1316_1_1 ec45655_1316_1_121

@[reducible] noncomputable def ec45655_1316_1_133 :
    Nat :=
  ec45655_1316_1_10 ec45655_1316_1_122

@[reducible] noncomputable def ec45655_1316_1_134 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_7

@[reducible] noncomputable def ec45655_1316_1_135 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_1316_1_129

@[reducible] noncomputable def ec45655_1316_1_136 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_7

@[reducible] noncomputable def ec45655_1316_1_137 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec45655_1316_1_127

@[reducible] noncomputable def ec45655_1316_1_138 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec45655_1316_1_128

@[reducible] noncomputable def ec45655_1316_1_139 :
    Nat :=
  ec45655_1316_1_1 ec45655_1316_1_131

@[reducible] noncomputable def ec45655_1316_1_141 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_1316_1_26 ec45655_1316_1_119

@[reducible] noncomputable def ec45655_1316_1_142 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_18

@[reducible] noncomputable def ec45655_1316_1_143 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_18

@[reducible] noncomputable def ec45655_1316_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3104) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3104) ec45655_1316_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3104) ec45655_1316_1_23 ec45655_1316_1_13 ec45655_1316_1_109

@[reducible] noncomputable def ec45655_1316_1_147 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18999999)) ec45655_1316_1_135

@[reducible] noncomputable def ec45655_1316_1_148 :
    Nat → Real :=
  fun (i : Nat) ↦ ec45655_1316_1_84 i ec45655_1316_1_112

@[reducible] noncomputable def ec45655_1316_1_149 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_40

@[reducible] noncomputable def ec45655_1316_1_150 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_40

@[reducible] noncomputable def ec45655_1316_1_151 :
    Nat :=
  Nat.mul (nat_lit 25) ec45655_1316_1_142

@[reducible] noncomputable def ec45655_1316_1_153 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec45655_1316_1_148 i)

@[reducible] noncomputable def ec45655_1316_1_154 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_59

@[reducible] noncomputable def ec45655_1316_1_155 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_59

@[reducible] noncomputable def ec45655_1316_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_1316_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_1316_1_2 ec45655_1316_1_35 ec45655_1316_1_117

@[reducible] noncomputable def ec45655_1316_1_157 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec45655_1316_1_152 i)

@[reducible] noncomputable def ec45655_1316_1_158 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_76

@[reducible] noncomputable def ec45655_1316_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec45655_1316_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec45655_1316_1_12 ec45655_1316_1_111 ec45655_1316_1_74

@[reducible] noncomputable def ec45655_1316_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) ec45655_1316_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 476) ec45655_1316_1_6 ec45655_1316_1_112 ec45655_1316_1_83

@[reducible] noncomputable def ec45655_1316_1_161 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_76

@[reducible] noncomputable def ec45655_1316_1_162 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_90

@[reducible] noncomputable def ec45655_1316_1_163 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_90

@[reducible] noncomputable def ec45655_1316_1_168 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3104) ec45655_1316_1_44 ec45655_1316_1_146

@[reducible] noncomputable def ec45655_1316_1_171 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_99

@[reducible] noncomputable def ec45655_1316_1_172 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_99

@[reducible] noncomputable def ec45655_1316_1_174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_1316_1_28 ec45655_1316_1_156

@[reducible] noncomputable def ec45655_1316_1_178 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_104

@[reducible] noncomputable def ec45655_1316_1_179 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_104

@[reducible] noncomputable def ec45655_1316_1_180 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_107

@[reducible] noncomputable def ec45655_1316_1_181 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_107

@[reducible] noncomputable def ec45655_1316_1_182 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_110

@[reducible] noncomputable def ec45655_1316_1_183 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_110

@[reducible] noncomputable def ec45655_1316_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 476) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 476) ec45655_1316_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 476) ec45655_1316_1_19 ec45655_1316_1_16 ec45655_1316_1_160

@[reducible] noncomputable def ec45655_1316_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec45655_1316_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec45655_1316_1_20 ec45655_1316_1_13 ec45655_1316_1_159

@[reducible] noncomputable def ec45655_1316_1_186 :
    Nat :=
  ec45655_1316_1_126 ec45655_1316_1_116

@[reducible] noncomputable def ec45655_1316_1_187 :
    Nat :=
  ec45655_1316_1_125 ec45655_1316_1_116

@[reducible] noncomputable def ec45655_1316_1_188 :
    Nat :=
  Nat.mul (nat_lit 69) ec45655_1316_1_186

@[reducible] noncomputable def ec45655_1316_1_189 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_7) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_7 (ec45655_1316_1_157 i) ec45655_1316_1_88

@[reducible] noncomputable def ec45655_1316_1_193 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 476) ec45655_1316_1_39 ec45655_1316_1_184

@[reducible] noncomputable def ec45655_1316_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec45655_1316_1_41 ec45655_1316_1_185

@[reducible] noncomputable def ec45655_1316_1_204 :
    Nat :=
  Nat.add ec45655_1316_1_143 ec45655_1316_1_136

@[reducible] noncomputable def ec45655_1316_1_205 :
    Nat :=
  Nat.add ec45655_1316_1_134 ec45655_1316_1_150

@[reducible] noncomputable def ec45655_1316_1_206 :
    Nat :=
  ec45655_1316_1_10 ec45655_1316_1_204

@[reducible] noncomputable def ec45655_1316_1_207 :
    Nat :=
  ec45655_1316_1_10 ec45655_1316_1_205

@[reducible] noncomputable def ec45655_1316_1_208 :
    Nat :=
  Nat.add ec45655_1316_1_154 ec45655_1316_1_158

@[reducible] noncomputable def ec45655_1316_1_209 :
    Nat :=
  Nat.add ec45655_1316_1_155 ec45655_1316_1_158

@[reducible] noncomputable def ec45655_1316_1_210 :
    Nat :=
  Nat.add ec45655_1316_1_137 ec45655_1316_1_179

@[reducible] noncomputable def ec45655_1316_1_211 :
    Nat :=
  ec45655_1316_1_9 ec45655_1316_1_210

@[reducible] noncomputable def ec45655_1316_1_212 :
    Nat :=
  ec45655_1316_1_10 ec45655_1316_1_209

@[reducible] noncomputable def ec45655_1316_1_213 :
    Nat :=
  Nat.add ec45655_1316_1_161 ec45655_1316_1_172

@[reducible] noncomputable def ec45655_1316_1_214 :
    Nat :=
  Nat.add ec45655_1316_1_171 ec45655_1316_1_163

@[reducible] noncomputable def ec45655_1316_1_215 :
    Nat :=
  ec45655_1316_1_8 ec45655_1316_1_213

@[reducible] noncomputable def ec45655_1316_1_217 :
    Nat :=
  ec45655_1316_1_8 ec45655_1316_1_214

@[reducible] noncomputable def ec45655_1316_1_218 :
    Nat :=
  Nat.add ec45655_1316_1_188 ec45655_1316_1_151

@[reducible] noncomputable def ec45655_1316_1_219 :
    Nat :=
  Nat.add ec45655_1316_1_162 ec45655_1316_1_183

@[reducible] noncomputable def ec45655_1316_1_220 :
    Nat :=
  Nat.add ec45655_1316_1_178 ec45655_1316_1_181

@[reducible] noncomputable def ec45655_1316_1_221 :
    Nat :=
  ec45655_1316_1_8 ec45655_1316_1_219

@[reducible] noncomputable def ec45655_1316_1_222 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_18) :=
  fun (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_18 (ec45655_1316_1_148 i) (ec45655_1316_1_189 i)

@[reducible] noncomputable def ec45655_1316_1_223 :
    Nat :=
  ec45655_1316_1_9 ec45655_1316_1_220

@[reducible] noncomputable def ec45655_1316_1_224 :
    Nat :=
  Nat.add ec45655_1316_1_180 ec45655_1316_1_183

@[reducible] noncomputable def ec45655_1316_1_225 :
    Nat :=
  ec45655_1316_1_9 ec45655_1316_1_224

@[reducible] noncomputable def ec45655_1316_1_226 :
    Nat :=
  Nat.add ec45655_1316_1_182 ec45655_1316_1_187

@[reducible] noncomputable def ec45655_1316_1_227 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec45655_1316_1_226

@[reducible] noncomputable def ec45655_1316_1_228 :
    Nat :=
  Nat.add ec45655_1316_1_149 ec45655_1316_1_208

@[reducible] noncomputable def ec45655_1316_1_230 :
    Nat :=
  ec45655_1316_1_10 ec45655_1316_1_228

@[reducible] noncomputable def ec45655_1316_1_232 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_40) :=
  fun (u l : Real) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_40 (ec45655_1316_1_120 u l) (ec45655_1316_1_222 i)

@[reducible] noncomputable def ec45655_1316_1_233 :
    Nat :=
  Nat.add ec45655_1316_1_147 ec45655_1316_1_223

@[reducible] noncomputable def ec45655_1316_1_234 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_59) :=
  fun (u l : Real) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_59 (ec45655_1316_1_11 l) (ec45655_1316_1_232 u l i)

@[reducible] noncomputable def ec45655_1316_1_235 :
    Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_76) :=
  fun (u l : Real) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_76 (ec45655_1316_1_3 u) (ec45655_1316_1_234 u l i)

@[reducible] noncomputable def ec45655_1316_1_238 :
    Nat :=
  Nat.add ec45655_1316_1_212 ec45655_1316_1_218

@[reducible] noncomputable def ec45655_1316_1_239 :
    Nat :=
  Nat.add ec45655_1316_1_227 ec45655_1316_1_206

@[reducible] noncomputable def ec45655_1316_1_241 :
    Nat :=
  Nat.add ec45655_1316_1_221 ec45655_1316_1_215

@[reducible] noncomputable def ec45655_1316_1_242 :
    Nat :=
  Nat.add ec45655_1316_1_207 ec45655_1316_1_230

@[reducible] noncomputable def ec45655_1316_1_243 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_90 (ec45655_1316_1_49 p) (ec45655_1316_1_235 u l i)

@[reducible] noncomputable def ec45655_1316_1_244 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_99) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_99 (ec45655_1316_1_45 p) (ec45655_1316_1_243 p u l i)

@[reducible] noncomputable def ec45655_1316_1_245 :
    Nat :=
  Nat.add ec45655_1316_1_217 ec45655_1316_1_233

@[reducible] noncomputable def ec45655_1316_1_246 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_104) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_104 ec45655_1316_1_51 (ec45655_1316_1_244 p u l i)

@[reducible] noncomputable def ec45655_1316_1_247 :
    Nat :=
  Nat.add ec45655_1316_1_211 ec45655_1316_1_241

@[reducible] noncomputable def ec45655_1316_1_250 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_107 (ec45655_1316_1_27 p) (ec45655_1316_1_246 p u l i)

@[reducible] noncomputable def ec45655_1316_1_251 :
    Nat :=
  Nat.add ec45655_1316_1_225 ec45655_1316_1_239

@[reducible] noncomputable def ec45655_1316_1_252 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_110 (ec45655_1316_1_17 p) (ec45655_1316_1_250 p u l i)

@[reducible] noncomputable def ec45655_1316_1_253 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 76001704) ec45655_1316_1_116 (ec45655_1316_1_14 i) (ec45655_1316_1_252 p u l i)

@[reducible] noncomputable def ec45655_1316_1_256 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 76001704) ec45655_1316_1_124 (ec45655_1316_1_253 p u l i)

@[reducible] noncomputable def ec45655_1316_1_264 :
    Nat :=
  Nat.add ec45655_1316_1_242 ec45655_1316_1_238

@[reducible] noncomputable def ec45655_1316_1_267 :
    Nat :=
  Nat.add ec45655_1316_1_245 ec45655_1316_1_251

@[reducible] noncomputable def ec45655_1316_1_268 :
    Nat :=
  Nat.add ec45655_1316_1_247 ec45655_1316_1_264

@[reducible] noncomputable def ec45655_1316_1_312 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 76001704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 76001704) ec45655_1316_1_110) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Nat) ↦ ec45655_1316_1_252 p u l i

@[reducible] noncomputable def ec45655_2140_1_0 :
    Real → Real :=
  fun (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true s

@[reducible] noncomputable def ec45655_2140_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_2 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_5 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_9 :
    Real → Real :=
  fun (l : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true l

@[reducible] noncomputable def ec45655_2140_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_26 :
    Nat → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_35 :
    Real :=
  ec45655_2140_1_26 (nat_lit 4)

@[reducible] noncomputable def ec45655_2140_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_38 :
    Real :=
  ec45655_2140_1_26 (nat_lit 8)

@[reducible] noncomputable def ec45655_2140_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_40 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec45655_2140_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_43 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.chunkStart p u i

@[reducible] noncomputable def ec45655_2140_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_17

@[reducible] noncomputable def ec45655_2140_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec45655_2140_1_19

@[reducible] noncomputable def ec45655_2140_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_39

@[reducible] noncomputable def ec45655_2140_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec45655_2140_1_25

@[reducible] noncomputable def ec45655_2140_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec45655_2140_1_41

@[reducible] noncomputable def ec45655_2140_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec45655_2140_1_21

@[reducible] noncomputable def ec45655_2140_1_51 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec45655_2140_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec45655_2140_1_15

@[reducible] noncomputable def ec45655_2140_1_53 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_20 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec45655_2140_1_54 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec45655_2140_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec45655_2140_1_21

@[reducible] noncomputable def ec45655_2140_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec45655_2140_1_10

@[reducible] noncomputable def ec45655_2140_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec45655_2140_1_4

@[reducible] noncomputable def ec45655_2140_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec45655_2140_1_1

@[reducible] noncomputable def ec45655_2140_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_8

@[reducible] noncomputable def ec45655_2140_1_59 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_20 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec45655_2140_1_62 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_20 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec45655_2140_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec45655_2140_1_15

@[reducible] noncomputable def ec45655_2140_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_23

@[reducible] noncomputable def ec45655_2140_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2140_1_29

@[reducible] noncomputable def ec45655_2140_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_56

@[reducible] noncomputable def ec45655_2140_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_47

@[reducible] noncomputable def ec45655_2140_1_69 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_43 p u i)

@[reducible] noncomputable def ec45655_2140_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_56

@[reducible] noncomputable def ec45655_2140_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec45655_2140_1_29

@[reducible] noncomputable def ec45655_2140_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_55

@[reducible] noncomputable def ec45655_2140_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_47

@[reducible] noncomputable def ec45655_2140_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec45655_2140_1_29

@[reducible] noncomputable def ec45655_2140_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_63

@[reducible] noncomputable def ec45655_2140_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2140_1_33

@[reducible] noncomputable def ec45655_2140_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_49

@[reducible] noncomputable def ec45655_2140_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_55

@[reducible] noncomputable def ec45655_2140_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec45655_2140_1_29

@[reducible] noncomputable def ec45655_2140_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_49

@[reducible] noncomputable def ec45655_2140_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_63

@[reducible] noncomputable def ec45655_2140_1_87 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec45655_2140_1_43 p u i)

@[reducible] noncomputable def ec45655_2140_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec45655_2140_1_33

@[reducible] noncomputable def ec45655_2140_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_58

@[reducible] noncomputable def ec45655_2140_1_91 :
    Nat :=
  ec45655_2140_1_70 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_93 :
    Nat :=
  ec45655_2140_1_75 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_95 :
    Nat :=
  ec45655_2140_1_68 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_97 :
    Nat :=
  ec45655_2140_1_72 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_98 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_53 p)

@[reducible] noncomputable def ec45655_2140_1_99 :
    Nat :=
  ec45655_2140_1_85 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_44

@[reducible] noncomputable def ec45655_2140_1_101 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_69 p u i)

@[reducible] noncomputable def ec45655_2140_1_102 :
    Nat :=
  ec45655_2140_1_83 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_64

@[reducible] noncomputable def ec45655_2140_1_105 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) ec45655_2140_1_63 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec45655_2140_1_63

@[reducible] noncomputable def ec45655_2140_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec45655_2140_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2140_1_49

@[reducible] noncomputable def ec45655_2140_1_108 :
    Nat :=
  ec45655_2140_1_86 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_109 :
    Nat :=
  ec45655_2140_1_73 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_110 :
    Real → Real → Real :=
  fun (l s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_9 l) (ec45655_2140_1_0 s)

@[reducible] noncomputable def ec45655_2140_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec45655_2140_1_57

@[reducible] noncomputable def ec45655_2140_1_113 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_62 p)

@[reducible] noncomputable def ec45655_2140_1_115 :
    Nat :=
  ec45655_2140_1_66 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec45655_2140_1_45

@[reducible] noncomputable def ec45655_2140_1_120 :
    Nat :=
  ec45655_2140_1_82 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_123 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_59 p)

@[reducible] noncomputable def ec45655_2140_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_112

@[reducible] noncomputable def ec45655_2140_1_128 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_98 p)

@[reducible] noncomputable def ec45655_2140_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_118

@[reducible] noncomputable def ec45655_2140_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec45655_2140_1_81

@[reducible] noncomputable def ec45655_2140_1_135 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_123 p)

@[reducible] noncomputable def ec45655_2140_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_112

@[reducible] noncomputable def ec45655_2140_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_118

@[reducible] noncomputable def ec45655_2140_1_140 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2140_1_109

@[reducible] noncomputable def ec45655_2140_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_100

@[reducible] noncomputable def ec45655_2140_1_142 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) (nat_lit 1) (ec45655_2140_1_43 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72))

@[reducible] noncomputable def ec45655_2140_1_144 :
    Nat :=
  ec45655_2140_1_82 ec45655_2140_1_21

@[reducible] noncomputable def ec45655_2140_1_145 :
    Nat :=
  Nat.mul (nat_lit 1000) ec45655_2140_1_95

@[reducible] noncomputable def ec45655_2140_1_146 :
    Nat :=
  ec45655_2140_1_85 ec45655_2140_1_21

@[reducible] noncomputable def ec45655_2140_1_148 :
    Nat :=
  ec45655_2140_1_75 ec45655_2140_1_15

@[reducible] noncomputable def ec45655_2140_1_149 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2140_1_93

@[reducible] noncomputable def ec45655_2140_1_150 :
    Nat :=
  ec45655_2140_1_138 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_151 :
    Nat :=
  ec45655_2140_1_86 ec45655_2140_1_15

@[reducible] noncomputable def ec45655_2140_1_152 :
    Nat :=
  ec45655_2140_1_83 ec45655_2140_1_10

@[reducible] noncomputable def ec45655_2140_1_153 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2140_1_115

@[reducible] noncomputable def ec45655_2140_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_90

@[reducible] noncomputable def ec45655_2140_1_155 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) (nat_lit 1) (ec45655_2140_1_43 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 132))

@[reducible] noncomputable def ec45655_2140_1_157 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2140_1_120

@[reducible] noncomputable def ec45655_2140_1_158 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2140_1_102

@[reducible] noncomputable def ec45655_2140_1_159 :
    Nat :=
  ec45655_2140_1_139 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_160 :
    Nat :=
  ec45655_2140_1_73 ec45655_2140_1_25

@[reducible] noncomputable def ec45655_2140_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_103

@[reducible] noncomputable def ec45655_2140_1_162 :
    Nat :=
  ec45655_2140_1_130 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_163 :
    Nat :=
  ec45655_2140_1_124 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_165 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec45655_2140_1_91

@[reducible] noncomputable def ec45655_2140_1_166 :
    Nat :=
  Nat.mul (nat_lit 10) ec45655_2140_1_108

@[reducible] noncomputable def ec45655_2140_1_167 :
    Nat :=
  ec45655_2140_1_66 ec45655_2140_1_4

@[reducible] noncomputable def ec45655_2140_1_168 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec45655_2140_1_136

@[reducible] noncomputable def ec45655_2140_1_169 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec45655_2140_1_53 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec45655_2140_1_170 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_2 (ec45655_2140_1_53 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec45655_2140_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 291486412804))

@[reducible] noncomputable def ec45655_2140_1_173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec45655_2140_1_174 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_84 ec45655_2140_1_33

@[reducible] noncomputable def ec45655_2140_1_175 :
    Nat :=
  Nat.mul (nat_lit 16) ec45655_2140_1_150

@[reducible] noncomputable def ec45655_2140_1_176 :
    Nat :=
  Nat.mul (nat_lit 4) ec45655_2140_1_144

@[reducible] noncomputable def ec45655_2140_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_161

@[reducible] noncomputable def ec45655_2140_1_178 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_154

@[reducible] noncomputable def ec45655_2140_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec45655_2140_1_65 ec45655_2140_1_42

@[reducible] noncomputable def ec45655_2140_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_141

@[reducible] noncomputable def ec45655_2140_1_181 :
    Nat :=
  Nat.mul (nat_lit 16) ec45655_2140_1_159

@[reducible] noncomputable def ec45655_2140_1_182 :
    Nat :=
  ec45655_2140_1_138 ec45655_2140_1_1

@[reducible] noncomputable def ec45655_2140_1_183 :
    Nat :=
  ec45655_2140_1_139 ec45655_2140_1_19

@[reducible] noncomputable def ec45655_2140_1_184 :
    Nat :=
  ec45655_2140_1_124 ec45655_2140_1_1

@[reducible] noncomputable def ec45655_2140_1_185 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68))

@[reducible] noncomputable def ec45655_2140_1_186 :
    Nat :=
  Nat.mul (nat_lit 4) ec45655_2140_1_146

@[reducible] noncomputable def ec45655_2140_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) (nat_lit 1) ec45655_2140_1_81 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16784))

@[reducible] noncomputable def ec45655_2140_1_188 :
    Nat :=
  ec45655_2140_1_130 ec45655_2140_1_19

@[reducible] noncomputable def ec45655_2140_1_189 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2140_1_144

@[reducible] noncomputable def ec45655_2140_1_190 :
    Nat :=
  Nat.mul (nat_lit 8) ec45655_2140_1_152

@[reducible] noncomputable def ec45655_2140_1_191 :
    Real → Real → Real :=
  fun (l s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_147 l s)

@[reducible] noncomputable def ec45655_2140_1_193 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 (ec45655_2140_1_62 p)

@[reducible] noncomputable def ec45655_2140_1_195 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec45655_2140_1_153

@[reducible] noncomputable def ec45655_2140_1_199 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_128 p ec45655_2140_1_32

@[reducible] noncomputable def ec45655_2140_1_200 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec45655_2140_1_140

@[reducible] noncomputable def ec45655_2140_1_201 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec45655_2140_1_149

@[reducible] noncomputable def ec45655_2140_1_202 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 (ec45655_2140_1_53 p)

@[reducible] noncomputable def ec45655_2140_1_204 :
    Nat :=
  ec45655_2140_1_124 ec45655_2140_1_57

@[reducible] noncomputable def ec45655_2140_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_178

@[reducible] noncomputable def ec45655_2140_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_177

@[reducible] noncomputable def ec45655_2140_1_207 :
    Nat :=
  ec45655_2140_1_130 ec45655_2140_1_45

@[reducible] noncomputable def ec45655_2140_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_180

@[reducible] noncomputable def ec45655_2140_1_209 :
    Nat :=
  ec45655_2140_1_139 ec45655_2140_1_45

@[reducible] noncomputable def ec45655_2140_1_210 :
    Nat :=
  ec45655_2140_1_138 ec45655_2140_1_57

@[reducible] noncomputable def ec45655_2140_1_211 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec45655_2140_1_189

@[reducible] noncomputable def ec45655_2140_1_212 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_96 ec45655_2140_1_61 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec45655_2140_1_213 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 (ec45655_2140_1_59 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec45655_2140_1_214 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec45655_2140_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec45655_2140_1_19 l (ec45655_2140_1_142 p u i)

@[reducible] noncomputable def ec45655_2140_1_216 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec45655_2140_1_1) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) ec45655_2140_1_1 l (ec45655_2140_1_155 p u i)

@[reducible] noncomputable def ec45655_2140_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_205

@[reducible] noncomputable def ec45655_2140_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_208

@[reducible] noncomputable def ec45655_2140_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_206

@[reducible] noncomputable def ec45655_2140_1_221 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_213 p)

@[reducible] noncomputable def ec45655_2140_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_218

@[reducible] noncomputable def ec45655_2140_1_224 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_20 (ec45655_2140_1_212 p)

@[reducible] noncomputable def ec45655_2140_1_225 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_202 p (ec45655_2140_1_62 p)

@[reducible] noncomputable def ec45655_2140_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_219

@[reducible] noncomputable def ec45655_2140_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_217

@[reducible] noncomputable def ec45655_2140_1_228 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_193 p ec45655_2140_1_81

@[reducible] noncomputable def ec45655_2140_1_229 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_202 p ec45655_2140_1_81

@[reducible] noncomputable def ec45655_2140_1_231 :
    Nat :=
  Nat.add ec45655_2140_1_186 ec45655_2140_1_120

@[reducible] noncomputable def ec45655_2140_1_233 :
    Nat :=
  Nat.add ec45655_2140_1_97 ec45655_2140_1_190

@[reducible] noncomputable def ec45655_2140_1_234 :
    Nat :=
  Nat.add ec45655_2140_1_165 ec45655_2140_1_167

@[reducible] noncomputable def ec45655_2140_1_235 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec45655_2140_1_50

@[reducible] noncomputable def ec45655_2140_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_227

@[reducible] noncomputable def ec45655_2140_1_238 :
    Nat :=
  Nat.add ec45655_2140_1_99 ec45655_2140_1_176

@[reducible] noncomputable def ec45655_2140_1_239 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_225 p)

@[reducible] noncomputable def ec45655_2140_1_241 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_226

@[reducible] noncomputable def ec45655_2140_1_243 :
    Nat :=
  Nat.add ec45655_2140_1_166 ec45655_2140_1_148

@[reducible] noncomputable def ec45655_2140_1_244 :
    Nat :=
  Nat.add ec45655_2140_1_145 ec45655_2140_1_160

@[reducible] noncomputable def ec45655_2140_1_246 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_223

@[reducible] noncomputable def ec45655_2140_1_248 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_8 ec45655_2140_1_41 ec45655_2140_1_172

@[reducible] noncomputable def ec45655_2140_1_249 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_215 (ec45655_2140_1_53 p)

@[reducible] noncomputable def ec45655_2140_1_250 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 ec45655_2140_1_127 (ec45655_2140_1_59 p)

@[reducible] noncomputable def ec45655_2140_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_236

@[reducible] noncomputable def ec45655_2140_1_252 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_246

@[reducible] noncomputable def ec45655_2140_1_253 :
    Nat :=
  Nat.add ec45655_2140_1_162 ec45655_2140_1_183

@[reducible] noncomputable def ec45655_2140_1_254 :
    Nat :=
  Nat.add ec45655_2140_1_163 ec45655_2140_1_182

@[reducible] noncomputable def ec45655_2140_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec45655_2140_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_241

@[reducible] noncomputable def ec45655_2140_1_257 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_20 (ec45655_2140_1_235 p)

@[reducible] noncomputable def ec45655_2140_1_258 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_249 p)

@[reducible] noncomputable def ec45655_2140_1_260 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_198 (ec45655_2140_1_62 p) ec45655_2140_1_50

@[reducible] noncomputable def ec45655_2140_1_261 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_250 p)

@[reducible] noncomputable def ec45655_2140_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_251

@[reducible] noncomputable def ec45655_2140_1_265 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_96 (ec45655_2140_1_212 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec45655_2140_1_266 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_256

@[reducible] noncomputable def ec45655_2140_1_267 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_252

@[reducible] noncomputable def ec45655_2140_1_268 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec45655_2140_1_255

@[reducible] noncomputable def ec45655_2140_1_269 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_257 p)

@[reducible] noncomputable def ec45655_2140_1_270 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_260 p)

@[reducible] noncomputable def ec45655_2140_1_271 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 (ec45655_2140_1_225 p)

@[reducible] noncomputable def ec45655_2140_1_272 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 (ec45655_2140_1_224 p)

@[reducible] noncomputable def ec45655_2140_1_273 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec45655_2140_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec45655_2140_1_4 ec45655_2140_1_136 ec45655_2140_1_173

@[reducible] noncomputable def ec45655_2140_1_274 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec45655_2140_1_254

@[reducible] noncomputable def ec45655_2140_1_276 :
    Nat :=
  Nat.add ec45655_2140_1_207 ec45655_2140_1_181

@[reducible] noncomputable def ec45655_2140_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_266

@[reducible] noncomputable def ec45655_2140_1_278 :
    Nat :=
  Nat.add ec45655_2140_1_204 ec45655_2140_1_175

@[reducible] noncomputable def ec45655_2140_1_279 :
    Nat :=
  Nat.add ec45655_2140_1_184 ec45655_2140_1_210

@[reducible] noncomputable def ec45655_2140_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_267

@[reducible] noncomputable def ec45655_2140_1_281 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_5 (ec45655_2140_1_250 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec45655_2140_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_263

@[reducible] noncomputable def ec45655_2140_1_283 :
    Nat :=
  Nat.add ec45655_2140_1_188 ec45655_2140_1_209

@[reducible] noncomputable def ec45655_2140_1_285 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_20 (ec45655_2140_1_265 p)

@[reducible] noncomputable def ec45655_2140_1_286 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_282

@[reducible] noncomputable def ec45655_2140_1_287 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_280

@[reducible] noncomputable def ec45655_2140_1_289 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_277

@[reducible] noncomputable def ec45655_2140_1_290 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_285 p)

@[reducible] noncomputable def ec45655_2140_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_286

@[reducible] noncomputable def ec45655_2140_1_293 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_289

@[reducible] noncomputable def ec45655_2140_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_287

@[reducible] noncomputable def ec45655_2140_1_295 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_272 p (ec45655_2140_1_62 p)

@[reducible] noncomputable def ec45655_2140_1_296 :
    Nat :=
  Nat.add ec45655_2140_1_157 ec45655_2140_1_238

@[reducible] noncomputable def ec45655_2140_1_298 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_272 p ec45655_2140_1_81

@[reducible] noncomputable def ec45655_2140_1_299 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_113 p) (ec45655_2140_1_261 p)

@[reducible] noncomputable def ec45655_2140_1_300 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_104 ec45655_2140_1_242 (ec45655_2140_1_43 p u i)

@[reducible] noncomputable def ec45655_2140_1_301 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_202 p (ec45655_2140_1_228 p)

@[reducible] noncomputable def ec45655_2140_1_302 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_292

@[reducible] noncomputable def ec45655_2140_1_304 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_295 p)

@[reducible] noncomputable def ec45655_2140_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_293

@[reducible] noncomputable def ec45655_2140_1_308 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_198 (ec45655_2140_1_213 p) ec45655_2140_1_52

@[reducible] noncomputable def ec45655_2140_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_294

@[reducible] noncomputable def ec45655_2140_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_2140_1_56 ec45655_2140_1_273

@[reducible] noncomputable def ec45655_2140_1_311 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 ec45655_2140_1_240 (ec45655_2140_1_53 p)

@[reducible] noncomputable def ec45655_2140_1_312 :
    Nat :=
  Nat.add ec45655_2140_1_201 ec45655_2140_1_243

@[reducible] noncomputable def ec45655_2140_1_314 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_309

@[reducible] noncomputable def ec45655_2140_1_315 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_309

@[reducible] noncomputable def ec45655_2140_1_316 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_193 p (ec45655_2140_1_250 p)

@[reducible] noncomputable def ec45655_2140_1_317 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_300 p u i)

@[reducible] noncomputable def ec45655_2140_1_318 :
    Nat :=
  ec45655_2140_1_314 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_319 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_306

@[reducible] noncomputable def ec45655_2140_1_320 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_311 p)

@[reducible] noncomputable def ec45655_2140_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_302

@[reducible] noncomputable def ec45655_2140_1_322 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_308 p)

@[reducible] noncomputable def ec45655_2140_1_323 :
    Nat :=
  ec45655_2140_1_315 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_324 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_316 p)

@[reducible] noncomputable def ec45655_2140_1_326 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2140_1_318

@[reducible] noncomputable def ec45655_2140_1_327 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec45655_2140_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_51 (ec45655_2140_1_249 p) (ec45655_2140_1_170 p)

@[reducible] noncomputable def ec45655_2140_1_328 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_17

@[reducible] noncomputable def ec45655_2140_1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_319

@[reducible] noncomputable def ec45655_2140_1_330 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec45655_2140_1_21) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_54 (ec45655_2140_1_59 p) (ec45655_2140_1_281 p)

@[reducible] noncomputable def ec45655_2140_1_331 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_17

@[reducible] noncomputable def ec45655_2140_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_321

@[reducible] noncomputable def ec45655_2140_1_334 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_329

@[reducible] noncomputable def ec45655_2140_1_335 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_44

@[reducible] noncomputable def ec45655_2140_1_336 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_23 ec45655_2140_1_255 ec45655_2140_1_187

@[reducible] noncomputable def ec45655_2140_1_337 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_58 ec45655_2140_1_168 ec45655_2140_1_248

@[reducible] noncomputable def ec45655_2140_1_338 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_44

@[reducible] noncomputable def ec45655_2140_1_339 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_332

@[reducible] noncomputable def ec45655_2140_1_340 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_202 p (ec45655_2140_1_285 p)

@[reducible] noncomputable def ec45655_2140_1_342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_339

@[reducible] noncomputable def ec45655_2140_1_343 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_334

@[reducible] noncomputable def ec45655_2140_1_344 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ ec45655_2140_1_104 (ec45655_2140_1_308 p) s

@[reducible] noncomputable def ec45655_2140_1_345 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_100

@[reducible] noncomputable def ec45655_2140_1_346 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_100

@[reducible] noncomputable def ec45655_2140_1_348 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_340 p)

@[reducible] noncomputable def ec45655_2140_1_349 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_18 (ec45655_2140_1_340 p)

@[reducible] noncomputable def ec45655_2140_1_350 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_344 p s)

@[reducible] noncomputable def ec45655_2140_1_351 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_343

@[reducible] noncomputable def ec45655_2140_1_352 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_141

@[reducible] noncomputable def ec45655_2140_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_342

@[reducible] noncomputable def ec45655_2140_1_354 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_141

@[reducible] noncomputable def ec45655_2140_1_355 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_202 p (ec45655_2140_1_295 p)

@[reducible] noncomputable def ec45655_2140_1_356 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_105 (ec45655_2140_1_327 p)

@[reducible] noncomputable def ec45655_2140_1_362 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_193 p (ec45655_2140_1_298 p)

@[reducible] noncomputable def ec45655_2140_1_364 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_106 (ec45655_2140_1_330 p)

@[reducible] noncomputable def ec45655_2140_1_365 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_349 p)

@[reducible] noncomputable def ec45655_2140_1_366 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_180

@[reducible] noncomputable def ec45655_2140_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_351

@[reducible] noncomputable def ec45655_2140_1_370 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_355 p)

@[reducible] noncomputable def ec45655_2140_1_371 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_180

@[reducible] noncomputable def ec45655_2140_1_372 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_353

@[reducible] noncomputable def ec45655_2140_1_373 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_271 p (ec45655_2140_1_250 p)

@[reducible] noncomputable def ec45655_2140_1_374 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_369

@[reducible] noncomputable def ec45655_2140_1_375 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_208

@[reducible] noncomputable def ec45655_2140_1_376 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_208

@[reducible] noncomputable def ec45655_2140_1_377 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_372

@[reducible] noncomputable def ec45655_2140_1_378 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_2 (ec45655_2140_1_349 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec45655_2140_1_379 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec45655_2140_1_25) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec45655_2140_1_25 (ec45655_2140_1_311 p) (ec45655_2140_1_169 p)

@[reducible] noncomputable def ec45655_2140_1_380 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_373 p)

@[reducible] noncomputable def ec45655_2140_1_381 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_374

@[reducible] noncomputable def ec45655_2140_1_382 :
    Nat :=
  Nat.mul (nat_lit 2) ec45655_2140_1_376

@[reducible] noncomputable def ec45655_2140_1_383 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_218

@[reducible] noncomputable def ec45655_2140_1_384 :
    Nat :=
  Nat.mul (nat_lit 3) ec45655_2140_1_375

@[reducible] noncomputable def ec45655_2140_1_385 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_377

@[reducible] noncomputable def ec45655_2140_1_386 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_218

@[reducible] noncomputable def ec45655_2140_1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_385

@[reducible] noncomputable def ec45655_2140_1_389 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_223

@[reducible] noncomputable def ec45655_2140_1_390 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_223

@[reducible] noncomputable def ec45655_2140_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_381

@[reducible] noncomputable def ec45655_2140_1_393 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_391

@[reducible] noncomputable def ec45655_2140_1_394 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_388

@[reducible] noncomputable def ec45655_2140_1_395 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_258 p) (ec45655_2140_1_290 p)

@[reducible] noncomputable def ec45655_2140_1_396 :
    Nat :=
  Nat.add ec45655_2140_1_279 ec45655_2140_1_278

@[reducible] noncomputable def ec45655_2140_1_397 :
    Nat :=
  Nat.add ec45655_2140_1_283 ec45655_2140_1_276

@[reducible] noncomputable def ec45655_2140_1_398 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_246

@[reducible] noncomputable def ec45655_2140_1_399 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_246

@[reducible] noncomputable def ec45655_2140_1_401 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 132) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 132) ec45655_2140_1_57) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 132) ec45655_2140_1_57 (ec45655_2140_1_300 p u i) (ec45655_2140_1_216 p u l i)

@[reducible] noncomputable def ec45655_2140_1_402 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 72) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 72) ec45655_2140_1_45) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 72) ec45655_2140_1_45 (ec45655_2140_1_300 p u i) (ec45655_2140_1_214 p u l i)

@[reducible] noncomputable def ec45655_2140_1_403 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_252

@[reducible] noncomputable def ec45655_2140_1_404 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_394

@[reducible] noncomputable def ec45655_2140_1_405 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_393

@[reducible] noncomputable def ec45655_2140_1_406 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_252

@[reducible] noncomputable def ec45655_2140_1_408 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec45655_2140_1_47 (ec45655_2140_1_379 p)

@[reducible] noncomputable def ec45655_2140_1_411 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 (ec45655_2140_1_249 p) (ec45655_2140_1_285 p)

@[reducible] noncomputable def ec45655_2140_1_412 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_202 p (ec45655_2140_1_362 p)

@[reducible] noncomputable def ec45655_2140_1_413 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_405

@[reducible] noncomputable def ec45655_2140_1_415 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_411 p)

@[reducible] noncomputable def ec45655_2140_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_404

@[reducible] noncomputable def ec45655_2140_1_418 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_267

@[reducible] noncomputable def ec45655_2140_1_419 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_267

@[reducible] noncomputable def ec45655_2140_1_420 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_156 ec45655_2140_1_137 (ec45655_2140_1_340 p)

@[reducible] noncomputable def ec45655_2140_1_423 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_215 (ec45655_2140_1_349 p)

@[reducible] noncomputable def ec45655_2140_1_424 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_18 (ec45655_2140_1_411 p)

@[reducible] noncomputable def ec45655_2140_1_425 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec45655_2140_1_415 p)

@[reducible] noncomputable def ec45655_2140_1_426 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_413

@[reducible] noncomputable def ec45655_2140_1_427 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_280

@[reducible] noncomputable def ec45655_2140_1_428 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_280

@[reducible] noncomputable def ec45655_2140_1_429 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_416

@[reducible] noncomputable def ec45655_2140_1_430 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_423 p)

@[reducible] noncomputable def ec45655_2140_1_431 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_424 p)

@[reducible] noncomputable def ec45655_2140_1_432 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_426

@[reducible] noncomputable def ec45655_2140_1_433 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_287

@[reducible] noncomputable def ec45655_2140_1_434 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_287

@[reducible] noncomputable def ec45655_2140_1_435 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_429

@[reducible] noncomputable def ec45655_2140_1_437 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 132) ec45655_2140_1_112 (ec45655_2140_1_401 p u l i)

@[reducible] noncomputable def ec45655_2140_1_438 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 72) ec45655_2140_1_118 (ec45655_2140_1_402 p u l i)

@[reducible] noncomputable def ec45655_2140_1_439 :
    Nat :=
  ec45655_2140_1_315 ec45655_2140_1_294

@[reducible] noncomputable def ec45655_2140_1_443 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_432

@[reducible] noncomputable def ec45655_2140_1_445 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_435

@[reducible] noncomputable def ec45655_2140_1_446 :
    Nat :=
  ec45655_2140_1_314 ec45655_2140_1_294

@[reducible] noncomputable def ec45655_2140_1_452 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_443

@[reducible] noncomputable def ec45655_2140_1_453 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_445

@[reducible] noncomputable def ec45655_2140_1_454 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_452

@[reducible] noncomputable def ec45655_2140_1_455 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_453

@[reducible] noncomputable def ec45655_2140_1_456 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_455

@[reducible] noncomputable def ec45655_2140_1_457 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_454

@[reducible] noncomputable def ec45655_2140_1_459 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_156 ec45655_2140_1_81 (ec45655_2140_1_411 p)

@[reducible] noncomputable def ec45655_2140_1_460 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_456

@[reducible] noncomputable def ec45655_2140_1_461 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_456

@[reducible] noncomputable def ec45655_2140_1_462 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_457

@[reducible] noncomputable def ec45655_2140_1_463 :
    Nat :=
  ec45655_2140_1_461 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_464 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 ec45655_2140_1_81 (ec45655_2140_1_424 p)

@[reducible] noncomputable def ec45655_2140_1_465 :
    Nat :=
  ec45655_2140_1_460 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_466 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_90) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_90 (ec45655_2140_1_269 p) ec45655_2140_1_337

@[reducible] noncomputable def ec45655_2140_1_467 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_464 p)

@[reducible] noncomputable def ec45655_2140_1_468 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_8

@[reducible] noncomputable def ec45655_2140_1_469 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec45655_2140_1_465

@[reducible] noncomputable def ec45655_2140_1_470 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_462

@[reducible] noncomputable def ec45655_2140_1_471 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_8

@[reducible] noncomputable def ec45655_2140_1_472 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2140_1_465

@[reducible] noncomputable def ec45655_2140_1_473 :
    Nat :=
  Nat.add ec45655_2140_1_323 ec45655_2140_1_335

@[reducible] noncomputable def ec45655_2140_1_474 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_58

@[reducible] noncomputable def ec45655_2140_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_470

@[reducible] noncomputable def ec45655_2140_1_476 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_58

@[reducible] noncomputable def ec45655_2140_1_478 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25533396478)) ec45655_2140_1_472

@[reducible] noncomputable def ec45655_2140_1_479 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_5 (ec45655_2140_1_464 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec45655_2140_1_480 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2140_1_475

@[reducible] noncomputable def ec45655_2140_1_482 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2140_1_475

@[reducible] noncomputable def ec45655_2140_1_484 :
    Nat :=
  ec45655_2140_1_480 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_485 :
    Nat :=
  ec45655_2140_1_482 (nat_lit 1)

@[reducible] noncomputable def ec45655_2140_1_486 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_90

@[reducible] noncomputable def ec45655_2140_1_487 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_90

@[reducible] noncomputable def ec45655_2140_1_488 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_467 p) ec45655_2140_1_35

@[reducible] noncomputable def ec45655_2140_1_489 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2140_1_485

@[reducible] noncomputable def ec45655_2140_1_490 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_23

@[reducible] noncomputable def ec45655_2140_1_491 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_23

@[reducible] noncomputable def ec45655_2140_1_492 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_154

@[reducible] noncomputable def ec45655_2140_1_493 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_154

@[reducible] noncomputable def ec45655_2140_1_494 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_101 p u i (ec45655_2140_1_467 p)

@[reducible] noncomputable def ec45655_2140_1_495 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_64

@[reducible] noncomputable def ec45655_2140_1_496 :
    Nat :=
  Nat.mul (nat_lit 594) ec45655_2140_1_492

@[reducible] noncomputable def ec45655_2140_1_497 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_178

@[reducible] noncomputable def ec45655_2140_1_498 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_104 (ec45655_2140_1_43 p u i) (ec45655_2140_1_459 p)

@[reducible] noncomputable def ec45655_2140_1_499 :
    Nat :=
  Nat.mul (nat_lit 594) ec45655_2140_1_490

@[reducible] noncomputable def ec45655_2140_1_500 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_178

@[reducible] noncomputable def ec45655_2140_1_501 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_64

@[reducible] noncomputable def ec45655_2140_1_502 :
    Nat :=
  ec45655_2140_1_12 ec45655_2140_1_489

@[reducible] noncomputable def ec45655_2140_1_503 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_103

@[reducible] noncomputable def ec45655_2140_1_504 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_205

@[reducible] noncomputable def ec45655_2140_1_505 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 ec45655_2140_1_237 (ec45655_2140_1_420 p)

@[reducible] noncomputable def ec45655_2140_1_506 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_498 p u i)

@[reducible] noncomputable def ec45655_2140_1_507 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_205

@[reducible] noncomputable def ec45655_2140_1_508 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_103

@[reducible] noncomputable def ec45655_2140_1_509 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_161

@[reducible] noncomputable def ec45655_2140_1_510 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_217

@[reducible] noncomputable def ec45655_2140_1_511 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_161

@[reducible] noncomputable def ec45655_2140_1_512 :
    Nat :=
  Nat.add ec45655_2140_1_328 ec45655_2140_1_386

@[reducible] noncomputable def ec45655_2140_1_513 :
    Nat :=
  Nat.add ec45655_2140_1_338 ec45655_2140_1_376

@[reducible] noncomputable def ec45655_2140_1_514 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_217

@[reducible] noncomputable def ec45655_2140_1_515 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_505 p)

@[reducible] noncomputable def ec45655_2140_1_517 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec45655_2140_1_498 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec45655_2140_1_518 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_177

@[reducible] noncomputable def ec45655_2140_1_519 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_227

@[reducible] noncomputable def ec45655_2140_1_520 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_177

@[reducible] noncomputable def ec45655_2140_1_521 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_227

@[reducible] noncomputable def ec45655_2140_1_522 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2140_1_506 p u i) ec45655_2140_1_38

@[reducible] noncomputable def ec45655_2140_1_523 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_17) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_17 (ec45655_2140_1_467 p) ec45655_2140_1_185

@[reducible] noncomputable def ec45655_2140_1_524 :
    Nat :=
  Nat.add ec45655_2140_1_345 ec45655_2140_1_382

@[reducible] noncomputable def ec45655_2140_1_525 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_236

@[reducible] noncomputable def ec45655_2140_1_526 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_236

@[reducible] noncomputable def ec45655_2140_1_527 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_206

@[reducible] noncomputable def ec45655_2140_1_528 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_206

@[reducible] noncomputable def ec45655_2140_1_529 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_64) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_64 (ec45655_2140_1_370 p) ec45655_2140_1_336

@[reducible] noncomputable def ec45655_2140_1_530 :
    Nat :=
  Nat.add ec45655_2140_1_346 ec45655_2140_1_383

@[reducible] noncomputable def ec45655_2140_1_531 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_251

@[reducible] noncomputable def ec45655_2140_1_532 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_219

@[reducible] noncomputable def ec45655_2140_1_533 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_251

@[reducible] noncomputable def ec45655_2140_1_534 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_219

@[reducible] noncomputable def ec45655_2140_1_535 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_263

@[reducible] noncomputable def ec45655_2140_1_536 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_226

@[reducible] noncomputable def ec45655_2140_1_537 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_226

@[reducible] noncomputable def ec45655_2140_1_538 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_263

@[reducible] noncomputable def ec45655_2140_1_539 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_241

@[reducible] noncomputable def ec45655_2140_1_540 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_282

@[reducible] noncomputable def ec45655_2140_1_541 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_241

@[reducible] noncomputable def ec45655_2140_1_542 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_282

@[reducible] noncomputable def ec45655_2140_1_543 :
    Nat :=
  Nat.add ec45655_2140_1_390 ec45655_2140_1_366

@[reducible] noncomputable def ec45655_2140_1_544 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_256

@[reducible] noncomputable def ec45655_2140_1_545 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_256

@[reducible] noncomputable def ec45655_2140_1_546 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_286

@[reducible] noncomputable def ec45655_2140_1_547 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_286

@[reducible] noncomputable def ec45655_2140_1_548 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_266

@[reducible] noncomputable def ec45655_2140_1_549 :
    Nat :=
  Nat.add ec45655_2140_1_446 ec45655_2140_1_331

@[reducible] noncomputable def ec45655_2140_1_550 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_292

@[reducible] noncomputable def ec45655_2140_1_551 :
    Nat :=
  Nat.mul (nat_lit 65536) ec45655_2140_1_546

@[reducible] noncomputable def ec45655_2140_1_552 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_292

@[reducible] noncomputable def ec45655_2140_1_553 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_266

@[reducible] noncomputable def ec45655_2140_1_554 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_104 (ec45655_2140_1_459 p) ec45655_2140_1_262

@[reducible] noncomputable def ec45655_2140_1_555 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_302

@[reducible] noncomputable def ec45655_2140_1_556 :
    Nat :=
  Nat.add ec45655_2140_1_352 ec45655_2140_1_427

@[reducible] noncomputable def ec45655_2140_1_557 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_302

@[reducible] noncomputable def ec45655_2140_1_558 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_277

@[reducible] noncomputable def ec45655_2140_1_559 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_277

@[reducible] noncomputable def ec45655_2140_1_560 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_554 p)

@[reducible] noncomputable def ec45655_2140_1_561 :
    Nat :=
  Nat.add ec45655_2140_1_384 ec45655_2140_1_399

@[reducible] noncomputable def ec45655_2140_1_562 :
    Nat → Nat :=
  Nat.add ec45655_2140_1_559

@[reducible] noncomputable def ec45655_2140_1_563 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_289

@[reducible] noncomputable def ec45655_2140_1_564 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_321

@[reducible] noncomputable def ec45655_2140_1_565 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_321

@[reducible] noncomputable def ec45655_2140_1_566 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_289

@[reducible] noncomputable def ec45655_2140_1_567 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_154) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_154 ec45655_2140_1_255 (ec45655_2140_1_466 p)

@[reducible] noncomputable def ec45655_2140_1_569 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_332

@[reducible] noncomputable def ec45655_2140_1_570 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_332

@[reducible] noncomputable def ec45655_2140_1_571 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_293

@[reducible] noncomputable def ec45655_2140_1_572 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_293

@[reducible] noncomputable def ec45655_2140_1_573 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_339

@[reducible] noncomputable def ec45655_2140_1_574 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_306

@[reducible] noncomputable def ec45655_2140_1_575 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_306

@[reducible] noncomputable def ec45655_2140_1_576 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_339

@[reducible] noncomputable def ec45655_2140_1_577 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_342

@[reducible] noncomputable def ec45655_2140_1_578 :
    Nat :=
  Nat.mul (nat_lit 500) ec45655_2140_1_576

@[reducible] noncomputable def ec45655_2140_1_579 :
    Nat :=
  Nat.add ec45655_2140_1_419 ec45655_2140_1_398

@[reducible] noncomputable def ec45655_2140_1_580 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec45655_2140_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_51 (ec45655_2140_1_423 p) (ec45655_2140_1_378 p)

@[reducible] noncomputable def ec45655_2140_1_581 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_156 (ec45655_2140_1_498 p u i) ec45655_2140_1_237

@[reducible] noncomputable def ec45655_2140_1_582 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_319

@[reducible] noncomputable def ec45655_2140_1_583 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_342

@[reducible] noncomputable def ec45655_2140_1_584 :
    Nat :=
  Nat.add ec45655_2140_1_326 ec45655_2140_1_473

@[reducible] noncomputable def ec45655_2140_1_585 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_319

@[reducible] noncomputable def ec45655_2140_1_586 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_104 (ec45655_2140_1_498 p u i) ec45655_2140_1_259

@[reducible] noncomputable def ec45655_2140_1_587 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_353

@[reducible] noncomputable def ec45655_2140_1_588 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_353

@[reducible] noncomputable def ec45655_2140_1_589 :
    Nat :=
  Nat.mul (nat_lit 40) ec45655_2140_1_583

@[reducible] noncomputable def ec45655_2140_1_590 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_329

@[reducible] noncomputable def ec45655_2140_1_591 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_329

@[reducible] noncomputable def ec45655_2140_1_592 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_586 p u i)

@[reducible] noncomputable def ec45655_2140_1_593 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_334

@[reducible] noncomputable def ec45655_2140_1_594 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_372

@[reducible] noncomputable def ec45655_2140_1_595 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_372

@[reducible] noncomputable def ec45655_2140_1_596 :
    Nat :=
  Nat.add ec45655_2140_1_403 ec45655_2140_1_428

@[reducible] noncomputable def ec45655_2140_1_597 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_334

@[reducible] noncomputable def ec45655_2140_1_598 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_377

@[reducible] noncomputable def ec45655_2140_1_599 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_343

@[reducible] noncomputable def ec45655_2140_1_600 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_377

@[reducible] noncomputable def ec45655_2140_1_601 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_343

@[reducible] noncomputable def ec45655_2140_1_603 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_105 (ec45655_2140_1_580 p)

@[reducible] noncomputable def ec45655_2140_1_607 :
    Nat :=
  Nat.add ec45655_2140_1_439 ec45655_2140_1_406

@[reducible] noncomputable def ec45655_2140_1_608 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_385

@[reducible] noncomputable def ec45655_2140_1_609 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_351

@[reducible] noncomputable def ec45655_2140_1_610 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_44) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_44 ec45655_2140_1_255 (ec45655_2140_1_523 p)

@[reducible] noncomputable def ec45655_2140_1_611 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_385

@[reducible] noncomputable def ec45655_2140_1_612 :
    Nat :=
  Nat.add ec45655_2140_1_434 ec45655_2140_1_418

@[reducible] noncomputable def ec45655_2140_1_613 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_351

@[reducible] noncomputable def ec45655_2140_1_617 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_388

@[reducible] noncomputable def ec45655_2140_1_618 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_388

@[reducible] noncomputable def ec45655_2140_1_619 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_369

@[reducible] noncomputable def ec45655_2140_1_620 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_369

@[reducible] noncomputable def ec45655_2140_1_621 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_374

@[reducible] noncomputable def ec45655_2140_1_622 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_374

@[reducible] noncomputable def ec45655_2140_1_623 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_394

@[reducible] noncomputable def ec45655_2140_1_624 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_394

@[reducible] noncomputable def ec45655_2140_1_626 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_202 p (ec45655_2140_1_581 p u i)

@[reducible] noncomputable def ec45655_2140_1_627 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2140_1_626 p u i)

@[reducible] noncomputable def ec45655_2140_1_628 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_381

@[reducible] noncomputable def ec45655_2140_1_629 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_381

@[reducible] noncomputable def ec45655_2140_1_630 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_404

@[reducible] noncomputable def ec45655_2140_1_631 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_404

@[reducible] noncomputable def ec45655_2140_1_632 :
    Nat → Nat :=
  Nat.add ec45655_2140_1_630

@[reducible] noncomputable def ec45655_2140_1_633 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_391

@[reducible] noncomputable def ec45655_2140_1_634 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_391

@[reducible] noncomputable def ec45655_2140_1_635 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_416

@[reducible] noncomputable def ec45655_2140_1_636 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_416

@[reducible] noncomputable def ec45655_2140_1_637 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_393

@[reducible] noncomputable def ec45655_2140_1_638 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_429

@[reducible] noncomputable def ec45655_2140_1_639 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_429

@[reducible] noncomputable def ec45655_2140_1_640 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_393

@[reducible] noncomputable def ec45655_2140_1_641 :
    Nat :=
  Nat.add ec45655_2140_1_512 ec45655_2140_1_354

@[reducible] noncomputable def ec45655_2140_1_642 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_405

@[reducible] noncomputable def ec45655_2140_1_643 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_405

@[reducible] noncomputable def ec45655_2140_1_644 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_435

@[reducible] noncomputable def ec45655_2140_1_645 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_435

@[reducible] noncomputable def ec45655_2140_1_646 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_100 ec45655_2140_1_41 (ec45655_2140_1_610 p)

@[reducible] noncomputable def ec45655_2140_1_647 :
    Nat :=
  Nat.mul (nat_lit 2) ec45655_2140_1_645

@[reducible] noncomputable def ec45655_2140_1_648 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_445

@[reducible] noncomputable def ec45655_2140_1_649 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_413

@[reducible] noncomputable def ec45655_2140_1_650 :
    Nat :=
  Nat.mul (nat_lit 1) ec45655_2140_1_645

@[reducible] noncomputable def ec45655_2140_1_651 :
    Nat :=
  Nat.mul (nat_lit 3) ec45655_2140_1_644

@[reducible] noncomputable def ec45655_2140_1_652 :
    Nat :=
  Nat.mul (nat_lit 6) ec45655_2140_1_644

@[reducible] noncomputable def ec45655_2140_1_653 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_413

@[reducible] noncomputable def ec45655_2140_1_654 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_445

@[reducible] noncomputable def ec45655_2140_1_656 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_103 (ec45655_2140_1_324 p) (ec45655_2140_1_529 p)

@[reducible] noncomputable def ec45655_2140_1_657 :
    Nat :=
  Nat.mul (nat_lit 256) ec45655_2140_1_648

@[reducible] noncomputable def ec45655_2140_1_658 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_426

@[reducible] noncomputable def ec45655_2140_1_659 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_453

@[reducible] noncomputable def ec45655_2140_1_660 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_453

@[reducible] noncomputable def ec45655_2140_1_661 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_426

@[reducible] noncomputable def ec45655_2140_1_662 :
    Nat :=
  Nat.mul (nat_lit 6) ec45655_2140_1_654

@[reducible] noncomputable def ec45655_2140_1_663 :
    Nat :=
  Nat.mul (nat_lit 3) ec45655_2140_1_654

@[reducible] noncomputable def ec45655_2140_1_664 :
    Nat :=
  ec45655_2140_1_460 ec45655_2140_1_455

@[reducible] noncomputable def ec45655_2140_1_665 :
    Nat :=
  ec45655_2140_1_461 ec45655_2140_1_455

@[reducible] noncomputable def ec45655_2140_1_666 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_432

@[reducible] noncomputable def ec45655_2140_1_667 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_432

@[reducible] noncomputable def ec45655_2140_1_668 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_443

@[reducible] noncomputable def ec45655_2140_1_669 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_443

@[reducible] noncomputable def ec45655_2140_1_670 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_452

@[reducible] noncomputable def ec45655_2140_1_671 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_452

@[reducible] noncomputable def ec45655_2140_1_672 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_454

@[reducible] noncomputable def ec45655_2140_1_673 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_454

@[reducible] noncomputable def ec45655_2140_1_674 :
    Nat :=
  Nat.mul (nat_lit 6) ec45655_2140_1_673

@[reducible] noncomputable def ec45655_2140_1_675 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_457

@[reducible] noncomputable def ec45655_2140_1_676 :
    Nat :=
  Nat.mul (nat_lit 4) ec45655_2140_1_672

@[reducible] noncomputable def ec45655_2140_1_677 :
    Nat :=
  Nat.mul (nat_lit 1) ec45655_2140_1_672

@[reducible] noncomputable def ec45655_2140_1_678 :
    Nat :=
  Nat.mul (nat_lit 3) ec45655_2140_1_672

@[reducible] noncomputable def ec45655_2140_1_679 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_457

@[reducible] noncomputable def ec45655_2140_1_680 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_462

@[reducible] noncomputable def ec45655_2140_1_681 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_462

@[reducible] noncomputable def ec45655_2140_1_682 :
    Nat :=
  ec45655_2140_1_482 ec45655_2140_1_470

@[reducible] noncomputable def ec45655_2140_1_683 :
    Nat :=
  ec45655_2140_1_480 ec45655_2140_1_470

@[reducible] noncomputable def ec45655_2140_1_684 :
    Nat :=
  Nat.mul (nat_lit 6) ec45655_2140_1_683

@[reducible] noncomputable def ec45655_2140_1_685 :
    Nat :=
  Nat.add ec45655_2140_1_463 ec45655_2140_1_493

@[reducible] noncomputable def ec45655_2140_1_686 :
    Nat :=
  Nat.mul (nat_lit 256) ec45655_2140_1_682

@[reducible] noncomputable def ec45655_2140_1_687 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_178) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_178 (ec45655_2140_1_320 p) (ec45655_2140_1_567 p)

@[reducible] noncomputable def ec45655_2140_1_689 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25534445055)) ec45655_2140_1_685

@[reducible] noncomputable def ec45655_2140_1_690 :
    Nat :=
  Nat.add ec45655_2140_1_484 ec45655_2140_1_491

@[reducible] noncomputable def ec45655_2140_1_691 :
    Nat :=
  ec45655_2140_1_12 ec45655_2140_1_690

@[reducible] noncomputable def ec45655_2140_1_692 :
    Nat :=
  Nat.add ec45655_2140_1_526 ec45655_2140_1_465

@[reducible] noncomputable def ec45655_2140_1_693 :
    Nat :=
  Nat.add ec45655_2140_1_433 ec45655_2140_1_549

@[reducible] noncomputable def ec45655_2140_1_694 :
    Nat :=
  Nat.add ec45655_2140_1_519 ec45655_2140_1_474

@[reducible] noncomputable def ec45655_2140_1_695 :
    Nat :=
  Nat.add ec45655_2140_1_525 ec45655_2140_1_469

@[reducible] noncomputable def ec45655_2140_1_696 :
    Nat :=
  Nat.add ec45655_2140_1_371 ec45655_2140_1_612

@[reducible] noncomputable def ec45655_2140_1_697 :
    Nat :=
  Nat.add ec45655_2140_1_596 ec45655_2140_1_389

@[reducible] noncomputable def ec45655_2140_1_698 :
    Nat :=
  ec45655_2140_1_16 ec45655_2140_1_694

@[reducible] noncomputable def ec45655_2140_1_699 :
    Nat :=
  Nat.add ec45655_2140_1_471 ec45655_2140_1_538

@[reducible] noncomputable def ec45655_2140_1_700 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_161) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_161 (ec45655_2140_1_261 p) (ec45655_2140_1_656 p)

@[reducible] noncomputable def ec45655_2140_1_701 :
    Nat :=
  Nat.add ec45655_2140_1_520 ec45655_2140_1_501

@[reducible] noncomputable def ec45655_2140_1_702 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_699

@[reducible] noncomputable def ec45655_2140_1_704 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_701

@[reducible] noncomputable def ec45655_2140_1_705 :
    Nat :=
  Nat.add ec45655_2140_1_513 ec45655_2140_1_524

@[reducible] noncomputable def ec45655_2140_1_706 :
    Nat :=
  Nat.add ec45655_2140_1_527 ec45655_2140_1_511

@[reducible] noncomputable def ec45655_2140_1_709 :
    Nat :=
  Nat.add ec45655_2140_1_510 ec45655_2140_1_535

@[reducible] noncomputable def ec45655_2140_1_710 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec45655_2140_1_21) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_54 (ec45655_2140_1_554 p) (ec45655_2140_1_479 p)

@[reducible] noncomputable def ec45655_2140_1_711 :
    Nat :=
  Nat.add ec45655_2140_1_569 ec45655_2140_1_486

@[reducible] noncomputable def ec45655_2140_1_712 :
    Nat :=
  ec45655_2140_1_22 ec45655_2140_1_711

@[reducible] noncomputable def ec45655_2140_1_714 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2140_1_106 (ec45655_2140_1_710 p)

@[reducible] noncomputable def ec45655_2140_1_716 :
    Nat :=
  Nat.add ec45655_2140_1_507 ec45655_2140_1_565

@[reducible] noncomputable def ec45655_2140_1_720 :
    Nat :=
  Nat.add ec45655_2140_1_600 ec45655_2140_1_471

@[reducible] noncomputable def ec45655_2140_1_721 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_716

@[reducible] noncomputable def ec45655_2140_1_722 :
    Nat :=
  Nat.add ec45655_2140_1_530 ec45655_2140_1_561

@[reducible] noncomputable def ec45655_2140_1_723 :
    Nat :=
  Nat.add ec45655_2140_1_534 ec45655_2140_1_558

@[reducible] noncomputable def ec45655_2140_1_724 :
    Nat :=
  Nat.add ec45655_2140_1_487 ec45655_2140_1_600

@[reducible] noncomputable def ec45655_2140_1_725 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_723

@[reducible] noncomputable def ec45655_2140_1_726 :
    Nat :=
  ec45655_2140_1_22 ec45655_2140_1_724

@[reducible] noncomputable def ec45655_2140_1_727 :
    Nat :=
  Nat.add ec45655_2140_1_590 ec45655_2140_1_509

@[reducible] noncomputable def ec45655_2140_1_728 :
    Nat :=
  Nat.add ec45655_2140_1_587 ec45655_2140_1_514

@[reducible] noncomputable def ec45655_2140_1_729 :
    Nat :=
  Nat.add ec45655_2140_1_497 ec45655_2140_1_608

@[reducible] noncomputable def ec45655_2140_1_730 :
    Nat :=
  Nat.add ec45655_2140_1_476 ec45655_2140_1_631

@[reducible] noncomputable def ec45655_2140_1_732 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_728

@[reducible] noncomputable def ec45655_2140_1_733 :
    Nat :=
  Nat.add ec45655_2140_1_575 ec45655_2140_1_536

@[reducible] noncomputable def ec45655_2140_1_734 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec45655_2140_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec45655_2140_1_10 (ec45655_2140_1_586 p u i) (ec45655_2140_1_517 p u i)

@[reducible] noncomputable def ec45655_2140_1_735 :
    Nat :=
  ec45655_2140_1_16 ec45655_2140_1_730

@[reducible] noncomputable def ec45655_2140_1_736 :
    Nat :=
  ec45655_2140_1_7 ec45655_2140_1_729

@[reducible] noncomputable def ec45655_2140_1_737 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_733

@[reducible] noncomputable def ec45655_2140_1_738 :
    Nat :=
  Nat.add ec45655_2140_1_557 ec45655_2140_1_564

@[reducible] noncomputable def ec45655_2140_1_739 :
    Nat :=
  Nat.add ec45655_2140_1_468 ec45655_2140_1_647

@[reducible] noncomputable def ec45655_2140_1_740 :
    Nat :=
  Nat.add ec45655_2140_1_553 ec45655_2140_1_572

@[reducible] noncomputable def ec45655_2140_1_741 :
    Nat :=
  Nat.add ec45655_2140_1_593 ec45655_2140_1_532

@[reducible] noncomputable def ec45655_2140_1_742 :
    Nat :=
  Nat.add ec45655_2140_1_585 ec45655_2140_1_539

@[reducible] noncomputable def ec45655_2140_1_743 :
    Nat :=
  ec45655_2140_1_562 ec45655_2140_1_566

@[reducible] noncomputable def ec45655_2140_1_745 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_741

@[reducible] noncomputable def ec45655_2140_1_746 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 131071)) ec45655_2140_1_739

@[reducible] noncomputable def ec45655_2140_1_747 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_740

@[reducible] noncomputable def ec45655_2140_1_748 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec45655_2140_1_55 (ec45655_2140_1_734 p u i)

@[reducible] noncomputable def ec45655_2140_1_749 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_742

@[reducible] noncomputable def ec45655_2140_1_752 :
    Nat :=
  Nat.add ec45655_2140_1_492 ec45655_2140_1_645

@[reducible] noncomputable def ec45655_2140_1_753 :
    Nat :=
  Nat.add ec45655_2140_1_495 ec45655_2140_1_643

@[reducible] noncomputable def ec45655_2140_1_754 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7690190847)) ec45655_2140_1_752

@[reducible] noncomputable def ec45655_2140_1_755 :
    Nat :=
  ec45655_2140_1_562 ec45655_2140_1_591

@[reducible] noncomputable def ec45655_2140_1_756 :
    Nat :=
  Nat.add ec45655_2140_1_589 ec45655_2140_1_555

@[reducible] noncomputable def ec45655_2140_1_757 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_753

@[reducible] noncomputable def ec45655_2140_1_758 :
    Nat :=
  Nat.add ec45655_2140_1_496 ec45655_2140_1_657

@[reducible] noncomputable def ec45655_2140_1_759 :
    Nat :=
  Nat.add ec45655_2140_1_578 ec45655_2140_1_570

@[reducible] noncomputable def ec45655_2140_1_760 :
    Nat :=
  ec45655_2140_1_632 ec45655_2140_1_531

@[reducible] noncomputable def ec45655_2140_1_761 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_756

@[reducible] noncomputable def ec45655_2140_1_763 :
    Nat :=
  Nat.add ec45655_2140_1_574 ec45655_2140_1_582

@[reducible] noncomputable def ec45655_2140_1_764 :
    Nat :=
  ec45655_2140_1_22 ec45655_2140_1_759

@[reducible] noncomputable def ec45655_2140_1_765 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 30040831)) ec45655_2140_1_758

@[reducible] noncomputable def ec45655_2140_1_766 :
    Nat :=
  Nat.add ec45655_2140_1_673 ec45655_2140_1_491

@[reducible] noncomputable def ec45655_2140_1_767 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 383)) ec45655_2140_1_766

@[reducible] noncomputable def ec45655_2140_1_768 :
    Nat :=
  Nat.add ec45655_2140_1_594 ec45655_2140_1_588

@[reducible] noncomputable def ec45655_2140_1_769 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_177 (ec45655_2140_1_380 p) (ec45655_2140_1_700 p)

@[reducible] noncomputable def ec45655_2140_1_770 :
    Nat :=
  Nat.add ec45655_2140_1_607 ec45655_2140_1_584

@[reducible] noncomputable def ec45655_2140_1_771 :
    Nat :=
  Nat.add ec45655_2140_1_652 ec45655_2140_1_542

@[reducible] noncomputable def ec45655_2140_1_772 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_768

@[reducible] noncomputable def ec45655_2140_1_773 :
    Nat :=
  Nat.add ec45655_2140_1_641 ec45655_2140_1_556

@[reducible] noncomputable def ec45655_2140_1_774 :
    Nat :=
  Nat.add ec45655_2140_1_681 ec45655_2140_1_503

@[reducible] noncomputable def ec45655_2140_1_775 :
    Nat :=
  Nat.add ec45655_2140_1_662 ec45655_2140_1_540

@[reducible] noncomputable def ec45655_2140_1_776 :
    Nat :=
  Nat.add ec45655_2140_1_651 ec45655_2140_1_552

@[reducible] noncomputable def ec45655_2140_1_777 :
    Nat :=
  ec45655_2140_1_632 ec45655_2140_1_573

@[reducible] noncomputable def ec45655_2140_1_778 :
    Nat :=
  Nat.add ec45655_2140_1_499 ec45655_2140_1_686

@[reducible] noncomputable def ec45655_2140_1_779 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_774

@[reducible] noncomputable def ec45655_2140_1_780 :
    Nat :=
  ec45655_2140_1_16 ec45655_2140_1_775

@[reducible] noncomputable def ec45655_2140_1_781 :
    Nat :=
  Nat.add ec45655_2140_1_598 ec45655_2140_1_611

@[reducible] noncomputable def ec45655_2140_1_782 :
    Nat :=
  Nat.add ec45655_2140_1_544 ec45655_2140_1_666

@[reducible] noncomputable def ec45655_2140_1_783 :
    Nat :=
  Nat.add ec45655_2140_1_663 ec45655_2140_1_550

@[reducible] noncomputable def ec45655_2140_1_784 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1277886463)) ec45655_2140_1_777

@[reducible] noncomputable def ec45655_2140_1_785 :
    Nat :=
  Nat.add ec45655_2140_1_692 ec45655_2140_1_478

@[reducible] noncomputable def ec45655_2140_1_786 :
    Nat :=
  ec45655_2140_1_7 ec45655_2140_1_783

@[reducible] noncomputable def ec45655_2140_1_787 :
    Nat :=
  Nat.add ec45655_2140_1_613 ec45655_2140_1_621

@[reducible] noncomputable def ec45655_2140_1_788 :
    Nat :=
  Nat.add ec45655_2140_1_618 ec45655_2140_1_623

@[reducible] noncomputable def ec45655_2140_1_790 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_141 (ec45655_2140_1_560 p) (ec45655_2140_1_646 p)

@[reducible] noncomputable def ec45655_2140_1_791 :
    Nat :=
  Nat.add ec45655_2140_1_573 ec45655_2140_1_664

@[reducible] noncomputable def ec45655_2140_1_793 :
    Nat :=
  Nat.add ec45655_2140_1_558 ec45655_2140_1_679

@[reducible] noncomputable def ec45655_2140_1_794 :
    Nat :=
  Nat.add ec45655_2140_1_649 ec45655_2140_1_599

@[reducible] noncomputable def ec45655_2140_1_795 :
    Nat :=
  Nat.add ec45655_2140_1_631 ec45655_2140_1_635

@[reducible] noncomputable def ec45655_2140_1_796 :
    Nat :=
  Nat.add ec45655_2140_1_624 ec45655_2140_1_638

@[reducible] noncomputable def ec45655_2140_1_797 :
    Nat :=
  Nat.add ec45655_2140_1_633 ec45655_2140_1_629

@[reducible] noncomputable def ec45655_2140_1_801 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_796

@[reducible] noncomputable def ec45655_2140_1_802 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_797

@[reducible] noncomputable def ec45655_2140_1_803 :
    Nat :=
  Nat.add ec45655_2140_1_666 ec45655_2140_1_622

@[reducible] noncomputable def ec45655_2140_1_804 :
    Nat :=
  Nat.add ec45655_2140_1_640 ec45655_2140_1_642

@[reducible] noncomputable def ec45655_2140_1_805 :
    Nat :=
  Nat.add ec45655_2140_1_628 ec45655_2140_1_658

@[reducible] noncomputable def ec45655_2140_1_806 :
    Nat :=
  Nat.add ec45655_2140_1_601 ec45655_2140_1_676

@[reducible] noncomputable def ec45655_2140_1_807 :
    Nat :=
  Nat.add ec45655_2140_1_543 ec45655_2140_1_697

@[reducible] noncomputable def ec45655_2140_1_808 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_804

@[reducible] noncomputable def ec45655_2140_1_809 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_805

@[reducible] noncomputable def ec45655_2140_1_810 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_803

@[reducible] noncomputable def ec45655_2140_1_811 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_206 (ec45655_2140_1_239 p) (ec45655_2140_1_769 p)

@[reducible] noncomputable def ec45655_2140_1_812 :
    Nat :=
  Nat.add ec45655_2140_1_639 ec45655_2140_1_659

@[reducible] noncomputable def ec45655_2140_1_813 :
    Nat :=
  Nat.add ec45655_2140_1_551 ec45655_2140_1_695

@[reducible] noncomputable def ec45655_2140_1_814 :
    Nat :=
  Nat.add ec45655_2140_1_709 ec45655_2140_1_504

@[reducible] noncomputable def ec45655_2140_1_815 :
    Nat :=
  Nat.add ec45655_2140_1_706 ec45655_2140_1_518

@[reducible] noncomputable def ec45655_2140_1_816 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_806

@[reducible] noncomputable def ec45655_2140_1_817 :
    Nat :=
  Nat.add ec45655_2140_1_674 ec45655_2140_1_619

@[reducible] noncomputable def ec45655_2140_1_818 :
    Nat :=
  Nat.add ec45655_2140_1_650 ec45655_2140_1_648

@[reducible] noncomputable def ec45655_2140_1_819 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_814

@[reducible] noncomputable def ec45655_2140_1_820 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_815

@[reducible] noncomputable def ec45655_2140_1_821 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_812

@[reducible] noncomputable def ec45655_2140_1_822 :
    Nat :=
  Nat.add ec45655_2140_1_653 ec45655_2140_1_661

@[reducible] noncomputable def ec45655_2140_1_823 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_205) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_205 (ec45655_2140_1_560 p) (ec45655_2140_1_687 p)

@[reducible] noncomputable def ec45655_2140_1_824 :
    Nat :=
  Nat.add ec45655_2140_1_684 ec45655_2140_1_620

@[reducible] noncomputable def ec45655_2140_1_825 :
    Nat :=
  Nat.add ec45655_2140_1_637 ec45655_2140_1_679

@[reducible] noncomputable def ec45655_2140_1_826 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_824

@[reducible] noncomputable def ec45655_2140_1_827 :
    Nat :=
  Nat.add ec45655_2140_1_668 ec45655_2140_1_670

@[reducible] noncomputable def ec45655_2140_1_828 :
    Nat :=
  Nat.add ec45655_2140_1_508 ec45655_2140_1_727

@[reducible] noncomputable def ec45655_2140_1_829 :
    Nat :=
  Nat.add ec45655_2140_1_667 ec45655_2140_1_678

@[reducible] noncomputable def ec45655_2140_1_830 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_828

@[reducible] noncomputable def ec45655_2140_1_831 :
    Nat :=
  ec45655_2140_1_6 ec45655_2140_1_829

@[reducible] noncomputable def ec45655_2140_1_832 :
    Nat :=
  Nat.add ec45655_2140_1_671 ec45655_2140_1_680

@[reducible] noncomputable def ec45655_2140_1_833 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_219) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_219 ec45655_2140_1_168 (ec45655_2140_1_811 p)

@[reducible] noncomputable def ec45655_2140_1_834 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_832

@[reducible] noncomputable def ec45655_2140_1_835 :
    Nat :=
  Nat.add ec45655_2140_1_677 ec45655_2140_1_682

@[reducible] noncomputable def ec45655_2140_1_836 :
    Nat :=
  Nat.add ec45655_2140_1_760 ec45655_2140_1_500

@[reducible] noncomputable def ec45655_2140_1_837 :
    Nat :=
  ec45655_2140_1_7 ec45655_2140_1_836

@[reducible] noncomputable def ec45655_2140_1_838 :
    Nat :=
  Nat.add ec45655_2140_1_738 ec45655_2140_1_547

@[reducible] noncomputable def ec45655_2140_1_839 :
    Nat :=
  Nat.add ec45655_2140_1_755 ec45655_2140_1_528

@[reducible] noncomputable def ec45655_2140_1_840 :
    Nat :=
  Nat.add ec45655_2140_1_743 ec45655_2140_1_548

@[reducible] noncomputable def ec45655_2140_1_841 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_839

@[reducible] noncomputable def ec45655_2140_1_842 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_838

@[reducible] noncomputable def ec45655_2140_1_843 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_840

@[reducible] noncomputable def ec45655_2140_1_844 :
    Nat :=
  Nat.add ec45655_2140_1_771 ec45655_2140_1_521

@[reducible] noncomputable def ec45655_2140_1_845 :
    Nat :=
  ec45655_2140_1_16 ec45655_2140_1_844

@[reducible] noncomputable def ec45655_2140_1_847 :
    Nat :=
  Nat.add ec45655_2140_1_693 ec45655_2140_1_696

@[reducible] noncomputable def ec45655_2140_1_848 :
    Nat :=
  Nat.add ec45655_2140_1_571 ec45655_2140_1_763

@[reducible] noncomputable def ec45655_2140_1_849 :
    Nat :=
  Nat.add ec45655_2140_1_776 ec45655_2140_1_533

@[reducible] noncomputable def ec45655_2140_1_850 :
    Nat :=
  Nat.add ec45655_2140_1_665 ec45655_2140_1_720

@[reducible] noncomputable def ec45655_2140_1_851 :
    Nat :=
  ec45655_2140_1_7 ec45655_2140_1_849

@[reducible] noncomputable def ec45655_2140_1_852 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_848

@[reducible] noncomputable def ec45655_2140_1_853 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_850

@[reducible] noncomputable def ec45655_2140_1_856 :
    Nat :=
  Nat.add ec45655_2140_1_541 ec45655_2140_1_782

@[reducible] noncomputable def ec45655_2140_1_857 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_856

@[reducible] noncomputable def ec45655_2140_1_859 :
    Nat :=
  Nat.add ec45655_2140_1_689 ec45655_2140_1_712

@[reducible] noncomputable def ec45655_2140_1_860 :
    Nat :=
  Nat.add ec45655_2140_1_579 ec45655_2140_1_773

@[reducible] noncomputable def ec45655_2140_1_861 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_226) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_226 (ec45655_2140_1_317 p u i) (ec45655_2140_1_833 p)

@[reducible] noncomputable def ec45655_2140_1_862 :
    Nat :=
  Nat.add ec45655_2140_1_537 ec45655_2140_1_794

@[reducible] noncomputable def ec45655_2140_1_863 :
    Nat :=
  Nat.add ec45655_2140_1_787 ec45655_2140_1_563

@[reducible] noncomputable def ec45655_2140_1_864 :
    Nat :=
  Nat.add ec45655_2140_1_781 ec45655_2140_1_577

@[reducible] noncomputable def ec45655_2140_1_865 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_862

@[reducible] noncomputable def ec45655_2140_1_866 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_863

@[reducible] noncomputable def ec45655_2140_1_867 :
    Nat :=
  ec45655_2140_1_7 ec45655_2140_1_864

@[reducible] noncomputable def ec45655_2140_1_868 :
    Nat :=
  Nat.add ec45655_2140_1_595 ec45655_2140_1_788

@[reducible] noncomputable def ec45655_2140_1_869 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_217) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_217 (ec45655_2140_1_467 p) (ec45655_2140_1_823 p)

@[reducible] noncomputable def ec45655_2140_1_870 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_868

@[reducible] noncomputable def ec45655_2140_1_871 :
    Nat :=
  Nat.add ec45655_2140_1_705 ec45655_2140_1_722

@[reducible] noncomputable def ec45655_2140_1_872 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_180) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_180 (ec45655_2140_1_592 p u i) (ec45655_2140_1_790 p)

@[reducible] noncomputable def ec45655_2140_1_873 :
    Nat :=
  Nat.add ec45655_2140_1_545 ec45655_2140_1_825

@[reducible] noncomputable def ec45655_2140_1_874 :
    Nat :=
  Nat.add ec45655_2140_1_617 ec45655_2140_1_795

@[reducible] noncomputable def ec45655_2140_1_875 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_873

@[reducible] noncomputable def ec45655_2140_1_876 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_874

@[reducible] noncomputable def ec45655_2140_1_877 :
    Nat :=
  Nat.add ec45655_2140_1_660 ec45655_2140_1_791

@[reducible] noncomputable def ec45655_2140_1_878 :
    Nat :=
  Nat.add ec45655_2140_1_817 ec45655_2140_1_597

@[reducible] noncomputable def ec45655_2140_1_879 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_227) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_227 ec45655_2140_1_37 (ec45655_2140_1_869 p)

@[reducible] noncomputable def ec45655_2140_1_880 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_878

@[reducible] noncomputable def ec45655_2140_1_881 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_877

@[reducible] noncomputable def ec45655_2140_1_882 :
    Nat :=
  Nat.add ec45655_2140_1_822 ec45655_2140_1_609

@[reducible] noncomputable def ec45655_2140_1_883 :
    Nat :=
  Nat.add ec45655_2140_1_669 ec45655_2140_1_793

@[reducible] noncomputable def ec45655_2140_1_884 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_883

@[reducible] noncomputable def ec45655_2140_1_885 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_882

@[reducible] noncomputable def ec45655_2140_1_886 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_208 ec45655_2140_1_29 (ec45655_2140_1_872 p u i)

@[reducible] noncomputable def ec45655_2140_1_887 :
    Nat :=
  Nat.add ec45655_2140_1_843 ec45655_2140_1_502

@[reducible] noncomputable def ec45655_2140_1_888 :
    Nat :=
  Nat.add ec45655_2140_1_636 ec45655_2140_1_818

@[reducible] noncomputable def ec45655_2140_1_889 :
    Nat :=
  ec45655_2140_1_3 ec45655_2140_1_888

@[reducible] noncomputable def ec45655_2140_1_890 :
    Nat :=
  Nat.add ec45655_2140_1_702 ec45655_2140_1_780

@[reducible] noncomputable def ec45655_2140_1_891 :
    Nat :=
  Nat.add ec45655_2140_1_634 ec45655_2140_1_827

@[reducible] noncomputable def ec45655_2140_1_892 :
    Nat :=
  ec45655_2140_1_24 ec45655_2140_1_891

@[reducible] noncomputable def ec45655_2140_1_893 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_218 ec45655_2140_1_35 (ec45655_2140_1_886 p u i)

@[reducible] noncomputable def ec45655_2140_1_894 :
    Nat :=
  Nat.add ec45655_2140_1_749 ec45655_2140_1_737

@[reducible] noncomputable def ec45655_2140_1_895 :
    Nat :=
  Nat.add ec45655_2140_1_764 ec45655_2140_1_732

@[reducible] noncomputable def ec45655_2140_1_896 :
    Nat :=
  Nat.add ec45655_2140_1_691 ec45655_2140_1_809

@[reducible] noncomputable def ec45655_2140_1_897 :
    Nat :=
  Nat.add ec45655_2140_1_754 ec45655_2140_1_765

@[reducible] noncomputable def ec45655_2140_1_898 :
    Nat :=
  Nat.add ec45655_2140_1_675 ec45655_2140_1_835

@[reducible] noncomputable def ec45655_2140_1_899 :
    Nat :=
  Nat.add ec45655_2140_1_784 ec45655_2140_1_736

@[reducible] noncomputable def ec45655_2140_1_900 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_223) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_223 (ec45655_2140_1_191 l s) (ec45655_2140_1_893 p u i)

@[reducible] noncomputable def ec45655_2140_1_901 :
    Nat :=
  Nat.add ec45655_2140_1_786 ec45655_2140_1_735

@[reducible] noncomputable def ec45655_2140_1_902 :
    Nat :=
  ec45655_2140_1_6 ec45655_2140_1_898

@[reducible] noncomputable def ec45655_2140_1_903 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_236) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_236 (ec45655_2140_1_344 p s) (ec45655_2140_1_879 p)

@[reducible] noncomputable def ec45655_2140_1_904 :
    Nat :=
  Nat.add ec45655_2140_1_761 ec45655_2140_1_772

@[reducible] noncomputable def ec45655_2140_1_905 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_241) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_241 (ec45655_2140_1_515 p) (ec45655_2140_1_861 p u i)

@[reducible] noncomputable def ec45655_2140_1_906 :
    Nat :=
  Nat.add ec45655_2140_1_757 ec45655_2140_1_779

@[reducible] noncomputable def ec45655_2140_1_907 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_246) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_246 ec45655_2140_1_39 (ec45655_2140_1_900 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_908 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_251) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_251 ec45655_2140_1_30 (ec45655_2140_1_903 p s)

@[reducible] noncomputable def ec45655_2140_1_909 :
    Nat :=
  Nat.add ec45655_2140_1_821 ec45655_2140_1_746

@[reducible] noncomputable def ec45655_2140_1_911 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_252) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_252 (ec45655_2140_1_9 l) (ec45655_2140_1_907 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_912 :
    Nat :=
  Nat.add ec45655_2140_1_721 ec45655_2140_1_842

@[reducible] noncomputable def ec45655_2140_1_913 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_263) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_263 ec45655_2140_1_35 (ec45655_2140_1_908 p s)

@[reducible] noncomputable def ec45655_2140_1_914 :
    Nat :=
  Nat.add ec45655_2140_1_834 ec45655_2140_1_767

@[reducible] noncomputable def ec45655_2140_1_915 :
    Nat :=
  Nat.add ec45655_2140_1_802 ec45655_2140_1_808

@[reducible] noncomputable def ec45655_2140_1_916 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_267) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_267 ec45655_2140_1_38 (ec45655_2140_1_911 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_917 :
    Nat :=
  Nat.add ec45655_2140_1_726 ec45655_2140_1_853

@[reducible] noncomputable def ec45655_2140_1_918 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_256) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_256 (ec45655_2140_1_430 p) (ec45655_2140_1_905 p u i)

@[reducible] noncomputable def ec45655_2140_1_919 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_282) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_282 ec45655_2140_1_42 (ec45655_2140_1_913 p s)

@[reducible] noncomputable def ec45655_2140_1_920 :
    Nat :=
  Nat.add ec45655_2140_1_816 ec45655_2140_1_826

@[reducible] noncomputable def ec45655_2140_1_921 :
    Nat :=
  Nat.add ec45655_2140_1_810 ec45655_2140_1_831

@[reducible] noncomputable def ec45655_2140_1_924 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_280) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_280 (ec45655_2140_1_0 s) (ec45655_2140_1_916 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_925 :
    Nat :=
  Nat.add ec45655_2140_1_785 ec45655_2140_1_859

@[reducible] noncomputable def ec45655_2140_1_926 :
    Nat :=
  Nat.add ec45655_2140_1_725 ec45655_2140_1_884

@[reducible] noncomputable def ec45655_2140_1_927 :
    Nat :=
  Nat.add ec45655_2140_1_807 ec45655_2140_1_847

@[reducible] noncomputable def ec45655_2140_1_928 :
    Nat :=
  Nat.add ec45655_2140_1_745 ec45655_2140_1_880

@[reducible] noncomputable def ec45655_2140_1_929 :
    Nat :=
  Nat.add ec45655_2140_1_841 ec45655_2140_1_830

@[reducible] noncomputable def ec45655_2140_1_930 :
    Nat :=
  Nat.add ec45655_2140_1_770 ec45655_2140_1_871

@[reducible] noncomputable def ec45655_2140_1_931 :
    Nat :=
  Nat.add ec45655_2140_1_885 ec45655_2140_1_747

@[reducible] noncomputable def ec45655_2140_1_932 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_286) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_286 (ec45655_2140_1_350 p s) (ec45655_2140_1_919 p s)

@[reducible] noncomputable def ec45655_2140_1_933 :
    Nat :=
  Nat.add ec45655_2140_1_867 ec45655_2140_1_813

@[reducible] noncomputable def ec45655_2140_1_935 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_292 ec45655_2140_1_34 (ec45655_2140_1_932 p s)

@[reducible] noncomputable def ec45655_2140_1_936 :
    Nat :=
  Nat.add ec45655_2140_1_845 ec45655_2140_1_851

@[reducible] noncomputable def ec45655_2140_1_937 :
    Nat :=
  Nat.add ec45655_2140_1_801 ec45655_2140_1_889

@[reducible] noncomputable def ec45655_2140_1_938 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_287) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_287 (ec45655_2140_1_506 p u i) (ec45655_2140_1_924 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_939 :
    Nat :=
  Nat.add ec45655_2140_1_865 ec45655_2140_1_852

@[reducible] noncomputable def ec45655_2140_1_940 :
    Nat :=
  Nat.add ec45655_2140_1_902 ec45655_2140_1_778

@[reducible] noncomputable def ec45655_2140_1_941 :
    Nat :=
  Nat.add ec45655_2140_1_820 ec45655_2140_1_892

@[reducible] noncomputable def ec45655_2140_1_942 :
    Nat :=
  Nat.add ec45655_2140_1_876 ec45655_2140_1_837

@[reducible] noncomputable def ec45655_2140_1_943 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_266) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_266 (ec45655_2140_1_627 p u i) (ec45655_2140_1_918 p u i)

@[reducible] noncomputable def ec45655_2140_1_944 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2140_1_294) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2140_1_294 (ec45655_2140_1_69 p u i) (ec45655_2140_1_938 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_945 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_302) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_302 (ec45655_2140_1_322 p) (ec45655_2140_1_935 p s)

@[reducible] noncomputable def ec45655_2140_1_946 :
    Nat :=
  Nat.add ec45655_2140_1_875 ec45655_2140_1_857

@[reducible] noncomputable def ec45655_2140_1_947 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_277) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_277 (ec45655_2140_1_98 p) (ec45655_2140_1_943 p u i)

@[reducible] noncomputable def ec45655_2140_1_951 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2140_1_309 (ec45655_2140_1_944 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_959 :
    Nat :=
  Nat.add ec45655_2140_1_881 ec45655_2140_1_870

@[reducible] noncomputable def ec45655_2140_1_960 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_321) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_321 (ec45655_2140_1_0 s) (ec45655_2140_1_945 p s)

@[reducible] noncomputable def ec45655_2140_1_961 :
    Nat :=
  Nat.add ec45655_2140_1_819 ec45655_2140_1_912

@[reducible] noncomputable def ec45655_2140_1_962 :
    Nat :=
  Nat.add ec45655_2140_1_704 ec45655_2140_1_928

@[reducible] noncomputable def ec45655_2140_1_964 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_332) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_332 (ec45655_2140_1_270 p) (ec45655_2140_1_960 p s)

@[reducible] noncomputable def ec45655_2140_1_966 :
    Nat :=
  Nat.add ec45655_2140_1_698 ec45655_2140_1_936

@[reducible] noncomputable def ec45655_2140_1_967 :
    Nat :=
  Nat.add ec45655_2140_1_887 ec45655_2140_1_896

@[reducible] noncomputable def ec45655_2140_1_968 :
    Nat :=
  Nat.add ec45655_2140_1_890 ec45655_2140_1_901

@[reducible] noncomputable def ec45655_2140_1_969 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_339) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_339 (ec45655_2140_1_113 p) (ec45655_2140_1_964 p s)

@[reducible] noncomputable def ec45655_2140_1_970 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_289) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_289 (ec45655_2140_1_592 p u i) (ec45655_2140_1_947 p u i)

@[reducible] noncomputable def ec45655_2140_1_971 :
    Nat :=
  Nat.add ec45655_2140_1_895 ec45655_2140_1_904

@[reducible] noncomputable def ec45655_2140_1_973 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_293) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_293 (ec45655_2140_1_191 l s) (ec45655_2140_1_970 p u i)

@[reducible] noncomputable def ec45655_2140_1_976 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_342) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_342 (ec45655_2140_1_221 p) (ec45655_2140_1_969 p s)

@[reducible] noncomputable def ec45655_2140_1_978 :
    Nat :=
  Nat.add ec45655_2140_1_860 ec45655_2140_1_927

@[reducible] noncomputable def ec45655_2140_1_979 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_306) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_306 (ec45655_2140_1_9 l) (ec45655_2140_1_973 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_980 :
    Nat :=
  Nat.add ec45655_2140_1_866 ec45655_2140_1_931

@[reducible] noncomputable def ec45655_2140_1_982 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_319) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_319 (ec45655_2140_1_0 s) (ec45655_2140_1_979 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_983 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_353) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_353 (ec45655_2140_1_431 p) (ec45655_2140_1_976 p s)

@[reducible] noncomputable def ec45655_2140_1_984 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_329) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_329 (ec45655_2140_1_113 p) (ec45655_2140_1_982 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_986 :
    Nat :=
  Nat.add ec45655_2140_1_915 ec45655_2140_1_921

@[reducible] noncomputable def ec45655_2140_1_987 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_334) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_334 ec45655_2140_1_37 (ec45655_2140_1_984 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_988 :
    Nat :=
  Nat.add ec45655_2140_1_937 ec45655_2140_1_897

@[reducible] noncomputable def ec45655_2140_1_990 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_343) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_343 ec45655_2140_1_36 (ec45655_2140_1_987 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_991 :
    Nat :=
  Nat.add ec45655_2140_1_899 ec45655_2140_1_942

@[reducible] noncomputable def ec45655_2140_1_992 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_372) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_372 (ec45655_2140_1_415 p) (ec45655_2140_1_983 p s)

@[reducible] noncomputable def ec45655_2140_1_993 :
    Nat :=
  Nat.add ec45655_2140_1_946 ec45655_2140_1_894

@[reducible] noncomputable def ec45655_2140_1_994 :
    Nat :=
  Nat.add ec45655_2140_1_920 ec45655_2140_1_926

@[reducible] noncomputable def ec45655_2140_1_995 :
    Nat :=
  Nat.add ec45655_2140_1_917 ec45655_2140_1_933

@[reducible] noncomputable def ec45655_2140_1_996 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_377) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_377 (ec45655_2140_1_123 p) (ec45655_2140_1_992 p s)

@[reducible] noncomputable def ec45655_2140_1_997 :
    Nat :=
  Nat.add ec45655_2140_1_914 ec45655_2140_1_940

@[reducible] noncomputable def ec45655_2140_1_998 :
    Nat :=
  Nat.add ec45655_2140_1_906 ec45655_2140_1_962

@[reducible] noncomputable def ec45655_2140_1_999 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_385) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_385 (ec45655_2140_1_40 p) (ec45655_2140_1_996 p s)

@[reducible] noncomputable def ec45655_2140_1_1000 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_351) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_351 (ec45655_2140_1_506 p u i) (ec45655_2140_1_990 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1001 :
    Nat :=
  Nat.add ec45655_2140_1_929 ec45655_2140_1_941

@[reducible] noncomputable def ec45655_2140_1_1002 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_369) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_369 ec45655_2140_1_42 (ec45655_2140_1_1000 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1003 :
    Nat :=
  Nat.add ec45655_2140_1_909 ec45655_2140_1_966

@[reducible] noncomputable def ec45655_2140_1_1004 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_388) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_388 (ec45655_2140_1_258 p) (ec45655_2140_1_999 p s)

@[reducible] noncomputable def ec45655_2140_1_1005 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_374) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_374 ec45655_2140_1_38 (ec45655_2140_1_1002 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1006 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_394) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_394 (ec45655_2140_1_290 p) (ec45655_2140_1_1004 p s)

@[reducible] noncomputable def ec45655_2140_1_1008 :
    Nat :=
  Nat.add ec45655_2140_1_925 ec45655_2140_1_971

@[reducible] noncomputable def ec45655_2140_1_1009 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_404) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_404 (ec45655_2140_1_98 p) (ec45655_2140_1_1006 p s)

@[reducible] noncomputable def ec45655_2140_1_1010 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_381) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_381 (ec45655_2140_1_431 p) (ec45655_2140_1_1005 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1011 :
    Nat :=
  Nat.add ec45655_2140_1_959 ec45655_2140_1_961

@[reducible] noncomputable def ec45655_2140_1_1012 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_416 ec45655_2140_1_32 (ec45655_2140_1_1009 p s)

@[reducible] noncomputable def ec45655_2140_1_1013 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_391) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_391 (ec45655_2140_1_415 p) (ec45655_2140_1_1010 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1014 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_429) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_429 (ec45655_2140_1_304 p) (ec45655_2140_1_1012 p s)

@[reducible] noncomputable def ec45655_2140_1_1015 :
    Nat :=
  Nat.add ec45655_2140_1_939 ec45655_2140_1_980

@[reducible] noncomputable def ec45655_2140_1_1016 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_393) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_393 (ec45655_2140_1_365 p) (ec45655_2140_1_1013 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1017 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_435) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_435 ec45655_2140_1_29 (ec45655_2140_1_1014 p s)

@[reducible] noncomputable def ec45655_2140_1_1018 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_445) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_445 ec45655_2140_1_33 (ec45655_2140_1_1017 p s)

@[reducible] noncomputable def ec45655_2140_1_1019 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_405) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_405 (ec45655_2140_1_348 p) (ec45655_2140_1_1016 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1020 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_413) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_413 (ec45655_2140_1_69 p u i) (ec45655_2140_1_1019 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1021 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_453) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_453 (ec45655_2140_1_324 p) (ec45655_2140_1_1018 p s)

@[reducible] noncomputable def ec45655_2140_1_1023 :
    Nat :=
  Nat.add ec45655_2140_1_967 ec45655_2140_1_986

@[reducible] noncomputable def ec45655_2140_1_1024 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 291486412804) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 291486412804) ec45655_2140_1_455) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 291486412804) ec45655_2140_1_455 (ec45655_2140_1_261 p) (ec45655_2140_1_1021 p s)

@[reducible] noncomputable def ec45655_2140_1_1025 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_426) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_426 (ec45655_2140_1_467 p) (ec45655_2140_1_1020 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1026 :
    Nat :=
  Nat.add ec45655_2140_1_968 ec45655_2140_1_991

@[reducible] noncomputable def ec45655_2140_1_1028 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 291486412804) ec45655_2140_1_456 (ec45655_2140_1_1024 p s)

@[reducible] noncomputable def ec45655_2140_1_1043 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_432) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_432 ec45655_2140_1_39 (ec45655_2140_1_1025 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1044 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_443) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_443 (ec45655_2140_1_258 p) (ec45655_2140_1_1043 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1049 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_452) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_452 (ec45655_2140_1_290 p) (ec45655_2140_1_1044 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1050 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_454) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_454 ec45655_2140_1_29 (ec45655_2140_1_1049 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1053 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_457) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_457 ec45655_2140_1_32 (ec45655_2140_1_1050 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1055 :
    Nat :=
  Nat.add ec45655_2140_1_988 ec45655_2140_1_1003

@[reducible] noncomputable def ec45655_2140_1_1056 :
    Nat :=
  Nat.add ec45655_2140_1_994 ec45655_2140_1_1001

@[reducible] noncomputable def ec45655_2140_1_1057 :
    Nat :=
  Nat.add ec45655_2140_1_997 ec45655_2140_1_998

@[reducible] noncomputable def ec45655_2140_1_1058 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_462) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_462 (ec45655_2140_1_304 p) (ec45655_2140_1_1053 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1059 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16784) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16784) ec45655_2140_1_470) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16784) ec45655_2140_1_470 ec45655_2140_1_33 (ec45655_2140_1_1058 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1063 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u l : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) (s : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16784) ec45655_2140_1_475 (ec45655_2140_1_1059 p u l i s)

@[reducible] noncomputable def ec45655_2140_1_1077 :
    Nat :=
  Nat.add ec45655_2140_1_995 ec45655_2140_1_1011

@[reducible] noncomputable def ec45655_2140_1_1078 :
    Nat :=
  Nat.add ec45655_2140_1_993 ec45655_2140_1_1015

@[reducible] noncomputable def ec45655_2140_1_1085 :
    Nat :=
  Nat.add ec45655_2140_1_1008 ec45655_2140_1_1055

@[reducible] noncomputable def ec45655_2140_1_1087 :
    Nat :=
  Nat.add ec45655_2140_1_1023 ec45655_2140_1_1057

@[reducible] noncomputable def ec45655_2140_1_1088 :
    Nat :=
  Nat.add ec45655_2140_1_1026 ec45655_2140_1_1077

@[reducible] noncomputable def ec45655_2140_1_1090 :
    Nat :=
  Nat.add ec45655_2140_1_1056 ec45655_2140_1_1078

@[reducible] noncomputable def ec45655_2140_1_1877 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2140_1_626 p u i

@[reducible] noncomputable def ec45655_2355_1_2 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true u

@[reducible] noncomputable def ec45655_2355_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_12 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @Fin.val (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) i

@[reducible] noncomputable def ec45655_2355_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1) (nat_lit 8)

@[reducible] noncomputable def ec45655_2355_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 8) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec45655_2355_1_6

@[reducible] noncomputable def ec45655_2355_1_25 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_1 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec45655_2355_1_26 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_1 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec45655_2355_1_27 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_1 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec45655_2355_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_8

@[reducible] noncomputable def ec45655_2355_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec45655_2355_1_10

@[reducible] noncomputable def ec45655_2355_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec45655_2355_1_3

@[reducible] noncomputable def ec45655_2355_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2355_1_4

@[reducible] noncomputable def ec45655_2355_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_33

@[reducible] noncomputable def ec45655_2355_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec45655_2355_1_21

@[reducible] noncomputable def ec45655_2355_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_33

@[reducible] noncomputable def ec45655_2355_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_34

@[reducible] noncomputable def ec45655_2355_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_32

@[reducible] noncomputable def ec45655_2355_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_23

@[reducible] noncomputable def ec45655_2355_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_34

@[reducible] noncomputable def ec45655_2355_1_44 :
    Real → Real :=
  fun (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_20 u)

@[reducible] noncomputable def ec45655_2355_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec45655_2355_1_21

@[reducible] noncomputable def ec45655_2355_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_32

@[reducible] noncomputable def ec45655_2355_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_23

@[reducible] noncomputable def ec45655_2355_1_49 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_25 p)

@[reducible] noncomputable def ec45655_2355_1_50 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_26 p)

@[reducible] noncomputable def ec45655_2355_1_51 :
    Nat :=
  ec45655_2355_1_47 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_53 :
    Nat :=
  ec45655_2355_1_35 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_54 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_1 (ec45655_2355_1_12 p i)

@[reducible] noncomputable def ec45655_2355_1_55 :
    Nat :=
  ec45655_2355_1_40 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_56 :
    Nat :=
  ec45655_2355_1_38 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_57 :
    Nat :=
  ec45655_2355_1_41 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_58 :
    Nat :=
  ec45655_2355_1_39 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_28

@[reducible] noncomputable def ec45655_2355_1_62 :
    Nat :=
  ec45655_2355_1_48 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_63 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_27 p)

@[reducible] noncomputable def ec45655_2355_1_64 :
    Nat :=
  ec45655_2355_1_43 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_68 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec45655_2355_1_49 p)

@[reducible] noncomputable def ec45655_2355_1_72 :
    Nat :=
  ec45655_2355_1_47 ec45655_2355_1_10

@[reducible] noncomputable def ec45655_2355_1_73 :
    Nat :=
  Nat.mul (nat_lit 8) ec45655_2355_1_55

@[reducible] noncomputable def ec45655_2355_1_74 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2355_1_58

@[reducible] noncomputable def ec45655_2355_1_75 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2355_1_57

@[reducible] noncomputable def ec45655_2355_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_59

@[reducible] noncomputable def ec45655_2355_1_77 :
    Nat :=
  Nat.mul (nat_lit 4) ec45655_2355_1_62

@[reducible] noncomputable def ec45655_2355_1_78 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2355_1_53

@[reducible] noncomputable def ec45655_2355_1_79 :
    Nat :=
  Nat.mul (nat_lit 16) ec45655_2355_1_64

@[reducible] noncomputable def ec45655_2355_1_80 :
    Nat :=
  ec45655_2355_1_39 ec45655_2355_1_4

@[reducible] noncomputable def ec45655_2355_1_81 :
    Nat :=
  ec45655_2355_1_35 ec45655_2355_1_3

@[reducible] noncomputable def ec45655_2355_1_82 :
    Nat :=
  ec45655_2355_1_41 ec45655_2355_1_6

@[reducible] noncomputable def ec45655_2355_1_84 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2355_1_51

@[reducible] noncomputable def ec45655_2355_1_85 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec45655_2355_1_56

@[reducible] noncomputable def ec45655_2355_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec45655_2355_1_71

@[reducible] noncomputable def ec45655_2355_1_87 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec45655_2355_1_25 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec45655_2355_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec45655_2355_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec45655_2355_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) (nat_lit 1) ec45655_2355_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 82128))

@[reducible] noncomputable def ec45655_2355_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_76

@[reducible] noncomputable def ec45655_2355_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) (nat_lit 1) ec45655_2355_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 68))

@[reducible] noncomputable def ec45655_2355_1_93 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_61 (ec45655_2355_1_27 p)

@[reducible] noncomputable def ec45655_2355_1_95 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec45655_2355_1_78

@[reducible] noncomputable def ec45655_2355_1_96 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec45655_2355_1_74

@[reducible] noncomputable def ec45655_2355_1_97 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec45655_2355_1_84

@[reducible] noncomputable def ec45655_2355_1_98 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec45655_2355_1_75

@[reducible] noncomputable def ec45655_2355_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_91

@[reducible] noncomputable def ec45655_2355_1_100 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_60 ec45655_2355_1_31 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec45655_2355_1_101 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_61 (ec45655_2355_1_54 p i)

@[reducible] noncomputable def ec45655_2355_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_99

@[reducible] noncomputable def ec45655_2355_1_105 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_1 (ec45655_2355_1_100 p)

@[reducible] noncomputable def ec45655_2355_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_103

@[reducible] noncomputable def ec45655_2355_1_108 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_94 (ec45655_2355_1_27 p)

@[reducible] noncomputable def ec45655_2355_1_109 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_101 p i ec45655_2355_1_18

@[reducible] noncomputable def ec45655_2355_1_110 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_101 p i ec45655_2355_1_21

@[reducible] noncomputable def ec45655_2355_1_112 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_93 p ec45655_2355_1_42

@[reducible] noncomputable def ec45655_2355_1_113 :
    Nat :=
  Nat.add ec45655_2355_1_73 ec45655_2355_1_72

@[reducible] noncomputable def ec45655_2355_1_114 :
    Nat :=
  Nat.add ec45655_2355_1_79 ec45655_2355_1_80

@[reducible] noncomputable def ec45655_2355_1_118 :
    Nat :=
  Nat.add ec45655_2355_1_77 ec45655_2355_1_82

@[reducible] noncomputable def ec45655_2355_1_119 :
    Nat :=
  Nat.add ec45655_2355_1_85 ec45655_2355_1_81

@[reducible] noncomputable def ec45655_2355_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_107

@[reducible] noncomputable def ec45655_2355_1_122 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec45655_2355_1_29

@[reducible] noncomputable def ec45655_2355_1_123 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_61 ec45655_2355_1_70 (ec45655_2355_1_26 p)

@[reducible] noncomputable def ec45655_2355_1_124 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec45655_2355_1_110 p i)

@[reducible] noncomputable def ec45655_2355_1_125 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_101 p i ec45655_2355_1_42

@[reducible] noncomputable def ec45655_2355_1_126 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_61 ec45655_2355_1_67 (ec45655_2355_1_25 p)

@[reducible] noncomputable def ec45655_2355_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec45655_2355_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_121

@[reducible] noncomputable def ec45655_2355_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec45655_2355_1_120

@[reducible] noncomputable def ec45655_2355_1_131 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_126 p)

@[reducible] noncomputable def ec45655_2355_1_132 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_1 (ec45655_2355_1_122 p)

@[reducible] noncomputable def ec45655_2355_1_133 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_108 p ec45655_2355_1_29

@[reducible] noncomputable def ec45655_2355_1_134 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_108 p ec45655_2355_1_30

@[reducible] noncomputable def ec45655_2355_1_135 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_123 p)

@[reducible] noncomputable def ec45655_2355_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_128

@[reducible] noncomputable def ec45655_2355_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec45655_2355_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec45655_2355_1_3 ec45655_2355_1_71 ec45655_2355_1_89

@[reducible] noncomputable def ec45655_2355_1_139 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_61 (ec45655_2355_1_105 p)

@[reducible] noncomputable def ec45655_2355_1_140 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_134 p)

@[reducible] noncomputable def ec45655_2355_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_136

@[reducible] noncomputable def ec45655_2355_1_143 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_1 (ec45655_2355_1_60 (ec45655_2355_1_100 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))

@[reducible] noncomputable def ec45655_2355_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_141

@[reducible] noncomputable def ec45655_2355_1_146 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_143 p)

@[reducible] noncomputable def ec45655_2355_1_148 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_139 p (ec45655_2355_1_27 p)

@[reducible] noncomputable def ec45655_2355_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_144

@[reducible] noncomputable def ec45655_2355_1_150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_139 p ec45655_2355_1_42

@[reducible] noncomputable def ec45655_2355_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_149

@[reducible] noncomputable def ec45655_2355_1_155 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_148 p)

@[reducible] noncomputable def ec45655_2355_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec45655_2355_1_33 ec45655_2355_1_138

@[reducible] noncomputable def ec45655_2355_1_159 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_93 p (ec45655_2355_1_126 p)

@[reducible] noncomputable def ec45655_2355_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_153

@[reducible] noncomputable def ec45655_2355_1_161 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_8 (ec45655_2355_1_109 p i) ec45655_2355_1_90

@[reducible] noncomputable def ec45655_2355_1_162 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_159 p)

@[reducible] noncomputable def ec45655_2355_1_163 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_61 (ec45655_2355_1_25 p) (ec45655_2355_1_134 p)

@[reducible] noncomputable def ec45655_2355_1_164 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec45655_2355_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec45655_2355_1_6 (ec45655_2355_1_126 p) (ec45655_2355_1_87 p)

@[reducible] noncomputable def ec45655_2355_1_165 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_94 ec45655_2355_1_120 (ec45655_2355_1_12 p i)

@[reducible] noncomputable def ec45655_2355_1_166 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_101 p i ec45655_2355_1_127

@[reducible] noncomputable def ec45655_2355_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) ec45655_2355_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 68) ec45655_2355_1_4 ec45655_2355_1_120 ec45655_2355_1_92

@[reducible] noncomputable def ec45655_2355_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_160

@[reducible] noncomputable def ec45655_2355_1_169 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_101 p i ec45655_2355_1_129

@[reducible] noncomputable def ec45655_2355_1_171 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_163 p)

@[reducible] noncomputable def ec45655_2355_1_173 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_165 p i)

@[reducible] noncomputable def ec45655_2355_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_168

@[reducible] noncomputable def ec45655_2355_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_174

@[reducible] noncomputable def ec45655_2355_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_176

@[reducible] noncomputable def ec45655_2355_1_184 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 68) ec45655_2355_1_34 ec45655_2355_1_167

@[reducible] noncomputable def ec45655_2355_1_185 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) ↦ ec45655_2355_1_61 (ec45655_2355_1_163 p) u

@[reducible] noncomputable def ec45655_2355_1_186 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_93 p (ec45655_2355_1_150 p)

@[reducible] noncomputable def ec45655_2355_1_187 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec45655_2355_1_23 (ec45655_2355_1_164 p)

@[reducible] noncomputable def ec45655_2355_1_189 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_61 (ec45655_2355_1_165 p i)

@[reducible] noncomputable def ec45655_2355_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_177

@[reducible] noncomputable def ec45655_2355_1_191 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_185 p u)

@[reducible] noncomputable def ec45655_2355_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_190

@[reducible] noncomputable def ec45655_2355_1_193 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_83 (ec45655_2355_1_165 p i) u

@[reducible] noncomputable def ec45655_2355_1_194 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_189 p i (ec45655_2355_1_20 u)

@[reducible] noncomputable def ec45655_2355_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_192

@[reducible] noncomputable def ec45655_2355_1_196 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_194 p u i)

@[reducible] noncomputable def ec45655_2355_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_195

@[reducible] noncomputable def ec45655_2355_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_197

@[reducible] noncomputable def ec45655_2355_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_198

@[reducible] noncomputable def ec45655_2355_1_200 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_61 (ec45655_2355_1_194 p u i)

@[reducible] noncomputable def ec45655_2355_1_201 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_61 (ec45655_2355_1_123 p) (ec45655_2355_1_143 p)

@[reducible] noncomputable def ec45655_2355_1_202 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_201 p)

@[reducible] noncomputable def ec45655_2355_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_199

@[reducible] noncomputable def ec45655_2355_1_205 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_5 (ec45655_2355_1_201 p)

@[reducible] noncomputable def ec45655_2355_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_203

@[reducible] noncomputable def ec45655_2355_1_207 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_205 p)

@[reducible] noncomputable def ec45655_2355_1_208 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_206

@[reducible] noncomputable def ec45655_2355_1_209 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_189 p i (ec45655_2355_1_106 u)

@[reducible] noncomputable def ec45655_2355_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_208

@[reducible] noncomputable def ec45655_2355_1_211 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_28) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_28 ec45655_2355_1_127 (ec45655_2355_1_161 p i)

@[reducible] noncomputable def ec45655_2355_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_210

@[reducible] noncomputable def ec45655_2355_1_213 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_212

@[reducible] noncomputable def ec45655_2355_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_213

@[reducible] noncomputable def ec45655_2355_1_215 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_83 ec45655_2355_1_42 (ec45655_2355_1_201 p)

@[reducible] noncomputable def ec45655_2355_1_216 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_61 ec45655_2355_1_42 (ec45655_2355_1_205 p)

@[reducible] noncomputable def ec45655_2355_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_214

@[reducible] noncomputable def ec45655_2355_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_217

@[reducible] noncomputable def ec45655_2355_1_219 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_216 p)

@[reducible] noncomputable def ec45655_2355_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_218

@[reducible] noncomputable def ec45655_2355_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_220

@[reducible] noncomputable def ec45655_2355_1_222 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec45655_2355_1_61 (ec45655_2355_1_216 p)

@[reducible] noncomputable def ec45655_2355_1_223 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec45655_2355_1_221

@[reducible] noncomputable def ec45655_2355_1_224 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec45655_2355_1_221

@[reducible] noncomputable def ec45655_2355_1_225 :
    Nat :=
  ec45655_2355_1_224 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_226 :
    Nat :=
  ec45655_2355_1_223 (nat_lit 1)

@[reducible] noncomputable def ec45655_2355_1_227 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_8

@[reducible] noncomputable def ec45655_2355_1_228 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_8

@[reducible] noncomputable def ec45655_2355_1_229 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2355_1_225

@[reducible] noncomputable def ec45655_2355_1_230 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_28

@[reducible] noncomputable def ec45655_2355_1_231 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_28

@[reducible] noncomputable def ec45655_2355_1_232 :
    Nat :=
  ec45655_2355_1_0 ec45655_2355_1_229

@[reducible] noncomputable def ec45655_2355_1_233 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_59

@[reducible] noncomputable def ec45655_2355_1_234 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_59

@[reducible] noncomputable def ec45655_2355_1_235 :
    Nat :=
  Nat.mul (nat_lit 594) ec45655_2355_1_231

@[reducible] noncomputable def ec45655_2355_1_237 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_76

@[reducible] noncomputable def ec45655_2355_1_238 :
    Nat :=
  Nat.mul (nat_lit 4) ec45655_2355_1_234

@[reducible] noncomputable def ec45655_2355_1_239 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_76

@[reducible] noncomputable def ec45655_2355_1_240 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_91

@[reducible] noncomputable def ec45655_2355_1_241 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_91

@[reducible] noncomputable def ec45655_2355_1_242 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_99

@[reducible] noncomputable def ec45655_2355_1_243 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_59) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_59 (ec45655_2355_1_110 p i) (ec45655_2355_1_211 p i)

@[reducible] noncomputable def ec45655_2355_1_244 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_99

@[reducible] noncomputable def ec45655_2355_1_245 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_103

@[reducible] noncomputable def ec45655_2355_1_246 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_103

@[reducible] noncomputable def ec45655_2355_1_247 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_107

@[reducible] noncomputable def ec45655_2355_1_248 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_107

@[reducible] noncomputable def ec45655_2355_1_249 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_121

@[reducible] noncomputable def ec45655_2355_1_250 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_121

@[reducible] noncomputable def ec45655_2355_1_251 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_128

@[reducible] noncomputable def ec45655_2355_1_252 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_128

@[reducible] noncomputable def ec45655_2355_1_253 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_136

@[reducible] noncomputable def ec45655_2355_1_254 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_136

@[reducible] noncomputable def ec45655_2355_1_255 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_141

@[reducible] noncomputable def ec45655_2355_1_256 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_141

@[reducible] noncomputable def ec45655_2355_1_257 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_144

@[reducible] noncomputable def ec45655_2355_1_258 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_144

@[reducible] noncomputable def ec45655_2355_1_259 :
    Nat :=
  Nat.mul (nat_lit 3) ec45655_2355_1_256

@[reducible] noncomputable def ec45655_2355_1_260 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_149

@[reducible] noncomputable def ec45655_2355_1_261 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_149

@[reducible] noncomputable def ec45655_2355_1_262 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_153

@[reducible] noncomputable def ec45655_2355_1_263 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_153

@[reducible] noncomputable def ec45655_2355_1_264 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_160

@[reducible] noncomputable def ec45655_2355_1_265 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_160

@[reducible] noncomputable def ec45655_2355_1_266 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_200 p u i (ec45655_2355_1_205 p)

@[reducible] noncomputable def ec45655_2355_1_267 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_168

@[reducible] noncomputable def ec45655_2355_1_268 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_168

@[reducible] noncomputable def ec45655_2355_1_269 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_174

@[reducible] noncomputable def ec45655_2355_1_270 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_174

@[reducible] noncomputable def ec45655_2355_1_271 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_176

@[reducible] noncomputable def ec45655_2355_1_272 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_176

@[reducible] noncomputable def ec45655_2355_1_274 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_177

@[reducible] noncomputable def ec45655_2355_1_276 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_177

@[reducible] noncomputable def ec45655_2355_1_277 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_190

@[reducible] noncomputable def ec45655_2355_1_278 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_190

@[reducible] noncomputable def ec45655_2355_1_279 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_61 (ec45655_2355_1_193 p u i) (ec45655_2355_1_215 p)

@[reducible] noncomputable def ec45655_2355_1_280 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_192

@[reducible] noncomputable def ec45655_2355_1_281 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_192

@[reducible] noncomputable def ec45655_2355_1_282 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_279 p u i)

@[reducible] noncomputable def ec45655_2355_1_283 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_195

@[reducible] noncomputable def ec45655_2355_1_284 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_195

@[reducible] noncomputable def ec45655_2355_1_285 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_197

@[reducible] noncomputable def ec45655_2355_1_286 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_197

@[reducible] noncomputable def ec45655_2355_1_287 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_198

@[reducible] noncomputable def ec45655_2355_1_288 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_198

@[reducible] noncomputable def ec45655_2355_1_289 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_199

@[reducible] noncomputable def ec45655_2355_1_290 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_199

@[reducible] noncomputable def ec45655_2355_1_291 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_203

@[reducible] noncomputable def ec45655_2355_1_292 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_203

@[reducible] noncomputable def ec45655_2355_1_293 :
    Nat :=
  Nat.mul (nat_lit 6) ec45655_2355_1_291

@[reducible] noncomputable def ec45655_2355_1_294 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_206

@[reducible] noncomputable def ec45655_2355_1_295 :
    Nat :=
  Nat.mul (nat_lit 3) ec45655_2355_1_292

@[reducible] noncomputable def ec45655_2355_1_296 :
    Nat :=
  Nat.mul (nat_lit 2) ec45655_2355_1_292

@[reducible] noncomputable def ec45655_2355_1_297 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_206

@[reducible] noncomputable def ec45655_2355_1_298 :
    Nat :=
  Nat.mul (nat_lit 1) ec45655_2355_1_292

@[reducible] noncomputable def ec45655_2355_1_299 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_208

@[reducible] noncomputable def ec45655_2355_1_300 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_76 (ec45655_2355_1_166 p i) (ec45655_2355_1_243 p i)

@[reducible] noncomputable def ec45655_2355_1_301 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_222 p (ec45655_2355_1_209 p u i)

@[reducible] noncomputable def ec45655_2355_1_302 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_208

@[reducible] noncomputable def ec45655_2355_1_303 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_210

@[reducible] noncomputable def ec45655_2355_1_304 :
    Nat :=
  Nat.add (nat_lit 0) ec45655_2355_1_299

@[reducible] noncomputable def ec45655_2355_1_305 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_210

@[reducible] noncomputable def ec45655_2355_1_306 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_212

@[reducible] noncomputable def ec45655_2355_1_307 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_212

@[reducible] noncomputable def ec45655_2355_1_308 :
    Nat :=
  ec45655_2355_1_11 ec45655_2355_1_304

@[reducible] noncomputable def ec45655_2355_1_309 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_213

@[reducible] noncomputable def ec45655_2355_1_310 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_213

@[reducible] noncomputable def ec45655_2355_1_311 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_214

@[reducible] noncomputable def ec45655_2355_1_312 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_214

@[reducible] noncomputable def ec45655_2355_1_313 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_217

@[reducible] noncomputable def ec45655_2355_1_314 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_217

@[reducible] noncomputable def ec45655_2355_1_315 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_218

@[reducible] noncomputable def ec45655_2355_1_316 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_218

@[reducible] noncomputable def ec45655_2355_1_317 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_83 (ec45655_2355_1_279 p u i) ec45655_2355_1_115

@[reducible] noncomputable def ec45655_2355_1_318 :
    Nat :=
  ec45655_2355_1_224 ec45655_2355_1_220

@[reducible] noncomputable def ec45655_2355_1_319 :
    Nat :=
  ec45655_2355_1_223 ec45655_2355_1_220

@[reducible] noncomputable def ec45655_2355_1_320 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_61 (ec45655_2355_1_279 p u i) ec45655_2355_1_130

@[reducible] noncomputable def ec45655_2355_1_322 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_320 p u i)

@[reducible] noncomputable def ec45655_2355_1_323 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_5 (ec45655_2355_1_317 p u i)

@[reducible] noncomputable def ec45655_2355_1_324 :
    Nat :=
  Nat.mul (nat_lit 6) ec45655_2355_1_319

@[reducible] noncomputable def ec45655_2355_1_325 :
    Nat :=
  Nat.mul (nat_lit 256) ec45655_2355_1_318

@[reducible] noncomputable def ec45655_2355_1_326 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec45655_2355_1_323 p u i)

@[reducible] noncomputable def ec45655_2355_1_327 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) (nat_lit 1) (ec45655_2355_1_320 p u i) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36))

@[reducible] noncomputable def ec45655_2355_1_328 :
    Nat :=
  Nat.add ec45655_2355_1_226 ec45655_2355_1_230

@[reducible] noncomputable def ec45655_2355_1_329 :
    Nat :=
  ec45655_2355_1_0 ec45655_2355_1_328

@[reducible] noncomputable def ec45655_2355_1_330 :
    Nat :=
  Nat.add ec45655_2355_1_238 ec45655_2355_1_227

@[reducible] noncomputable def ec45655_2355_1_331 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_330

@[reducible] noncomputable def ec45655_2355_1_332 :
    Nat :=
  Nat.add ec45655_2355_1_239 ec45655_2355_1_233

@[reducible] noncomputable def ec45655_2355_1_334 :
    Nat :=
  ec45655_2355_1_11 ec45655_2355_1_332

@[reducible] noncomputable def ec45655_2355_1_335 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_91) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_91 (ec45655_2355_1_162 p) (ec45655_2355_1_300 p i)

@[reducible] noncomputable def ec45655_2355_1_336 :
    Nat :=
  Nat.add ec45655_2355_1_247 ec45655_2355_1_249

@[reducible] noncomputable def ec45655_2355_1_337 :
    Nat :=
  Nat.add ec45655_2355_1_245 ec45655_2355_1_251

@[reducible] noncomputable def ec45655_2355_1_338 :
    Nat :=
  Nat.add ec45655_2355_1_255 ec45655_2355_1_242

@[reducible] noncomputable def ec45655_2355_1_339 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_337

@[reducible] noncomputable def ec45655_2355_1_341 :
    Nat :=
  Nat.add ec45655_2355_1_252 ec45655_2355_1_253

@[reducible] noncomputable def ec45655_2355_1_342 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_341

@[reducible] noncomputable def ec45655_2355_1_343 :
    Nat :=
  Nat.add ec45655_2355_1_260 ec45655_2355_1_258

@[reducible] noncomputable def ec45655_2355_1_344 :
    Nat :=
  Nat.add ec45655_2355_1_259 ec45655_2355_1_264

@[reducible] noncomputable def ec45655_2355_1_345 :
    Nat :=
  Nat.add ec45655_2355_1_228 ec45655_2355_1_294

@[reducible] noncomputable def ec45655_2355_1_346 :
    Nat :=
  Nat.add ec45655_2355_1_261 ec45655_2355_1_265

@[reducible] noncomputable def ec45655_2355_1_347 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_345

@[reducible] noncomputable def ec45655_2355_1_348 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_344

@[reducible] noncomputable def ec45655_2355_1_349 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_99) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_99 (ec45655_2355_1_131 p) (ec45655_2355_1_335 p i)

@[reducible] noncomputable def ec45655_2355_1_350 :
    Nat :=
  Nat.add ec45655_2355_1_302 ec45655_2355_1_237

@[reducible] noncomputable def ec45655_2355_1_351 :
    Nat :=
  Nat.add ec45655_2355_1_250 ec45655_2355_1_288

@[reducible] noncomputable def ec45655_2355_1_352 :
    Nat :=
  ec45655_2355_1_11 ec45655_2355_1_350

@[reducible] noncomputable def ec45655_2355_1_353 :
    Nat :=
  Nat.add ec45655_2355_1_267 ec45655_2355_1_270

@[reducible] noncomputable def ec45655_2355_1_354 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_351

@[reducible] noncomputable def ec45655_2355_1_355 :
    Nat :=
  Nat.add ec45655_2355_1_280 ec45655_2355_1_262

@[reducible] noncomputable def ec45655_2355_1_356 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_355

@[reducible] noncomputable def ec45655_2355_1_357 :
    Nat :=
  Nat.add ec45655_2355_1_278 ec45655_2355_1_269

@[reducible] noncomputable def ec45655_2355_1_358 :
    Nat :=
  Nat.add ec45655_2355_1_272 ec45655_2355_1_274

@[reducible] noncomputable def ec45655_2355_1_359 :
    Nat :=
  Nat.add ec45655_2355_1_316 ec45655_2355_1_240

@[reducible] noncomputable def ec45655_2355_1_360 :
    Nat :=
  Nat.add ec45655_2355_1_235 ec45655_2355_1_325

@[reducible] noncomputable def ec45655_2355_1_361 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_357

@[reducible] noncomputable def ec45655_2355_1_362 :
    Nat :=
  Nat.add ec45655_2355_1_257 ec45655_2355_1_296

@[reducible] noncomputable def ec45655_2355_1_363 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec45655_2355_1_360

@[reducible] noncomputable def ec45655_2355_1_364 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_359

@[reducible] noncomputable def ec45655_2355_1_365 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_362

@[reducible] noncomputable def ec45655_2355_1_366 :
    Nat :=
  Nat.add ec45655_2355_1_311 ec45655_2355_1_255

@[reducible] noncomputable def ec45655_2355_1_367 :
    Nat :=
  Nat.add ec45655_2355_1_289 ec45655_2355_1_276

@[reducible] noncomputable def ec45655_2355_1_368 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 511)) ec45655_2355_1_366

@[reducible] noncomputable def ec45655_2355_1_369 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_367

@[reducible] noncomputable def ec45655_2355_1_370 :
    Nat :=
  Nat.add ec45655_2355_1_263 ec45655_2355_1_312

@[reducible] noncomputable def ec45655_2355_1_371 :
    Nat :=
  Nat.add ec45655_2355_1_286 ec45655_2355_1_287

@[reducible] noncomputable def ec45655_2355_1_372 :
    Nat :=
  Nat.add ec45655_2355_1_277 ec45655_2355_1_295

@[reducible] noncomputable def ec45655_2355_1_373 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_370

@[reducible] noncomputable def ec45655_2355_1_374 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_372

@[reducible] noncomputable def ec45655_2355_1_375 :
    Nat :=
  Nat.add ec45655_2355_1_293 ec45655_2355_1_283

@[reducible] noncomputable def ec45655_2355_1_376 :
    Nat :=
  Nat.add ec45655_2355_1_297 ec45655_2355_1_285

@[reducible] noncomputable def ec45655_2355_1_377 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_376

@[reducible] noncomputable def ec45655_2355_1_378 :
    Nat :=
  Nat.add ec45655_2355_1_303 ec45655_2355_1_290

@[reducible] noncomputable def ec45655_2355_1_379 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_378

@[reducible] noncomputable def ec45655_2355_1_380 :
    Nat :=
  Nat.add ec45655_2355_1_324 ec45655_2355_1_284

@[reducible] noncomputable def ec45655_2355_1_381 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_380

@[reducible] noncomputable def ec45655_2355_1_382 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) ec45655_2355_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36) ec45655_2355_1_10 (ec45655_2355_1_279 p u i) (ec45655_2355_1_327 p u i)

@[reducible] noncomputable def ec45655_2355_1_383 :
    Nat :=
  Nat.add ec45655_2355_1_241 ec45655_2355_1_338

@[reducible] noncomputable def ec45655_2355_1_384 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_103 (ec45655_2355_1_191 p u) (ec45655_2355_1_349 p i)

@[reducible] noncomputable def ec45655_2355_1_385 :
    Nat :=
  Nat.add ec45655_2355_1_306 ec45655_2355_1_310

@[reducible] noncomputable def ec45655_2355_1_386 :
    Nat :=
  Nat.add ec45655_2355_1_336 ec45655_2355_1_246

@[reducible] noncomputable def ec45655_2355_1_387 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_383

@[reducible] noncomputable def ec45655_2355_1_388 :
    Nat :=
  Nat.add ec45655_2355_1_298 ec45655_2355_1_318

@[reducible] noncomputable def ec45655_2355_1_389 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_386

@[reducible] noncomputable def ec45655_2355_1_390 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36) ec45655_2355_1_32 (ec45655_2355_1_382 p u i)

@[reducible] noncomputable def ec45655_2355_1_394 :
    Nat :=
  Nat.add ec45655_2355_1_309 ec45655_2355_1_315

@[reducible] noncomputable def ec45655_2355_1_395 :
    Nat :=
  Nat.add ec45655_2355_1_312 ec45655_2355_1_313

@[reducible] noncomputable def ec45655_2355_1_396 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_394

@[reducible] noncomputable def ec45655_2355_1_397 :
    Nat :=
  Nat.add ec45655_2355_1_244 ec45655_2355_1_343

@[reducible] noncomputable def ec45655_2355_1_398 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_397

@[reducible] noncomputable def ec45655_2355_1_399 :
    Nat :=
  Nat.add ec45655_2355_1_346 ec45655_2355_1_248

@[reducible] noncomputable def ec45655_2355_1_400 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_399

@[reducible] noncomputable def ec45655_2355_1_401 :
    Nat :=
  Nat.add ec45655_2355_1_353 ec45655_2355_1_254

@[reducible] noncomputable def ec45655_2355_1_402 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_401

@[reducible] noncomputable def ec45655_2355_1_403 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_107) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_107 (ec45655_2355_1_171 p) (ec45655_2355_1_384 p u i)

@[reducible] noncomputable def ec45655_2355_1_404 :
    Nat :=
  Nat.add ec45655_2355_1_331 ec45655_2355_1_334

@[reducible] noncomputable def ec45655_2355_1_405 :
    Nat :=
  Nat.add ec45655_2355_1_358 ec45655_2355_1_268

@[reducible] noncomputable def ec45655_2355_1_406 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_405

@[reducible] noncomputable def ec45655_2355_1_407 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_121 (ec45655_2355_1_2 u) (ec45655_2355_1_403 p u i)

@[reducible] noncomputable def ec45655_2355_1_408 :
    Nat :=
  Nat.add ec45655_2355_1_329 ec45655_2355_1_342

@[reducible] noncomputable def ec45655_2355_1_409 :
    Nat :=
  Nat.add ec45655_2355_1_371 ec45655_2355_1_271

@[reducible] noncomputable def ec45655_2355_1_410 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_409

@[reducible] noncomputable def ec45655_2355_1_411 :
    Nat :=
  Nat.add ec45655_2355_1_375 ec45655_2355_1_281

@[reducible] noncomputable def ec45655_2355_1_412 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_411

@[reducible] noncomputable def ec45655_2355_1_413 :
    Nat :=
  Nat.add ec45655_2355_1_379 ec45655_2355_1_308

@[reducible] noncomputable def ec45655_2355_1_414 :
    Nat :=
  Nat.add ec45655_2355_1_305 ec45655_2355_1_385

@[reducible] noncomputable def ec45655_2355_1_415 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_414

@[reducible] noncomputable def ec45655_2355_1_416 :
    Nat :=
  Nat.add ec45655_2355_1_307 ec45655_2355_1_395

@[reducible] noncomputable def ec45655_2355_1_417 :
    Nat :=
  Nat.add ec45655_2355_1_314 ec45655_2355_1_388

@[reducible] noncomputable def ec45655_2355_1_418 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_416

@[reducible] noncomputable def ec45655_2355_1_419 :
    Nat :=
  ec45655_2355_1_9 ec45655_2355_1_417

@[reducible] noncomputable def ec45655_2355_1_420 :
    Nat :=
  Nat.add ec45655_2355_1_348 ec45655_2355_1_361

@[reducible] noncomputable def ec45655_2355_1_421 :
    Nat :=
  Nat.add ec45655_2355_1_347 ec45655_2355_1_364

@[reducible] noncomputable def ec45655_2355_1_422 :
    Nat :=
  Nat.add ec45655_2355_1_352 ec45655_2355_1_365

@[reducible] noncomputable def ec45655_2355_1_423 :
    Nat :=
  Nat.add ec45655_2355_1_339 ec45655_2355_1_389

@[reducible] noncomputable def ec45655_2355_1_424 :
    Nat :=
  Nat.add ec45655_2355_1_377 ec45655_2355_1_354

@[reducible] noncomputable def ec45655_2355_1_425 :
    Nat :=
  Nat.add ec45655_2355_1_373 ec45655_2355_1_368

@[reducible] noncomputable def ec45655_2355_1_426 :
    Nat :=
  Nat.add ec45655_2355_1_415 ec45655_2355_1_232

@[reducible] noncomputable def ec45655_2355_1_427 :
    Nat :=
  Nat.add ec45655_2355_1_369 ec45655_2355_1_374

@[reducible] noncomputable def ec45655_2355_1_428 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_128) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_128 (ec45655_2355_1_326 p u i) (ec45655_2355_1_407 p u i)

@[reducible] noncomputable def ec45655_2355_1_429 :
    Nat :=
  Nat.add ec45655_2355_1_400 ec45655_2355_1_398

@[reducible] noncomputable def ec45655_2355_1_430 :
    Nat :=
  Nat.add ec45655_2355_1_356 ec45655_2355_1_412

@[reducible] noncomputable def ec45655_2355_1_431 :
    Nat :=
  Nat.add ec45655_2355_1_406 ec45655_2355_1_387

@[reducible] noncomputable def ec45655_2355_1_432 :
    Nat :=
  Nat.add ec45655_2355_1_363 ec45655_2355_1_421

@[reducible] noncomputable def ec45655_2355_1_433 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_136) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_136 (ec45655_2355_1_322 p u i) (ec45655_2355_1_428 p u i)

@[reducible] noncomputable def ec45655_2355_1_434 :
    Nat :=
  Nat.add ec45655_2355_1_396 ec45655_2355_1_419

@[reducible] noncomputable def ec45655_2355_1_435 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_141 (ec45655_2355_1_63 p) (ec45655_2355_1_433 p u i)

@[reducible] noncomputable def ec45655_2355_1_436 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_144) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_144 ec45655_2355_1_17 (ec45655_2355_1_435 p u i)

@[reducible] noncomputable def ec45655_2355_1_437 :
    Nat :=
  Nat.add ec45655_2355_1_381 ec45655_2355_1_425

@[reducible] noncomputable def ec45655_2355_1_438 :
    Nat :=
  Nat.add ec45655_2355_1_418 ec45655_2355_1_410

@[reducible] noncomputable def ec45655_2355_1_439 :
    Nat :=
  Nat.add ec45655_2355_1_404 ec45655_2355_1_422

@[reducible] noncomputable def ec45655_2355_1_440 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_149) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_149 (ec45655_2355_1_49 p) (ec45655_2355_1_436 p u i)

@[reducible] noncomputable def ec45655_2355_1_443 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_153) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_153 ec45655_2355_1_86 (ec45655_2355_1_440 p u i)

@[reducible] noncomputable def ec45655_2355_1_444 :
    Nat :=
  Nat.add ec45655_2355_1_426 ec45655_2355_1_408

@[reducible] noncomputable def ec45655_2355_1_446 :
    Nat :=
  Nat.add ec45655_2355_1_424 ec45655_2355_1_413

@[reducible] noncomputable def ec45655_2355_1_448 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_160) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_160 (ec45655_2355_1_140 p) (ec45655_2355_1_443 p u i)

@[reducible] noncomputable def ec45655_2355_1_449 :
    Nat :=
  Nat.add ec45655_2355_1_402 ec45655_2355_1_431

@[reducible] noncomputable def ec45655_2355_1_450 :
    Nat :=
  Nat.add ec45655_2355_1_420 ec45655_2355_1_427

@[reducible] noncomputable def ec45655_2355_1_453 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_168) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_168 (ec45655_2355_1_282 p u i) (ec45655_2355_1_448 p u i)

@[reducible] noncomputable def ec45655_2355_1_454 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_174 ec45655_2355_1_15 (ec45655_2355_1_453 p u i)

@[reducible] noncomputable def ec45655_2355_1_456 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_176 (ec45655_2355_1_196 p u i) (ec45655_2355_1_454 p u i)

@[reducible] noncomputable def ec45655_2355_1_457 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_177 (ec45655_2355_1_219 p) (ec45655_2355_1_456 p u i)

@[reducible] noncomputable def ec45655_2355_1_458 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_190) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_190 ec45655_2355_1_19 (ec45655_2355_1_457 p u i)

@[reducible] noncomputable def ec45655_2355_1_459 :
    Nat :=
  Nat.add ec45655_2355_1_430 ec45655_2355_1_437

@[reducible] noncomputable def ec45655_2355_1_460 :
    Nat :=
  Nat.add ec45655_2355_1_434 ec45655_2355_1_432

@[reducible] noncomputable def ec45655_2355_1_461 :
    Nat :=
  Nat.add ec45655_2355_1_438 ec45655_2355_1_429

@[reducible] noncomputable def ec45655_2355_1_462 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_192) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_192 ec45655_2355_1_14 (ec45655_2355_1_458 p u i)

@[reducible] noncomputable def ec45655_2355_1_463 :
    Nat :=
  Nat.add ec45655_2355_1_423 ec45655_2355_1_449

@[reducible] noncomputable def ec45655_2355_1_464 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_195) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_195 ec45655_2355_1_16 (ec45655_2355_1_462 p u i)

@[reducible] noncomputable def ec45655_2355_1_465 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_197) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_197 (ec45655_2355_1_173 p i) (ec45655_2355_1_464 p u i)

@[reducible] noncomputable def ec45655_2355_1_466 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_198 (ec45655_2355_1_44 u) (ec45655_2355_1_465 p u i)

@[reducible] noncomputable def ec45655_2355_1_467 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_199) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_199 (ec45655_2355_1_207 p) (ec45655_2355_1_466 p u i)

@[reducible] noncomputable def ec45655_2355_1_468 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_203) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_203 ec45655_2355_1_21 (ec45655_2355_1_467 p u i)

@[reducible] noncomputable def ec45655_2355_1_469 :
    Nat :=
  Nat.add ec45655_2355_1_444 ec45655_2355_1_450

@[reducible] noncomputable def ec45655_2355_1_470 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_206 (ec45655_2355_1_169 p i) (ec45655_2355_1_468 p u i)

@[reducible] noncomputable def ec45655_2355_1_471 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_208) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_208 (ec45655_2355_1_54 p i) (ec45655_2355_1_470 p u i)

@[reducible] noncomputable def ec45655_2355_1_474 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_210) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_210 (ec45655_2355_1_202 p) (ec45655_2355_1_471 p u i)

@[reducible] noncomputable def ec45655_2355_1_475 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_212) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_212 (ec45655_2355_1_135 p) (ec45655_2355_1_474 p u i)

@[reducible] noncomputable def ec45655_2355_1_476 :
    Nat :=
  Nat.add ec45655_2355_1_439 ec45655_2355_1_459

@[reducible] noncomputable def ec45655_2355_1_477 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_213) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_213 (ec45655_2355_1_146 p) (ec45655_2355_1_475 p u i)

@[reducible] noncomputable def ec45655_2355_1_478 :
    Nat :=
  Nat.add ec45655_2355_1_446 ec45655_2355_1_460

@[reducible] noncomputable def ec45655_2355_1_479 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_214) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_214 (ec45655_2355_1_50 p) (ec45655_2355_1_477 p u i)

@[reducible] noncomputable def ec45655_2355_1_480 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_217) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_217 ec45655_2355_1_22 (ec45655_2355_1_479 p u i)

@[reducible] noncomputable def ec45655_2355_1_481 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_218) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_218 (ec45655_2355_1_155 p) (ec45655_2355_1_480 p u i)

@[reducible] noncomputable def ec45655_2355_1_482 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 82128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 82128) ec45655_2355_1_220) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 82128) ec45655_2355_1_220 ec45655_2355_1_13 (ec45655_2355_1_481 p u i)

@[reducible] noncomputable def ec45655_2355_1_483 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 82128) ec45655_2355_1_221 (ec45655_2355_1_482 p u i)

@[reducible] noncomputable def ec45655_2355_1_501 :
    Nat :=
  Nat.add ec45655_2355_1_461 ec45655_2355_1_463

@[reducible] noncomputable def ec45655_2355_1_502 :
    Nat :=
  Nat.add ec45655_2355_1_469 ec45655_2355_1_478

@[reducible] noncomputable def ec45655_2355_1_503 :
    Nat :=
  Nat.add ec45655_2355_1_476 ec45655_2355_1_501

@[reducible] noncomputable def ec45655_2355_1_829 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) ↦ ec45655_2355_1_185 p u

@[reducible] noncomputable def ec45655_2355_1_830 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_323 p u i

@[reducible] noncomputable def ec45655_2355_1_833 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_327 p u i

@[reducible] noncomputable def ec45655_2355_1_834 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_390 p u i

@[reducible] noncomputable def ec45655_2355_1_836 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_279 p u i

@[reducible] noncomputable def ec45655_2355_1_840 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_320 p u i

@[reducible] noncomputable def ec45655_2355_1_842 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_266 p u i

@[reducible] noncomputable def ec45655_2355_1_844 :
    (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Real → Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Real) (i : Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)) ↦ ec45655_2355_1_194 p u i

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Expansion
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits

/-! Fixed-length signed integer binary expansion via
`finFunctionFinEquiv`. We expand positive and negative parts separately.
-/

open Module

open NumberField Filter Real

section

@[reducible] noncomputable def ec55528_3449_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_19 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec55528_3449_1_2

@[reducible] noncomputable def ec55528_3449_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec55528_3449_1_9

@[reducible] noncomputable def ec55528_3449_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_5

@[reducible] noncomputable def ec55528_3449_1_38 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec55528_3449_1_16 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec55528_3449_1_16 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec55528_3449_1_16 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec55528_3449_1_16

@[reducible] noncomputable def ec55528_3449_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec55528_3449_1_21

@[reducible] noncomputable def ec55528_3449_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) ec55528_3449_1_1

@[reducible] noncomputable def ec55528_3449_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec55528_3449_1_25

@[reducible] noncomputable def ec55528_3449_1_43 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec55528_3449_1_16 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec55528_3449_1_16

@[reducible] noncomputable def ec55528_3449_1_44 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec55528_3449_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec55528_3449_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) ec55528_3449_1_9

@[reducible] noncomputable def ec55528_3449_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec55528_3449_1_17

@[reducible] noncomputable def ec55528_3449_1_47 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec55528_3449_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec55528_3449_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec55528_3449_1_21

@[reducible] noncomputable def ec55528_3449_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_6

@[reducible] noncomputable def ec55528_3449_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_4

@[reducible] noncomputable def ec55528_3449_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec55528_3449_1_26

@[reducible] noncomputable def ec55528_3449_1_51 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec55528_3449_1_16 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec55528_3449_1_16 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec55528_3449_1_16

@[reducible] noncomputable def ec55528_3449_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec55528_3449_1_3

@[reducible] noncomputable def ec55528_3449_1_53 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_46

@[reducible] noncomputable def ec55528_3449_1_54 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_33

@[reducible] noncomputable def ec55528_3449_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_39

@[reducible] noncomputable def ec55528_3449_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_42

@[reducible] noncomputable def ec55528_3449_1_57 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_33

@[reducible] noncomputable def ec55528_3449_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_36

@[reducible] noncomputable def ec55528_3449_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_46

@[reducible] noncomputable def ec55528_3449_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_39

@[reducible] noncomputable def ec55528_3449_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_36

@[reducible] noncomputable def ec55528_3449_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_42

@[reducible] noncomputable def ec55528_3449_1_64 :
    Nat :=
  ec55528_3449_1_59 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_65 :
    Nat :=
  ec55528_3449_1_57 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_66 :
    Nat :=
  ec55528_3449_1_58 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_37

@[reducible] noncomputable def ec55528_3449_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_48

@[reducible] noncomputable def ec55528_3449_1_69 :
    Nat :=
  ec55528_3449_1_61 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_70 :
    Nat :=
  ec55528_3449_1_55 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_71 :
    Nat :=
  ec55528_3449_1_54 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec55528_3449_1_50

@[reducible] noncomputable def ec55528_3449_1_73 :
    Nat :=
  ec55528_3449_1_53 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_75 :
    Nat :=
  ec55528_3449_1_60 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_49

@[reducible] noncomputable def ec55528_3449_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) ec55528_3449_1_40

@[reducible] noncomputable def ec55528_3449_1_83 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec55528_3449_1_50 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec55528_3449_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec55528_3449_1_50

@[reducible] noncomputable def ec55528_3449_1_85 :
    Nat :=
  ec55528_3449_1_56 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec55528_3449_1_39 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec55528_3449_1_39

@[reducible] noncomputable def ec55528_3449_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec55528_3449_1_52

@[reducible] noncomputable def ec55528_3449_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) ec55528_3449_1_36 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4194308) ec55528_3449_1_36

@[reducible] noncomputable def ec55528_3449_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_72

@[reducible] noncomputable def ec55528_3449_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec55528_3449_1_63

@[reducible] noncomputable def ec55528_3449_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec55528_3449_1_63

@[reducible] noncomputable def ec55528_3449_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec55528_3449_1_63

@[reducible] noncomputable def ec55528_3449_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec55528_3449_1_63

@[reducible] noncomputable def ec55528_3449_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec55528_3449_1_63

@[reducible] noncomputable def ec55528_3449_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec55528_3449_1_63

@[reducible] noncomputable def ec55528_3449_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_72

@[reducible] noncomputable def ec55528_3449_1_109 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec55528_3449_1_63

@[reducible] noncomputable def ec55528_3449_1_110 :
    Nat :=
  Nat.mul (nat_lit 2) ec55528_3449_1_75

@[reducible] noncomputable def ec55528_3449_1_111 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) ec55528_3449_1_72 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12582916) ec55528_3449_1_72

@[reducible] noncomputable def ec55528_3449_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_77

@[reducible] noncomputable def ec55528_3449_1_113 :
    Nat :=
  ec55528_3449_1_53 ec55528_3449_1_17

@[reducible] noncomputable def ec55528_3449_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) ec55528_3449_1_81

@[reducible] noncomputable def ec55528_3449_1_115 :
    Nat :=
  ec55528_3449_1_62 ec55528_3449_1_25

@[reducible] noncomputable def ec55528_3449_1_117 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_73

@[reducible] noncomputable def ec55528_3449_1_118 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_69

@[reducible] noncomputable def ec55528_3449_1_119 :
    Nat :=
  ec55528_3449_1_98 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_120 :
    Nat :=
  Nat.mul (nat_lit 69) ec55528_3449_1_65

@[reducible] noncomputable def ec55528_3449_1_123 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec55528_3449_1_109

@[reducible] noncomputable def ec55528_3449_1_124 :
    Nat :=
  ec55528_3449_1_55 ec55528_3449_1_21

@[reducible] noncomputable def ec55528_3449_1_125 :
    Nat :=
  ec55528_3449_1_108 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec55528_3449_1_90

@[reducible] noncomputable def ec55528_3449_1_127 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_70

@[reducible] noncomputable def ec55528_3449_1_128 :
    Nat :=
  ec55528_3449_1_58 ec55528_3449_1_9

@[reducible] noncomputable def ec55528_3449_1_129 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_66

@[reducible] noncomputable def ec55528_3449_1_130 :
    Nat :=
  ec55528_3449_1_61 ec55528_3449_1_9

@[reducible] noncomputable def ec55528_3449_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_67

@[reducible] noncomputable def ec55528_3449_1_132 :
    Nat :=
  Nat.mul (nat_lit 70) ec55528_3449_1_85

@[reducible] noncomputable def ec55528_3449_1_133 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_71

@[reducible] noncomputable def ec55528_3449_1_134 :
    Nat :=
  ec55528_3449_1_60 ec55528_3449_1_21

@[reducible] noncomputable def ec55528_3449_1_138 :
    Nat :=
  ec55528_3449_1_59 ec55528_3449_1_17

@[reducible] noncomputable def ec55528_3449_1_139 :
    Nat :=
  ec55528_3449_1_56 ec55528_3449_1_25

@[reducible] noncomputable def ec55528_3449_1_140 :
    Nat :=
  ec55528_3449_1_54 ec55528_3449_1_2

@[reducible] noncomputable def ec55528_3449_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_68

@[reducible] noncomputable def ec55528_3449_1_142 :
    Nat :=
  Nat.mul (nat_lit 69) ec55528_3449_1_64

@[reducible] noncomputable def ec55528_3449_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_126

@[reducible] noncomputable def ec55528_3449_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_126

@[reducible] noncomputable def ec55528_3449_1_145 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec55528_3449_1_16 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec55528_3449_1_16 :=
  ec55528_3449_1_38 ec55528_3449_1_43

@[reducible] noncomputable def ec55528_3449_1_146 :
    Nat :=
  Nat.mul (nat_lit 2) ec55528_3449_1_124

@[reducible] noncomputable def ec55528_3449_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_131

@[reducible] noncomputable def ec55528_3449_1_148 :
    Nat :=
  ec55528_3449_1_108 ec55528_3449_1_26

@[reducible] noncomputable def ec55528_3449_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec55528_3449_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec55528_3449_1_19 ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec55528_3449_1_151 :
    Nat :=
  Nat.mul (nat_lit 100) ec55528_3449_1_113

@[reducible] noncomputable def ec55528_3449_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) ec55528_3449_1_114

@[reducible] noncomputable def ec55528_3449_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4194308) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4194308))

@[reducible] noncomputable def ec55528_3449_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12582916))

@[reducible] noncomputable def ec55528_3449_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_141

@[reducible] noncomputable def ec55528_3449_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_112

@[reducible] noncomputable def ec55528_3449_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2177807148294006166281820982530020697702400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2177807148294006166281820982530020697702400))

@[reducible] noncomputable def ec55528_3449_1_158 :
    Nat :=
  ec55528_3449_1_98 ec55528_3449_1_26

@[reducible] noncomputable def ec55528_3449_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec55528_3449_1_160 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec55528_3449_1_161 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693625629900900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693625629900900) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 126764939130240978693625629900900))

@[reducible] noncomputable def ec55528_3449_1_162 :
    Nat :=
  Nat.mul (nat_lit 100) ec55528_3449_1_115

@[reducible] noncomputable def ec55528_3449_1_163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95823514524936271316354006371816959967232000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 95823514524936271316354006371816959967232000))

@[reducible] noncomputable def ec55528_3449_1_164 :
    Nat :=
  Nat.mul (nat_lit 100) ec55528_3449_1_140

@[reducible] noncomputable def ec55528_3449_1_165 :
    Nat :=
  ec55528_3449_1_144 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_166 :
    Nat :=
  ec55528_3449_1_143 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113336867647015345979392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 113336867647015345979392))

@[reducible] noncomputable def ec55528_3449_1_168 :
    Nat :=
  Nat.mul (nat_lit 2) ec55528_3449_1_119

@[reducible] noncomputable def ec55528_3449_1_169 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) (nat_lit 1) ec55528_3449_1_63 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 83888720))

@[reducible] noncomputable def ec55528_3449_1_170 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec55528_3449_1_125

@[reducible] noncomputable def ec55528_3449_1_171 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec55528_3449_1_133

@[reducible] noncomputable def ec55528_3449_1_174 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_129

@[reducible] noncomputable def ec55528_3449_1_175 :
    Nat :=
  ec55528_3449_1_7 ec55528_3449_1_127

@[reducible] noncomputable def ec55528_3449_1_176 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 37)) ec55528_3449_1_117

@[reducible] noncomputable def ec55528_3449_1_179 :
    Nat :=
  ec55528_3449_1_98 ec55528_3449_1_50

@[reducible] noncomputable def ec55528_3449_1_180 :
    Nat :=
  Nat.mul (nat_lit 7) ec55528_3449_1_165

@[reducible] noncomputable def ec55528_3449_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_147

@[reducible] noncomputable def ec55528_3449_1_182 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) ec55528_3449_1_152

@[reducible] noncomputable def ec55528_3449_1_183 :
    Nat :=
  ec55528_3449_1_108 ec55528_3449_1_50

@[reducible] noncomputable def ec55528_3449_1_184 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec55528_3449_1_166

@[reducible] noncomputable def ec55528_3449_1_185 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_158

@[reducible] noncomputable def ec55528_3449_1_186 :
    Nat :=
  ec55528_3449_1_143 ec55528_3449_1_3

@[reducible] noncomputable def ec55528_3449_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_155

@[reducible] noncomputable def ec55528_3449_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_156

@[reducible] noncomputable def ec55528_3449_1_189 :
    Nat :=
  ec55528_3449_1_144 ec55528_3449_1_3

@[reducible] noncomputable def ec55528_3449_1_190 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_165

@[reducible] noncomputable def ec55528_3449_1_191 :
    Nat :=
  ec55528_3449_1_143 ec55528_3449_1_52

@[reducible] noncomputable def ec55528_3449_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) ec55528_3449_1_182

@[reducible] noncomputable def ec55528_3449_1_193 :
    Nat :=
  Nat.add ec55528_3449_1_186 (nat_lit 0)

@[reducible] noncomputable def ec55528_3449_1_194 :
    Nat :=
  ec55528_3449_1_144 ec55528_3449_1_52

@[reducible] noncomputable def ec55528_3449_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_187

@[reducible] noncomputable def ec55528_3449_1_196 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_181

@[reducible] noncomputable def ec55528_3449_1_197 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_188

@[reducible] noncomputable def ec55528_3449_1_198 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec55528_3449_1_16 :=
  ec55528_3449_1_145 ec55528_3449_1_43

@[reducible] noncomputable def ec55528_3449_1_199 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20971071)) ec55528_3449_1_190

@[reducible] noncomputable def ec55528_3449_1_200 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_195

@[reducible] noncomputable def ec55528_3449_1_201 :
    Nat :=
  ec55528_3449_1_144 ec55528_3449_1_90

@[reducible] noncomputable def ec55528_3449_1_202 :
    Nat :=
  Nat.mul (nat_lit 10) ec55528_3449_1_191

@[reducible] noncomputable def ec55528_3449_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_197

@[reducible] noncomputable def ec55528_3449_1_204 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) ec55528_3449_1_192

@[reducible] noncomputable def ec55528_3449_1_205 :
    Nat :=
  Nat.mul (nat_lit 64) ec55528_3449_1_194

@[reducible] noncomputable def ec55528_3449_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_196

@[reducible] noncomputable def ec55528_3449_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_204

@[reducible] noncomputable def ec55528_3449_1_208 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_204

@[reducible] noncomputable def ec55528_3449_1_209 :
    Nat :=
  ec55528_3449_1_10 ec55528_3449_1_193

@[reducible] noncomputable def ec55528_3449_1_210 :
    Nat :=
  ec55528_3449_1_208 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_206

@[reducible] noncomputable def ec55528_3449_1_212 :
    Nat :=
  Nat.add ec55528_3449_1_110 ec55528_3449_1_124

@[reducible] noncomputable def ec55528_3449_1_213 :
    Nat :=
  Nat.add ec55528_3449_1_118 ec55528_3449_1_128

@[reducible] noncomputable def ec55528_3449_1_215 :
    Nat :=
  Nat.add ec55528_3449_1_75 ec55528_3449_1_146

@[reducible] noncomputable def ec55528_3449_1_216 :
    Nat :=
  ec55528_3449_1_207 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_217 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_200

@[reducible] noncomputable def ec55528_3449_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_203

@[reducible] noncomputable def ec55528_3449_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113336867647015345979392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_5 ec55528_3449_1_29 ec55528_3449_1_167

@[reducible] noncomputable def ec55528_3449_1_220 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec55528_3449_1_214

@[reducible] noncomputable def ec55528_3449_1_221 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec55528_3449_1_214

@[reducible] noncomputable def ec55528_3449_1_222 :
    Nat :=
  ec55528_3449_1_207 ec55528_3449_1_1

@[reducible] noncomputable def ec55528_3449_1_223 :
    Nat :=
  Nat.add ec55528_3449_1_142 ec55528_3449_1_151

@[reducible] noncomputable def ec55528_3449_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_218

@[reducible] noncomputable def ec55528_3449_1_225 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_210

@[reducible] noncomputable def ec55528_3449_1_226 :
    Nat :=
  Nat.mul (nat_lit 70) ec55528_3449_1_210

@[reducible] noncomputable def ec55528_3449_1_227 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_217

@[reducible] noncomputable def ec55528_3449_1_228 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec55528_3449_1_214

@[reducible] noncomputable def ec55528_3449_1_229 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_210

@[reducible] noncomputable def ec55528_3449_1_230 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec55528_3449_1_216

@[reducible] noncomputable def ec55528_3449_1_231 :
    Nat :=
  ec55528_3449_1_208 ec55528_3449_1_1

@[reducible] noncomputable def ec55528_3449_1_232 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec55528_3449_1_214

@[reducible] noncomputable def ec55528_3449_1_233 :
    Nat :=
  Nat.add ec55528_3449_1_120 ec55528_3449_1_164

@[reducible] noncomputable def ec55528_3449_1_234 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_211

@[reducible] noncomputable def ec55528_3449_1_237 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec55528_3449_1_228

@[reducible] noncomputable def ec55528_3449_1_240 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec55528_3449_1_220

@[reducible] noncomputable def ec55528_3449_1_241 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec55528_3449_1_220

@[reducible] noncomputable def ec55528_3449_1_242 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_227

@[reducible] noncomputable def ec55528_3449_1_243 :
    Nat :=
  ec55528_3449_1_208 ec55528_3449_1_40

@[reducible] noncomputable def ec55528_3449_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_234

@[reducible] noncomputable def ec55528_3449_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec55528_3449_1_220

@[reducible] noncomputable def ec55528_3449_1_246 :
    Nat :=
  Nat.mul (nat_lit 100) ec55528_3449_1_222

@[reducible] noncomputable def ec55528_3449_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_224

@[reducible] noncomputable def ec55528_3449_1_248 :
    Nat :=
  Nat.mul (nat_lit 3) ec55528_3449_1_231

@[reducible] noncomputable def ec55528_3449_1_249 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec55528_3449_1_220

@[reducible] noncomputable def ec55528_3449_1_250 :
    Nat :=
  Nat.add ec55528_3449_1_168 ec55528_3449_1_148

@[reducible] noncomputable def ec55528_3449_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec55528_3449_1_220

@[reducible] noncomputable def ec55528_3449_1_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec55528_3449_1_220

@[reducible] noncomputable def ec55528_3449_1_253 :
    Nat :=
  ec55528_3449_1_207 ec55528_3449_1_40

@[reducible] noncomputable def ec55528_3449_1_254 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec55528_3449_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec55528_3449_1_3 ec55528_3449_1_107 ec55528_3449_1_169

@[reducible] noncomputable def ec55528_3449_1_255 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31691234782560244644200392949759)) ec55528_3449_1_225

@[reducible] noncomputable def ec55528_3449_1_256 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2177807148294006166281820982530020697702400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_4 ec55528_3449_1_107 ec55528_3449_1_157

@[reducible] noncomputable def ec55528_3449_1_257 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec55528_3449_1_240

@[reducible] noncomputable def ec55528_3449_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95823514524936271316354006371816959967232000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_6 ec55528_3449_1_107 ec55528_3449_1_163

@[reducible] noncomputable def ec55528_3449_1_259 :
    Nat :=
  ec55528_3449_1_7 ec55528_3449_1_223

@[reducible] noncomputable def ec55528_3449_1_260 :
    Nat :=
  ec55528_3449_1_208 ec55528_3449_1_81

@[reducible] noncomputable def ec55528_3449_1_261 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_247

@[reducible] noncomputable def ec55528_3449_1_262 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_253

@[reducible] noncomputable def ec55528_3449_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_244

@[reducible] noncomputable def ec55528_3449_1_264 :
    Nat :=
  ec55528_3449_1_207 ec55528_3449_1_81

@[reducible] noncomputable def ec55528_3449_1_265 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_242

@[reducible] noncomputable def ec55528_3449_1_266 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec55528_3449_1_240

@[reducible] noncomputable def ec55528_3449_1_267 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_250

@[reducible] noncomputable def ec55528_3449_1_268 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_261

@[reducible] noncomputable def ec55528_3449_1_269 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_265

@[reducible] noncomputable def ec55528_3449_1_270 :
    Nat :=
  ec55528_3449_1_207 ec55528_3449_1_114

@[reducible] noncomputable def ec55528_3449_1_271 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_263

@[reducible] noncomputable def ec55528_3449_1_272 :
    Nat :=
  ec55528_3449_1_208 ec55528_3449_1_114

@[reducible] noncomputable def ec55528_3449_1_273 :
    Nat :=
  Nat.add ec55528_3449_1_185 ec55528_3449_1_183

@[reducible] noncomputable def ec55528_3449_1_274 :
    Real → Real :=
  ec55528_3449_1_76 ec55528_3449_1_220

@[reducible] noncomputable def ec55528_3449_1_276 :
    Nat :=
  ec55528_3449_1_207 ec55528_3449_1_152

@[reducible] noncomputable def ec55528_3449_1_277 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_268

@[reducible] noncomputable def ec55528_3449_1_278 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_271

@[reducible] noncomputable def ec55528_3449_1_279 :
    Nat :=
  ec55528_3449_1_208 ec55528_3449_1_152

@[reducible] noncomputable def ec55528_3449_1_280 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_269

@[reducible] noncomputable def ec55528_3449_1_281 :
    Real :=
  ec55528_3449_1_123 ec55528_3449_1_228

@[reducible] noncomputable def ec55528_3449_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_280

@[reducible] noncomputable def ec55528_3449_1_283 :
    Nat :=
  ec55528_3449_1_208 ec55528_3449_1_182

@[reducible] noncomputable def ec55528_3449_1_284 :
    Nat :=
  Nat.add ec55528_3449_1_202 ec55528_3449_1_180

@[reducible] noncomputable def ec55528_3449_1_286 :
    Nat :=
  Nat.mul (nat_lit 2) ec55528_3449_1_276

@[reducible] noncomputable def ec55528_3449_1_287 :
    Nat :=
  ec55528_3449_1_207 ec55528_3449_1_182

@[reducible] noncomputable def ec55528_3449_1_288 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_277

@[reducible] noncomputable def ec55528_3449_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113336867647015345979392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_37) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_37 ec55528_3449_1_30 ec55528_3449_1_219

@[reducible] noncomputable def ec55528_3449_1_290 :
    Nat :=
  Nat.add ec55528_3449_1_184 ec55528_3449_1_201

@[reducible] noncomputable def ec55528_3449_1_291 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_278

@[reducible] noncomputable def ec55528_3449_1_293 :
    Nat :=
  Nat.add ec55528_3449_1_174 ec55528_3449_1_213

@[reducible] noncomputable def ec55528_3449_1_294 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec55528_3449_1_107 ec55528_3449_1_245

@[reducible] noncomputable def ec55528_3449_1_295 :
    Nat :=
  ec55528_3449_1_208 ec55528_3449_1_192

@[reducible] noncomputable def ec55528_3449_1_296 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_288

@[reducible] noncomputable def ec55528_3449_1_297 :
    Nat :=
  Nat.mul (nat_lit 65536) ec55528_3449_1_287

@[reducible] noncomputable def ec55528_3449_1_298 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_282

@[reducible] noncomputable def ec55528_3449_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_291

@[reducible] noncomputable def ec55528_3449_1_300 :
    Nat :=
  ec55528_3449_1_207 ec55528_3449_1_192

@[reducible] noncomputable def ec55528_3449_1_301 :
    Real :=
  ec55528_3449_1_274 ec55528_3449_1_63

@[reducible] noncomputable def ec55528_3449_1_302 :
    Nat :=
  ec55528_3449_1_10 ec55528_3449_1_290

@[reducible] noncomputable def ec55528_3449_1_303 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec55528_3449_1_284

@[reducible] noncomputable def ec55528_3449_1_304 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_299

@[reducible] noncomputable def ec55528_3449_1_305 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec55528_3449_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec55528_3449_1_26 ec55528_3449_1_214 ec55528_3449_1_154

@[reducible] noncomputable def ec55528_3449_1_306 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_298

@[reducible] noncomputable def ec55528_3449_1_307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec55528_3449_1_21) :=
  ec55528_3449_1_47 ec55528_3449_1_214 ec55528_3449_1_150

@[reducible] noncomputable def ec55528_3449_1_308 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec55528_3449_1_16 :=
  ec55528_3449_1_38 ec55528_3449_1_198 ec55528_3449_1_198

@[reducible] noncomputable def ec55528_3449_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_296

@[reducible] noncomputable def ec55528_3449_1_310 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_309

@[reducible] noncomputable def ec55528_3449_1_311 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_306

@[reducible] noncomputable def ec55528_3449_1_312 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_309

@[reducible] noncomputable def ec55528_3449_1_313 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_306

@[reducible] noncomputable def ec55528_3449_1_314 :
    Nat :=
  ec55528_3449_1_310 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_315 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693625629900900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) ec55528_3449_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693625629900900) ec55528_3449_1_1 ec55528_3449_1_220 ec55528_3449_1_161

@[reducible] noncomputable def ec55528_3449_1_316 :
    Nat :=
  ec55528_3449_1_313 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec55528_3449_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec55528_3449_1_25 ec55528_3449_1_220 ec55528_3449_1_159

@[reducible] noncomputable def ec55528_3449_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec55528_3449_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec55528_3449_1_17 ec55528_3449_1_220 ec55528_3449_1_149

@[reducible] noncomputable def ec55528_3449_1_319 :
    Nat :=
  ec55528_3449_1_312 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_320 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_304

@[reducible] noncomputable def ec55528_3449_1_321 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec55528_3449_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec55528_3449_1_2 ec55528_3449_1_220 ec55528_3449_1_160

@[reducible] noncomputable def ec55528_3449_1_322 :
    Nat :=
  ec55528_3449_1_311 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_323 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec55528_3449_1_320

@[reducible] noncomputable def ec55528_3449_1_324 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec55528_3449_1_320

@[reducible] noncomputable def ec55528_3449_1_325 :
    Nat :=
  ec55528_3449_1_323 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_326 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_4

@[reducible] noncomputable def ec55528_3449_1_327 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_316

@[reducible] noncomputable def ec55528_3449_1_328 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_314

@[reducible] noncomputable def ec55528_3449_1_329 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec55528_3449_1_322

@[reducible] noncomputable def ec55528_3449_1_330 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec55528_3449_1_319

@[reducible] noncomputable def ec55528_3449_1_331 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_4

@[reducible] noncomputable def ec55528_3449_1_332 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_316

@[reducible] noncomputable def ec55528_3449_1_333 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_6

@[reducible] noncomputable def ec55528_3449_1_334 :
    Nat :=
  ec55528_3449_1_324 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_335 :
    Nat :=
  Nat.mul (nat_lit 70) ec55528_3449_1_316

@[reducible] noncomputable def ec55528_3449_1_336 :
    Nat :=
  Nat.mul (nat_lit 70) ec55528_3449_1_314

@[reducible] noncomputable def ec55528_3449_1_337 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_314

@[reducible] noncomputable def ec55528_3449_1_338 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_6

@[reducible] noncomputable def ec55528_3449_1_339 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_48

@[reducible] noncomputable def ec55528_3449_1_340 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_338

@[reducible] noncomputable def ec55528_3449_1_341 :
    Nat :=
  Nat.mul (nat_lit 2) ec55528_3449_1_325

@[reducible] noncomputable def ec55528_3449_1_342 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_49

@[reducible] noncomputable def ec55528_3449_1_343 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_49

@[reducible] noncomputable def ec55528_3449_1_344 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_5

@[reducible] noncomputable def ec55528_3449_1_345 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_5

@[reducible] noncomputable def ec55528_3449_1_346 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_334

@[reducible] noncomputable def ec55528_3449_1_347 :
    Nat :=
  Nat.add (nat_lit 0) ec55528_3449_1_326

@[reducible] noncomputable def ec55528_3449_1_348 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_334

@[reducible] noncomputable def ec55528_3449_1_349 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_48

@[reducible] noncomputable def ec55528_3449_1_350 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 544451787073501541068694033990644143226879)) ec55528_3449_1_337

@[reducible] noncomputable def ec55528_3449_1_352 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 23955878631234067807011008280542273176862719)) ec55528_3449_1_332

@[reducible] noncomputable def ec55528_3449_1_355 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec55528_3449_1_88 ec55528_3449_1_307

@[reducible] noncomputable def ec55528_3449_1_356 :
    Nat :=
  Nat.mul (nat_lit 1) ec55528_3449_1_342

@[reducible] noncomputable def ec55528_3449_1_357 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_77

@[reducible] noncomputable def ec55528_3449_1_358 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_68

@[reducible] noncomputable def ec55528_3449_1_359 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_37

@[reducible] noncomputable def ec55528_3449_1_360 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_68

@[reducible] noncomputable def ec55528_3449_1_361 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_37

@[reducible] noncomputable def ec55528_3449_1_362 :
    Nat :=
  Nat.mul (nat_lit 1) ec55528_3449_1_349

@[reducible] noncomputable def ec55528_3449_1_363 :
    Nat :=
  Nat.mul (nat_lit 2) ec55528_3449_1_345

@[reducible] noncomputable def ec55528_3449_1_364 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_77

@[reducible] noncomputable def ec55528_3449_1_365 :
    Nat :=
  Nat.mul (nat_lit 100) ec55528_3449_1_339

@[reducible] noncomputable def ec55528_3449_1_366 :
    Nat :=
  Nat.mul (nat_lit 100) ec55528_3449_1_343

@[reducible] noncomputable def ec55528_3449_1_368 :
    Nat :=
  ec55528_3449_1_27 ec55528_3449_1_340

@[reducible] noncomputable def ec55528_3449_1_371 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18889321814091476500479)) ec55528_3449_1_346

@[reducible] noncomputable def ec55528_3449_1_372 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec55528_3449_1_33 ec55528_3449_1_321

@[reducible] noncomputable def ec55528_3449_1_378 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec55528_3449_1_42 ec55528_3449_1_317

@[reducible] noncomputable def ec55528_3449_1_379 :
    Nat :=
  ec55528_3449_1_15 ec55528_3449_1_347

@[reducible] noncomputable def ec55528_3449_1_380 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec55528_3449_1_46 ec55528_3449_1_318

@[reducible] noncomputable def ec55528_3449_1_383 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_112

@[reducible] noncomputable def ec55528_3449_1_384 :
    Nat :=
  Nat.add ec55528_3449_1_246 ec55528_3449_1_226

@[reducible] noncomputable def ec55528_3449_1_385 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_67

@[reducible] noncomputable def ec55528_3449_1_386 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_141

@[reducible] noncomputable def ec55528_3449_1_387 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_141

@[reducible] noncomputable def ec55528_3449_1_388 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_112

@[reducible] noncomputable def ec55528_3449_1_391 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_67

@[reducible] noncomputable def ec55528_3449_1_394 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_155

@[reducible] noncomputable def ec55528_3449_1_395 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_385

@[reducible] noncomputable def ec55528_3449_1_396 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_156

@[reducible] noncomputable def ec55528_3449_1_397 :
    Nat :=
  Nat.mul (nat_lit 69) ec55528_3449_1_387

@[reducible] noncomputable def ec55528_3449_1_398 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_156

@[reducible] noncomputable def ec55528_3449_1_399 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_155

@[reducible] noncomputable def ec55528_3449_1_400 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_131

@[reducible] noncomputable def ec55528_3449_1_401 :
    Real :=
  ec55528_3449_1_257 ec55528_3449_1_249

@[reducible] noncomputable def ec55528_3449_1_402 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_131

@[reducible] noncomputable def ec55528_3449_1_403 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 786431)) ec55528_3449_1_384

@[reducible] noncomputable def ec55528_3449_1_404 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_147

@[reducible] noncomputable def ec55528_3449_1_405 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_187

@[reducible] noncomputable def ec55528_3449_1_406 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_147

@[reducible] noncomputable def ec55528_3449_1_407 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_188

@[reducible] noncomputable def ec55528_3449_1_408 :
    Nat :=
  Nat.mul (nat_lit 65536) ec55528_3449_1_396

@[reducible] noncomputable def ec55528_3449_1_409 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_188

@[reducible] noncomputable def ec55528_3449_1_410 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_187

@[reducible] noncomputable def ec55528_3449_1_411 :
    Nat :=
  Nat.add ec55528_3449_1_302 ec55528_3449_1_199

@[reducible] noncomputable def ec55528_3449_1_412 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_181

@[reducible] noncomputable def ec55528_3449_1_413 :
    Nat :=
  Nat.add ec55528_3449_1_279 ec55528_3449_1_229

@[reducible] noncomputable def ec55528_3449_1_414 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_195

@[reducible] noncomputable def ec55528_3449_1_415 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_195

@[reducible] noncomputable def ec55528_3449_1_416 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_197

@[reducible] noncomputable def ec55528_3449_1_417 :
    Nat :=
  Nat.mul (nat_lit 65536) ec55528_3449_1_407

@[reducible] noncomputable def ec55528_3449_1_418 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_181

@[reducible] noncomputable def ec55528_3449_1_419 :
    Nat :=
  Nat.mul (nat_lit 65536) ec55528_3449_1_405

@[reducible] noncomputable def ec55528_3449_1_420 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_197

@[reducible] noncomputable def ec55528_3449_1_421 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec55528_3449_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec55528_3449_1_52 ec55528_3449_1_220 ec55528_3449_1_254

@[reducible] noncomputable def ec55528_3449_1_422 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 95823514524936271316354006371816959967232000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 95823514524936271316354006371816959967232000) ec55528_3449_1_48 ec55528_3449_1_220 ec55528_3449_1_258

@[reducible] noncomputable def ec55528_3449_1_423 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2177807148294006166281820982530020697702400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2177807148294006166281820982530020697702400) ec55528_3449_1_49 ec55528_3449_1_220 ec55528_3449_1_256

@[reducible] noncomputable def ec55528_3449_1_424 :
    Nat :=
  Nat.add ec55528_3449_1_243 ec55528_3449_1_279

@[reducible] noncomputable def ec55528_3449_1_425 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_200

@[reducible] noncomputable def ec55528_3449_1_426 :
    Nat :=
  Nat.mul (nat_lit 65536) ec55528_3449_1_415

@[reducible] noncomputable def ec55528_3449_1_427 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_196

@[reducible] noncomputable def ec55528_3449_1_428 :
    Nat :=
  Nat.add ec55528_3449_1_209 ec55528_3449_1_303

@[reducible] noncomputable def ec55528_3449_1_429 :
    Nat :=
  Nat.add ec55528_3449_1_230 ec55528_3449_1_283

@[reducible] noncomputable def ec55528_3449_1_430 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_196

@[reducible] noncomputable def ec55528_3449_1_431 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_200

@[reducible] noncomputable def ec55528_3449_1_432 :
    Nat :=
  Nat.add ec55528_3449_1_262 ec55528_3449_1_272

@[reducible] noncomputable def ec55528_3449_1_433 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_203

@[reducible] noncomputable def ec55528_3449_1_434 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_203

@[reducible] noncomputable def ec55528_3449_1_435 :
    Nat :=
  Nat.add ec55528_3449_1_267 ec55528_3449_1_273

@[reducible] noncomputable def ec55528_3449_1_436 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_218

@[reducible] noncomputable def ec55528_3449_1_437 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_217

@[reducible] noncomputable def ec55528_3449_1_438 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_206

@[reducible] noncomputable def ec55528_3449_1_439 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_218

@[reducible] noncomputable def ec55528_3449_1_440 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_206

@[reducible] noncomputable def ec55528_3449_1_441 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_217

@[reducible] noncomputable def ec55528_3449_1_442 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1717985279999)) ec55528_3449_1_429

@[reducible] noncomputable def ec55528_3449_1_443 :
    Nat → Nat :=
  Nat.add ec55528_3449_1_438

@[reducible] noncomputable def ec55528_3449_1_444 :
    Nat :=
  ec55528_3449_1_20 ec55528_3449_1_432

@[reducible] noncomputable def ec55528_3449_1_445 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_224

@[reducible] noncomputable def ec55528_3449_1_446 :
    Nat :=
  Nat.mul (nat_lit 3) ec55528_3449_1_440

@[reducible] noncomputable def ec55528_3449_1_447 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_224

@[reducible] noncomputable def ec55528_3449_1_448 :
    Nat :=
  Nat.add ec55528_3449_1_286 ec55528_3449_1_260

@[reducible] noncomputable def ec55528_3449_1_449 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_227

@[reducible] noncomputable def ec55528_3449_1_450 :
    Nat :=
  Nat.add ec55528_3449_1_270 ec55528_3449_1_279

@[reducible] noncomputable def ec55528_3449_1_451 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_227

@[reducible] noncomputable def ec55528_3449_1_452 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_211

@[reducible] noncomputable def ec55528_3449_1_453 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_211

@[reducible] noncomputable def ec55528_3449_1_454 :
    Nat :=
  Nat.add ec55528_3449_1_295 ec55528_3449_1_248

@[reducible] noncomputable def ec55528_3449_1_455 :
    Nat :=
  Nat.mul (nat_lit 65536) ec55528_3449_1_453

@[reducible] noncomputable def ec55528_3449_1_456 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_242

@[reducible] noncomputable def ec55528_3449_1_457 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_242

@[reducible] noncomputable def ec55528_3449_1_458 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_247

@[reducible] noncomputable def ec55528_3449_1_460 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_234

@[reducible] noncomputable def ec55528_3449_1_461 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_234

@[reducible] noncomputable def ec55528_3449_1_462 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113336867647015345979392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_67) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_67 ec55528_3449_1_214 ec55528_3449_1_289

@[reducible] noncomputable def ec55528_3449_1_463 :
    Nat :=
  ec55528_3449_1_20 ec55528_3449_1_450

@[reducible] noncomputable def ec55528_3449_1_464 :
    Nat :=
  ec55528_3449_1_28 ec55528_3449_1_448

@[reducible] noncomputable def ec55528_3449_1_465 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_265

@[reducible] noncomputable def ec55528_3449_1_466 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_244

@[reducible] noncomputable def ec55528_3449_1_467 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_244

@[reducible] noncomputable def ec55528_3449_1_468 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_261

@[reducible] noncomputable def ec55528_3449_1_469 :
    Nat :=
  Nat.mul (nat_lit 65536) ec55528_3449_1_460

@[reducible] noncomputable def ec55528_3449_1_470 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_265

@[reducible] noncomputable def ec55528_3449_1_471 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_261

@[reducible] noncomputable def ec55528_3449_1_472 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_263

@[reducible] noncomputable def ec55528_3449_1_473 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_268

@[reducible] noncomputable def ec55528_3449_1_474 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_269

@[reducible] noncomputable def ec55528_3449_1_475 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_468

@[reducible] noncomputable def ec55528_3449_1_476 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_263

@[reducible] noncomputable def ec55528_3449_1_477 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_269

@[reducible] noncomputable def ec55528_3449_1_478 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_268

@[reducible] noncomputable def ec55528_3449_1_479 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_277

@[reducible] noncomputable def ec55528_3449_1_480 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_271

@[reducible] noncomputable def ec55528_3449_1_481 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_474

@[reducible] noncomputable def ec55528_3449_1_482 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_271

@[reducible] noncomputable def ec55528_3449_1_483 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_280

@[reducible] noncomputable def ec55528_3449_1_484 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_280

@[reducible] noncomputable def ec55528_3449_1_485 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_277

@[reducible] noncomputable def ec55528_3449_1_486 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_288

@[reducible] noncomputable def ec55528_3449_1_487 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 126764939130240978693625629900900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 126764939130240978693625629900900) ec55528_3449_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 126764939130240978693625629900900) ec55528_3449_1_40 ec55528_3449_1_240 ec55528_3449_1_315

@[reducible] noncomputable def ec55528_3449_1_488 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_282

@[reducible] noncomputable def ec55528_3449_1_489 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_278

@[reducible] noncomputable def ec55528_3449_1_490 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_288

@[reducible] noncomputable def ec55528_3449_1_491 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_282

@[reducible] noncomputable def ec55528_3449_1_492 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec55528_3449_1_480

@[reducible] noncomputable def ec55528_3449_1_493 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_278

@[reducible] noncomputable def ec55528_3449_1_494 :
    Nat :=
  ec55528_3449_1_311 ec55528_3449_1_298

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Formula_Assemble
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Assemble the correction formula

Apply the calculus to the template term-by-term. We score_approx one round on
integer coefficients and one round on their sum. Finally we check the
mass and leaf estimates, taking more rounds than necessary for simplicity.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula

open Window Series

variable (p : Setup)

/-- Number of Newton rounds used to construct the formula. -/
def rounds : ℕ := p.B ^ 2

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_Wave
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gaussian and Hermite waves

For the real place calculations in Tate's thesis and the diagonal
restriction of Eisenstein series. The Fourier convention throughout
is the negative-sign one.
-/

section

noncomputable section

open Filter MeasureTheory
open scoped SchwartzMap ContDiff Real

namespace OAI.NumberTheory.Transcendence.Wave

/-! ## A Hermite recursion

The same family works simultaneously for Fourier, Mellin and hyperbolic
orbit integrals. Use a monic recurrence at variance `a` so no square roots
enter.
-/

variable (k : ℕ)

/-! ## Mellin transform -/

open Set

/-- Meromorphic factor by recurrence. -/
def J : ℕ → ℂ → ℂ
  | 0 => Complex.Gammaℝ
  | 1 => fun s => Complex.Gammaℝ (s+1)
  | k+2 => fun s => J (k+1) (s+1) - (k+1:ℂ)*a * J k s

end OAI.NumberTheory.Transcendence.Wave
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Clip
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clipping a product of numerical expansions

Each factor has an exact expansion in short integer terms times powers
of two; exponents near or outside two cutoffs will be exceptional.
We need the exceptional factors to be sparse.

* Preliminary clipping below an input exponent, paid using a bound
  on the **whole** input.
* Truncate away products with too many low terms, paying a small error.
  Here it's crucial that we bound high terms only in aggregate with
  the ordinary terms (by subtraction).
* Clip positive **combined** exponents for free modulo 2.
* Thus even high terms are sparse in each surviving product.

See `clip_prod` and `Clip.high_bound`.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I : Type} [Fintype I]

open Finset

instance instDecidableClip (B L w N : ℕ) (d : ℤ) (e : I → ℤ) : Decidable (Clip B L w N d e) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Disk
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk identity and genus control in port maps

We adapt the rotation-system argument used in
*Exponential approximate stabilizer rank and Pauli tests for product states*
(especially diagonal-compression and diagonal-assembly; cf. `OAI/LinearAlgebra/SpectralBooks`
for related earlier planar maps). For patch replacement and meso-cutting we
need an embedding/genus invariant with concise composition and verification.
Here instead of defining surfaces, we directly keep track of the intersection
pairing on flows. In these definitions the vertex type is intended to be finite.

Assign to darts vectors in a rational plane, summing to zero at each vertex
and canceling across each internal edge. At each vertex the four vectors,
taken in *port order*, form a closed polygon. For a map in an oriented disk,
the sum of their signed areas equals that of the polygon traced out by the
exposed vectors in boundary order. We take that as the disk condition.

The disk condition on a connected map can be certified locally via the
usual face count; and we can preserve it when replacing a patch by another
disk (in some appropriate boundary order). When we instead glue disks along
many cables, each cable contributes one degree of freedom potentially
violating the disk condition; we can still deduce a sparsity bound on minors.
These results are proved separately.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type}

/-- Closed port map of limited genus (at most k linear constraints
suffice to test that a flow pairs trivially with everything). -/
def Limited (G : Map V) (k : ℕ) : Prop :=
  ∃ test : (Dart V → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ u : Dart V → Plane,
    G.Flow [] u → test (fun d => (u d).1) = 0 → totalArea u = 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Euler certificate of the disk identity

The cut faces are the orbits of the corner permutation, with breaks at
the boundary stubs. We show that for connected maps with nonempty boundary
the disk identity is characterized by:

* a dimension count on the space of cut-face potentials (Euler formula),
* an order condition on the cut faces running along the boundary.

This is a discrete Stokes argument using duality: disk is equivalent to
the possibility of integrating every flow into cut-face potentials
with prescribed boundary traces.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler

open Function Module
open scoped Classical

variable {V : Type}

def rot : Equiv.Perm (Dart V) :=
  (Equiv.refl V).prodCongr (Equiv.addRight 1)

theorem rot_apply (d : Dart V) : rot d = (d.1,d.2+1) := rfl

def face (G : Map V) : Equiv.Perm (Dart V) :=
  G.involutive.toPerm.trans rot

theorem face_apply (G : Map V) (d : Dart V) :
    face G d = rot (G.flip d) := rfl

structure Net (V : Type) (b : ℕ) where
  g : Map V
  t : Fin b → Dart V
  inj : Injective t
  fixed : ∀ i, g.flip (t i) = t i
  conn : g.Preconn

namespace Net

variable {b : ℕ} (n : Net V b)

def boundary : List (Dart V) := List.ofFn n.t

theorem mem (i : Fin b) : n.t i ∈ n.boundary := by simp [boundary]

theorem nodup : n.boundary.Nodup := List.nodup_ofFn.mpr n.inj

theorem fixed_of_mem (d : Dart V) (hd : d ∈ n.boundary) : n.g.flip d = d := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hd
  exact n.fixed i

theorem other {d : Dart V} (hd : d ∉ n.boundary) : n.g.flip d ∉ n.boundary :=
  fun he => hd (by rwa [← n.g.flip_flip d, n.fixed_of_mem _ he])

def A : Submodule ℚ (Dart V → ℚ) where
  carrier := {x | ∀ d ∉ n.boundary, x (n.g.flip d) = -x d}
  add_mem' hx hy := fun d hd => by
    simp only [Pi.add_apply, hx d hd, hy d hd, neg_add]
  zero_mem' := fun _ _ => by simp
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

def B : n.A →ₗ[ℚ] (V → ℚ) where
  toFun x v := ∑ p, x.val (v,p)
  map_add' _ _ := by ext; simp [Finset.sum_add_distrib]
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

theorem flow_iff (x : n.A) : n.g.Flow n.boundary x.val ↔ n.B x = 0 :=
  ⟨fun h => funext h.sum, fun h => ⟨fun v => congrFun h v, x.property⟩⟩

def C : Submodule ℚ (Dart V → ℚ) where
  carrier := {c | ∀ d ∉ n.boundary, c (face n.g d) = c d}
  add_mem' hx hy := fun d hd => by simp [hx d hd, hy d hd]
  zero_mem' := fun _ _ => rfl
  smul_mem' r _ hx := fun d hd => by simp [hx d hd]

theorem cross (c : n.C) {d : Dart V} (hd : d ∉ n.boundary) :
    c.val (rot d) = c.val (n.g.flip d) := by
  simpa [face_apply] using c.property _ (n.other hd)

def deriv (c : Dart V → ℚ) (d : Dart V) : ℚ := c (rot d) - c d

theorem flow_deriv (c : n.C) : n.g.Flow n.boundary (deriv c.val) := by
  constructor
  · intro v
    unfold deriv
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) fun p => c.val (v,p))
  · intro d hd
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp [deriv, h, n.cross c hd]

def toFlow {x : Dart V → ℚ} (hx : n.g.Flow n.boundary x) : LinearMap.ker n.B :=
  ⟨⟨x,hx.neg⟩, (n.flow_iff _).mp hx⟩

def D [NeZero b] : n.C →ₗ[ℚ] LinearMap.ker n.B × ℚ where
  toFun c := (n.toFlow (n.flow_deriv c), c.val (n.t 0))
  map_add' x y := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (x.val + y.val) d = deriv x.val d + deriv y.val d
    simp [deriv] <;> ring
  map_smul' r x := by
    refine Prod.ext (Subtype.ext <| Subtype.ext <| funext ?_) rfl
    intro d
    change deriv (r • x.val) d = r • deriv x.val d
    simp [deriv, mul_sub]

theorem D_injective [NeZero b] : Injective n.D := by
  rw [injective_iff_map_eq_zero]
  intro c hc
  have h₀ : c.val (n.t 0) = 0 := congrArg Prod.snd hc
  have h (d : Dart V) : c.val (rot d) = c.val d :=
    sub_eq_zero.mp (congrArg (fun p => p.1.val.val d) hc)
  have hp' (v : V) : ∀ p : Port, c.val (v,p) = c.val (v,0) := by
    exact cycle_induction rfl (fun p ih => (h (v,p)).trans ih)
  have hp (d : Dart V) : c.val d = c.val (d.1,0) := hp' _ _
  refine Subtype.ext (funext fun d => ?_)
  change c.val d = 0
  rw [← h₀, hp d, hp (n.t 0)]
  refine (n.conn _ _).const (fun v => c.val (v,0)) ?_
  intro d
  by_cases hd : d ∈ n.boundary
  · rw [n.fixed_of_mem d hd]
  · rw [← hp d, ← hp (n.g.flip d), ← n.cross c hd, h]

theorem sum_single_port (d : Dart V) (v : V) :
    ∑ p, single d (v,p) = single d.1 v := by
  obtain ⟨w,q⟩ := d
  by_cases h : v = w <;> simp [single, h]

def endSpike (i : Fin b) : n.A := ⟨single (n.t i), by
  intro d hd
  have h : d ≠ n.t i := by rintro rfl; exact hd (n.mem i)
  have k : n.g.flip d ≠ n.t i := fun e => n.other hd (e.symm ▸ n.mem i)
  simp [single,h,k]⟩

theorem B_endSpike (i : Fin b) :
    n.B (n.endSpike i) = single (n.t i).1 := funext (sum_single_port _)

def spike (d : Dart V) : n.A := ⟨single d - single (n.g.flip d), by
  intro p _
  simp [single, n.g.involutive.injective.eq_iff,
    show n.g.flip p = d ↔ p = n.g.flip d from n.g.involutive.eq_iff]
  split_ifs <;> rfl⟩

theorem B_spike (d : Dart V) :
    n.B (n.spike d) = single d.1 - single (n.g.flip d).1 := by
  ext v
  simp [B, spike, Finset.sum_sub_distrib, sum_single_port]
theorem endSpike_t (i j : Fin b) : (n.endSpike i).val (n.t j) = single i j := by
  simp [endSpike, single, n.inj.eq_iff]

theorem spike_t (d : Dart V) (j : Fin b) : (n.spike d).val (n.t j) = 0 := by
  have h : n.t j = n.g.flip d ↔ n.t j = d := by rw [← n.g.involutive.eq_iff, n.fixed]
  simp [spike, single, h]; split_ifs <;> simp

theorem range_single [NeZero b] (v : V) : ∃ z, n.B z = single v := by
  refine (n.conn (n.t 0).1 v).induct (P := fun w => ∃ z, n.B z = single w) ⟨_, n.B_endSpike _⟩ ?_
  rintro w p ⟨z,hz⟩
  exact ⟨z - n.spike (w,p), by rw [map_sub, hz, B_spike]; simp⟩

theorem B_surjective [Fintype V] [NeZero b] : Surjective n.B := by
  choose z hz using n.range_single
  intro f
  refine ⟨∑ v, f v • z v, ?_⟩
  ext
  simp [map_sum, hz, single]

section Area

variable [Fintype V]

def discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ) : n.A →ₗ[ℚ] ℚ where
  toFun y := ∑ d, a d * y.val d - ∑ i, w i * y.val (n.t i)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' r _ := by simp [mul_left_comm _ r, mul_sub, Finset.mul_sum]

theorem discrepancy_endSpike (a : Dart V → ℚ) (w : Fin b → ℚ) (i : Fin b) :
    n.discrepancy a w (n.endSpike i) = a (n.t i) - w i := by
  simp only [discrepancy, LinearMap.coe_mk, AddHom.coe_mk, endSpike_t, dot_single]
  simp [endSpike, dot_single]

theorem discrepancy_spike (a : Dart V → ℚ) (w : Fin b → ℚ) (d : Dart V) :
    n.discrepancy a w (n.spike d) = a d - a (n.g.flip d) := by
  simp [discrepancy, spike_t]
  simp [spike, mul_sub, Finset.sum_sub_distrib, dot_single]

variable [NeZero b]

theorem exact_discrepancy (a : Dart V → ℚ) (w : Fin b → ℚ)
    (h : ∀ y, n.B y = 0 → n.discrepancy a w y = 0) :
    ∃ s : V → ℚ, (∀ i, a (n.t i) - w i = s (n.t i).1) ∧
      (∀ d, a d - a (n.g.flip d) = s d.1 - s (n.g.flip d).1) := by
  have k (y z : n.A) (e : n.B y = n.B z) :
      n.discrepancy a w y = n.discrepancy a w z := by
    rw [← sub_eq_zero, ← map_sub]; exact h _ (by simp [e])
  choose u hu using n.range_single
  refine ⟨fun v => n.discrepancy a w (u v), ?_, ?_⟩
  · intro i
    rw [← n.discrepancy_endSpike]; apply k
    rw [B_endSpike, hu]
  · intro d
    rw [← n.discrepancy_spike, ← map_sub]; apply k
    rw [B_spike, map_sub, hu, hu]

def Follows (c : Dart V → ℚ) :=
  ∀ i, c (face n.g (n.t i)) = c (n.t (i+1))

end Area

theorem finrank_restrict [Fintype V] (S : Submodule ℚ (Dart V → ℚ)) (P : Dart V → Prop)
    (h : Bijective (fun c : S => fun d : Subtype P => c.val d.val)) :
    finrank ℚ S = Nat.card (Subtype P) := by
  let f : S →ₗ[ℚ] (Subtype P → ℚ) := {
    toFun := fun c d => c.val d.val
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
  }
  rw [(LinearEquiv.ofBijective f h).finrank_eq, finrank_pi, Nat.card_eq_fintype_card]

theorem finrank_A [Fintype V] {K : Type} [LinearOrder K]
    (key : Dart V → K) (hi : Injective key) (P : Dart V → Prop)
    (hp : ∀ d, P d ↔ d ∈ n.boundary ∨ key d < key (n.g.flip d)) :
    finrank ℚ n.A = Nat.card (Subtype P) := by
  rw [finrank_restrict n.A P]
  constructor
  · intro x y e
    have h d (hd : P d) : x.val d = y.val d := congrFun e ⟨d,hd⟩
    ext d
    by_cases hd : d ∈ n.boundary
    · exact h d ((hp d).mpr (.inl hd))
    rcases lt_trichotomy (key d) (key (n.g.flip d)) with hlt|he|hgt
    · exact h d ((hp d).mpr (.inr hlt))
    · have zero (z : n.A) : z.val d = 0 := neg_eq_self.mp
        (by rw [← z.property _ hd, ← hi he])
      rw [zero, zero]
    · rw [← neg_inj, ← x.property d hd, ← y.property d hd]
      apply h; rw [hp, flip_flip]; exact .inr hgt
  · intro f
    let x d := if h : P d then f ⟨d,h⟩ else
      if h : P (n.g.flip d) then -f ⟨_,h⟩ else 0
    refine ⟨⟨x,?_⟩, ?_⟩
    · intro d hd
      simp only [x, flip_flip]
      have : P d → ¬ P (n.g.flip d) := by
        simp [hp, hd, n.other hd]
        exact fun h => h.le
      split_ifs <;> simp_all
    · funext d
      exact dite_eq_left d.property

end Net

/-! ## Certifying cut-face roots

For a permutation of a finite set, with marked places to cut after, assign
labels canonically determining whether each node is the root of its run
(last element for a chain, minimum key for a cycle). Label also carries
the mark at the end of the run, if any. The check is local along the permutation.
-/

namespace Net

variable {M b : ℕ} (n : Net V b) (r : Runs (Dart V) M b)
    (perm : r.perm = face n.g)
    (mark : ∀ d i, r.mark d = some i ↔ d = n.t i)

include mark

theorem marked (d : Dart V) : d ∈ n.boundary ↔ r.mark d ≠ none := by
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    simp [(mark (n.t i) i).mpr rfl]
  · intro h
    obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp h
    rw [(mark _ i).mp hi]
    exact n.mem i

include perm

theorem mem_C (c : Dart V → ℚ) :
    c ∈ n.C ↔ ∀ d, c (r.root d) = c d := by
  constructor
  · intro hc
    apply r.invariant
    intro d hd
    rw [perm]
    exact hc d (by simp [n.marked r mark,hd])
  · intro hc d hd
    have : r.mark d = none := by simpa [n.marked r mark] using hd
    rw [← perm, ← hc (r.perm d), r.root_next d this, hc]

theorem finrank_C [Fintype V] :
    finrank ℚ n.C = Nat.card {d // r.root d = d} := by
  apply finrank_restrict
  constructor
  · intro c c' e
    ext d
    rw [← (n.mem_C r perm mark _).mp c.property d, ← (n.mem_C r perm mark _).mp c'.property d]
    exact congrFun e ⟨_, r.root_root _⟩
  · intro f
    let c d := f ⟨r.root d, r.root_root d⟩
    have hc : c ∈ n.C :=
      (n.mem_C r perm mark _).mpr fun d => congrArg f (Subtype.ext (r.root_root d))
    exact ⟨⟨c,hc⟩, funext fun d => congrArg f (Subtype.ext d.property)⟩

variable [NeZero b]

theorem follows_iff : (∀ c : n.C, n.Follows c.val) ↔ r.Ordered := by
  constructor
  · intro h d i hi
    obtain rfl := (mark d i).mp hi
    change r.mark (r.root _) = _
    rw [mark]
    let c (d : Dart V) : ℚ := if r.root d = n.t (i+1) then 1 else 0
    have hc : c ∈ n.C := by rw [n.mem_C r perm mark]; simp [c,r.root_root]
    have he : c (r.perm (n.t i)) = c (n.t (i+1)) := by rw [perm]; exact h ⟨c,hc⟩ i
    have k : r.root (n.t (i+1)) = n.t (i+1) :=
      r.root_stop _ ((n.marked r mark _).mp (n.mem _))
    simpa [c,k] using he
  · intro h c i
    have e : r.root (r.perm (n.t i)) = n.t (i+1) :=
      (mark _ _).mp (h _ i ((mark _ i).mpr rfl))
    rw [← perm, ← e, (n.mem_C r perm mark _).mp c.property]

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interfaces for disk theorems

* `HasOpenLift`: ordering exposed stubs for substitution
* `SparseGenus`: sparse minors from low rank
* `HasPanelCert`: locally certifiable disk/terminals

-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

class SparseGenus : Prop where
  sparse {V : Type} [Finite V] {G : Map V} {k : ℕ} :
    G.Limited k → G.Sparse k

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Panel checker

Use canonical names (rooted at terminal zero), the Euler certificate, and
two sums for the Euler relation. All the checks are radius-one.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Map Map.Euler Function

namespace PanelChecker

open scoped Classical
variable {M b : ℕ} {V : Type}

def mark (t : Option (Fin b)) (p : Port) := if p = 0 then t else none

def key (n : Fin M) (t : Option (Fin b)) (p : Port) : Fin (8*M) :=
  ⟨4*n.val + p.val + (if mark t p = none then 4*M else 0), by
    have : p.val < 4 := p.isLt; split <;> omega⟩

def runs (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name) :
    Runs (Dart V) (8*M) b where
  perm := face G
  mark d := mark (t d.1) d.2
  key d := key (name d.1) (t d.1) d.2
  inj := by
    rintro ⟨v,p⟩ ⟨w,q⟩ e
    have h := congrArg Fin.val e
    simp only [key] at h
    have : p.val < 4 := p.isLt
    have : q.val < 4 := q.isLt
    obtain ⟨h₁,h₂⟩ : name v = name w ∧ p.val = q.val := by split_ifs at h <;> omega
    exact Prod.ext (hi h₁) (Fin.ext h₂)
  priority := by
    intro d e hd he
    rw [Fin.le_def]
    simp [key,hd,he]
    have : d.2.val < 4 := d.2.isLt; omega


section Criterion

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi

theorem mark_eq (v : V) (p : Port) (i : Fin b) :
    (R).mark (v,p) = some i ↔ p = 0 ∧ t v = some i := by
  simp [runs,mark]

theorem each_iff (i : Fin b) :
    (∃! d, (R).mark d = some i) ↔ ∃! v, t v = some i := by
  simp [ExistsUnique, mark_eq]

def CountEq (r : Runs (Dart V) (8*M) b) :=
  Nat.card {d // r.root d = d} + Nat.card V =
    Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (G.flip d)} + 1

end Criterion

def count (P : Port → Prop) := Nat.card (Subtype P)

theorem count_le (P : Port → Prop) : count P ≤ 4 := by
  simpa [count,Port] using Nat.card_le_card_of_injective _ (Subtype.val_injective (p := P))

theorem sum_count [Fintype V] (P : Dart V → Prop) :
    ∑ v, count (fun p => P (v,p)) = Nat.card (Subtype P) := by
  simp only [count, Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp only [Finset.card_filter, Fintype.sum_prod_type]

abbrev Tags (M b : ℕ) := Port → Runs.Label (8*M) b
abbrev Data (M b : ℕ) := Option (Fin b) × Fin M × Tags M b

def code (d : Dart (Data M b)) := key d.1.2.1 d.1.1 d.2

def nextLabel (e : Env (Data M b)) (p : Port) :=
  (e.nbr p).1.2.2 ((e.nbr p).2+1)

def Generate (e : Env (Data M b)) :=
  ∀ p, Runs.Check (code (e.self,p)) (mark e.self.1 p) (e.self.2.2 p) (nextLabel e p)

def left (e : Env (Data M b)) :=
  count (fun p => (e.self.2.2 p).1 = code (e.self,p)) + 1

def right (e : Env (Data M b)) :=
  count fun p => mark e.self.1 p ≠ none ∨ code (e.self,p) < code (e.nbr p)

def Verify [NeZero b] (e : Env (Data M b)) :=
  (e.self.1 ≠ none → code (e.nbr 0) = code (e.self,0)) ∧
  (∀ p i, mark e.self.1 p = some i → (nextLabel e p).2.2 = some (i+1))

section Data

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

def view (c : V → Tags M b) (v : V) : Env (Data M b) :=
  G.env (fun x => (t x,name x,c x)) v

variable (hi : Injective name)
local notation "R" => runs G t name hi
local notation "E" => view G t name

include hi

theorem generate_iff (c : V → Tags M b) :
    (∀ v, Generate (E c v)) ↔ c = fun v p => (R).label (v,p) := by
  constructor
  · intro h
    exact funext fun v => funext fun p =>
      congrFun ((R).unique (fun d => c d.1 d.2) (fun d => h d.1 d.2)) (v,p)
  · rintro rfl v p; exact (R).valid (v,p)

theorem gen_unique : ∃! c, ∀ v, Generate (E c v) := by
  simp [generate_iff G t name hi]

end Data

variable (N : NameScheme M) (S : SumScheme M 5)

abbrev alphabet (b : ℕ) := N.alphabet × Tags M b × S.alphabet × S.alphabet

set_option exponentiation.threshold 1100 in
theorem card : Nat.card (alphabet N S b) ≤ (M+b+2)^1000 := by
  simp only [alphabet, Tags, Runs.Label, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    show Nat.card (Option (Fin b)) = b+1 by simp [Nat.card_eq_fintype_card], Port]
  let u := M+b+2
  have hu : 2 ≤ u := by omega
  have h8 : 8*u ≤ u^4 := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right _ (show 2^3 ≤ _ from Nat.pow_le_pow_left hu _)
  have hM : 8*M ≤ u^4 := by omega
  have hb : b+1 ≤ u^1 := by rw [pow_one]; omega
  have hN := N.card.trans (Nat.pow_le_pow_left (show M+2 ≤ u by omega) _)
  have hS := S.card.trans (Nat.pow_le_pow_left (show M+5+2 ≤ u^4 by omega) _)
  apply (Nat.mul_le_mul hN (Nat.mul_le_mul
    (Nat.pow_le_pow_left (Nat.mul_le_mul hM (Nat.mul_le_mul hM hb)) 4)
    (Nat.mul_le_mul hS hS))).trans
  simp only [← pow_add, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by decide)

variable [NeZero b]

local notation "Local" => Env (Option (Fin b) × alphabet N S b)

def project (e : Local) : Env (Data M b) :=
  e.map fun x => (x.1,N.name x.2.1,x.2.2.1)

structure Fill (e : Local) : Prop where
  names : N.test (e.map fun x => x.2.1) (root e.self.1)
  tags : Generate (project N S e)
  lhs : S.test (e.map fun x => x.2.2.2.1) (root e.self.1) (left (project N S e))
  rhs : S.test (e.map fun x => x.2.2.2.2) (root e.self.1) (right (project N S e))

def Accept (e : Local) :=
  Verify (project N S e) ∧
  S.total e.self.2.2.2.1 = S.total e.self.2.2.2.2 + 1

section Proof

variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)

def loc (c : V → alphabet N S b) (v : V) : Local :=
  G.env (fun x => (t x,c x)) v

include hr

local notation "L" => loc N S G t

theorem fill_unique (hm : Nat.card V ≤ M) (conn : G.Preconn) :
    ∃! c, ∀ v, Fill N S (L c v) := by
  have hu := root_unique t hr
  obtain ⟨n, hn, un⟩ := N.valid G _ hm hu conn
  let name := N.name ∘ n
  have hi : Injective name := (N.sound G _ hu n hn).2.1
  obtain ⟨p, hp, up⟩ := gen_unique G t name hi
  let e := view G t name p
  obtain ⟨a, ha, ua⟩ := S.valid G _ hm hu conn (left ∘ e)
    (fun _ => Nat.succ_le_succ (count_le _))
  obtain ⟨b', hb, ub⟩ := S.valid G _ hm hu conn (right ∘ e)
    (fun _ => (count_le _).trans (by decide))
  refine ⟨fun v => (n v,p v,a v,b' v), fun v => ⟨hn v,hp v,ha v,hb v⟩, ?_⟩
  intro c hc
  have hn' : (fun v => (c v).1) = n := un _ fun v => (hc v).names
  subst n
  have hp' : (fun v => (c v).2.1) = p := up _ fun v => (hc v).tags
  subst p
  have ha' : (fun v => (c v).2.2.1) = a := ua _ fun v => (hc v).lhs
  have hb' : (fun v => (c v).2.2.2) = b' := ub _ fun v => (hc v).rhs
  rw [← ha', ← hb']

end Proof

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Routing boundary flows and a minor sparsity estimate

For the sparsity estimate see the last two sections.

Every connected port map, irrespective of genus, allows routing arbitrary
zero-sum flows on its exposed stubs in *some* boundary order, achieving the
corresponding area exactly. The routing can be taken linear.

We simply merge the cyclic words at vertices along a spanning tree, using
the rotation given by port order, and setting non-tree edges to zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

variable {V : Type} {G : Map V}


namespace Route

abbrev Endo (V : Type) := (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)


end Route

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

/-! ## Simple minor edge bound

Here we give a direct proof, bypassing Euler's formula.

Take independent uniform colors (red, green, blue) at vertices. In each red
vertex list, group the neighbors two at a time. A green-blue pair is a slot.
Given parameters, one scalar per slot, we send the first flow (x-coordinate)
along red-green edges corresponding to slots, and the second flow along
red-blue edges, using the slot parameter in both cases.

Crucially, total signed area is **positive definite** in the parameters:
at each red vertex each slot contributes a square and different slots don't
interact. At every other vertex one of the flows is absent, so area is zero.

Thus the linear constraints for balancing and testing the flows must be
injective: if they vanish we'd have total area zero. This bounds the number
of slots by 2·(number of relevant vertices) + k, controlling total list
length after averaging over colors.
-/
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_HostVerify
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A host for the score

We give one simple Host whose counts are the universal score (plus an
indicator). Certificate state at each site together with the neighboring
states can be packed onto cables. Thus our distributed local checks give
a local tensor; net signs of global states (sum of products of tensor outputs)
compute the score because of the uniqueness of trace certificates.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

/-! ## Computing the score by a local check with state -/

variable {s}

/-! ## Complexity of the local check -/

/-! ## Cable packing

Each cable contains the owner's state, and from the other end the neighbor's
state. A normal local use encodes a whole star in this way. There is also
room reserved for a special case, when all bits are true, enabling a unit
contribution to the count.
-/

def hot (s : Scale) : s.Cables := fun _ _ => true

/-! ## Global cable compatibility -/

def hotWire (s : Scale) : s.Wiring :=
  ⟨fun _ => hot s, fun _ _ _ => rfl⟩

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_HostSimulate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Simulating a soup

It remains to show the score universal. Fix a small, simple soup to simulate.

* Define legal payloads, ordinary (blank or soup row) and exterior (according
  to the site header: identifier, input bit, pin). These have the charges
  of the corresponding soup contribution and also handle three special
  addresses: one checks the configuration size bound, two check that the
  exponent agrees with the pin.
* The local format of the soup lets us test payload legality. By pair lifting
  there is an input which will enforce legality via the packet permissions,
  including unique associated script. We take this input for our simulation.
* There is no circularity: legality is defined for **all** headers, including
  both values of the input bit. It will then work in particular at the bits
  of this very input.
* Thus the score on this input counts ordered arrays of legal ordinary packets,
  with exterior packets forced, subject to address thresholds. Check this
  counts exactly the multisets in the corresponding soup pin count on the
  same input.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable {s : Scale}

namespace Sim
variable {A : Soup s}

/-! ## Soup charges in notes -/

/-! ## Legal payloads -/

def base (s : Scale) : s.pid := fun _ => false

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Grafting open networks

For building the tree-shaped pieces we use basic operations on open
networks, with lists for the ordered boundaries.

Here we give the grafting operation on the underlying maps, and
verify the disk and connectivity properties; we also define open
evaluation and show the evaluation formula for grafting.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

structure Network (V : Type) where
  graph : Map V
  rule : V → LocalRule

namespace Network

variable {V W : Type}

abbrev States (A : Network V) := ∀ v, (A.rule v).state

def weight (A : Network V) (s : A.States) : ℤ := ∏ᶠ v, (A.rule v).wt (s v)

structure Good (A : Network V) (l : List (Dart V)) : Prop where
  nodup : l.Nodup
  stub (d) (hd : d ∈ l) : A.graph.flip d = d
  disk : A.graph.Disk l
  preconn : A.graph.Preconn

/-! ## Grafting -/

abbrev left : Dart V → Dart (V ⊕ W) := onDart Sum.inl
abbrev right : Dart W → Dart (V ⊕ W) := onDart Sum.inr

structure Joint (A : Network V) (B : Network W) (l : List (Dart V))
    (p : Dart V) (r : List (Dart V)) (q : Dart W) (t : List (Dart W)) : Prop where
  first : A.Good (l ++ p::r)
  second : B.Good (q::t)

namespace Joint

open Classical

variable {A : Network V} {B : Network W} {l r : List (Dart V)} {p : Dart V}
  {q : Dart W} {t : List (Dart W)} (J : Joint A B l p r q t)

def legs (_ : Joint A B l p r q t) : List (Dart (V ⊕ W)) :=
  l.map left ++ t.map right ++ r.map left

def swap (_ : Joint A B l p r q t) : Dart (V ⊕ W) → Dart (V ⊕ W)
  | (.inl v, i) => if (v,i) = p then right q else left (A.graph.flip (v,i))
  | (.inr w, i) => if (w,i) = q then left p else right (B.graph.flip (w,i))

theorem swap_left (d : Dart V) :
    J.swap (left d) = if d = p then right q else left (A.graph.flip d) := rfl

theorem swap_right (d : Dart W) :
    J.swap (right d) = if d = q then left p else right (B.graph.flip d) := rfl

theorem darts {P : Dart (V ⊕ W) → Prop}
    (h₁ : ∀ d, P (left d)) (h₂ : ∀ d, P (right d)) : ∀ d, P d
  | (.inl v,i) => h₁ (v,i)
  | (.inr w,i) => h₂ (w,i)

def graft : Network (V ⊕ W) where
  rule := Sum.elim A.rule B.rule
  graph := ⟨J.swap, by
    apply darts
    · intro d
      by_cases h : d = p
      · simp [h, swap_left, swap_right]
      have h' : A.graph.flip d ≠ p := by
        rw [← J.first.stub p (by simp)]
        exact fun e => h (A.graph.involutive.injective e)
      simp [swap_left, h, h']
    · intro d
      by_cases h : d = q
      · simp [h, swap_right, swap_left]
      have h' : B.graph.flip d ≠ q := by
        rw [← J.second.stub q (by simp)]
        exact fun e => h (B.graph.involutive.injective e)
      simp [swap_right, h, h']⟩

def split : J.graft.States ≃ A.States × B.States :=
  Equiv.sumPiEquivProdPi _

end Joint

/-! ## Becoming a piece -/

end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Decoder trees

We work on boundary signals of bounded size. A decoder is realized
by a disk, using some list of the boundary inputs and computing a
table indexed by a summary label. Here we provide the leaf and fork
operations on decoders, and compress along cuts with sparse signed
span.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
open Crossing

variable {w s : ℕ}

namespace Node

def port (p : Port) : Dart Unit := ((),p)

def legs (k : ℕ) : List (Dart Unit) := (List.ofFn port).take k

@[simp] theorem mem_legs {k : ℕ} (p : Port) : port p ∈ legs k ↔ p.val < k := by
  constructor
  · rintro h
    obtain ⟨i,hi,e⟩ := List.getElem_of_mem h
    simp only [legs, List.getElem_take, List.getElem_ofFn, port, Prod.mk.injEq,
      true_and] at e
    subst p
    simp [legs] at hi
    exact hi.1
  · intro h
    have hl : p.val < (legs k).length := by simp [legs, h, p.isLt]
    exact List.mem_iff_getElem.mpr ⟨p.val,hl,by simp only [legs, List.getElem_take, List.getElem_ofFn, Fin.eta]⟩

variable {α : Type} [Finite α] (f : α → List Signal) (g : α → ℤ)

/-- A one-vertex network. Assign each state the signal list `f`. -/
def box : Network Unit where
  graph := ⟨id, fun _ => rfl⟩
  rule _ := {
    state := α
    msg a p := (f a)[p.val]?.getD (0,0)
    wt := g
  }

end Node

/-! ## Cut compression -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchFinish
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finishing the patch argument

Clip exponents: for an accurate approximation containing narrow
terms with uncontrolled exponents, simply keep terms in a window.
The residual admits a split into two corrections, each supported on a
short exponent band at an edge of the window. Use wider disks and the
generic decoder lemma to write those corrections exactly. Finally,
extend from the bounded signal alphabet by zero.

This finishes the proof of `CrossingImpliesPatch`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal
namespace Patch

variable {K M L H w s : ℕ}

section mask
variable {V : Type} (w : ℕ) (r : V → LocalRule) (leg : Fin s → Dart V)

def Keeps (v : V) (a : (r v).state) : Prop :=
  ∀ p, (v,p) ∈ Set.range leg → Fits w ((r v).msg a p)

open Classical in
def mask (v : V) : LocalRule :=
  { r v with wt := fun a => if Keeps w r leg v a then (r v).wt a else 0 }

end mask

end Patch

open Patch Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SocketCharge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Socket balance by soup charges

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {K X : Type}

def pulse (k : Socket K) : Socket K → ℤ :=
  postAt k 1 + postAt k.swap (-1)

/-- Charges contributed by a row of sockets. -/
def socketCharge (sock : X → Port → Socket K) (x : X) : Socket K → ℤ :=
  ∑ p, pulse (sock x p)

/-! ## Sparsity across groups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# From map sums to a multiset format

We use an intermediate between the host evaluated by compressed slabs
and the phase-A sparse soup to which we'll reduce it. It keeps the
structure of the maps but is still evaluated entirely on multisets. It
will let us handle all of the mechanics around mesoscopic separators
and certifying them independently of the host.

* A loom specifies a sum over multisets of vertex labels which *can be*
  woven into a map passing radius-one checks. There are some additional
  additive constraints: in particular some of the vertices are marked
  to represent inputs and all inputs must be represented once.
* Regularity condition: each valid multiset can in fact be woven uniquely,
  all vertex labels distinct and a minor sparsity bound holds on the map.
* Then we can add partition certificates (labeling each vertex also with
  peer environment), and re-express in soup format. This file handles
  semantics, using essential uniqueness to preserve the sum exactly.
  We also deduce sparsity; complexity is handled separately.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

namespace Loom

variable {s : Scale} (L : Loom s) {V : Type}

def term (m : Multiset L.R) : ℝ :=
  (2 : ℝ) ^ (m.map L.exp).sum * (m.map L.weight).prod

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

abbrev Receipt (s : Scale) := Bool × (s.pid × Bool)

/-- One charge in each direction to enforce equality. -/
def ticket (j : ℤ) (a : s.pid × Bool) : Receipt s → ℤ :=
  postAt (true,a) j + postAt (false,a) (-j)

def money (r : L.R) : Receipt s → ℤ :=
  ticket (if L.mark r then 1 else 0) (L.label r)

/-! ## Charges -/

theorem sum_money (m : Multiset L.R) :
    (m.map L.money).sum = ((((m.filter fun r => L.mark r).map L.label).map (ticket 1)).sum) := by
  rw [Multiset.map_map, sum_filter_post]
  congr 2
  funext r
  simp only [money, Function.comp_apply]
  split
  · rfl
  · simp [ticket]

theorem sum_ticket (m : Multiset (s.pid × Bool)) (j : ℤ) (b : Bool) (a : s.pid × Bool) :
    (m.map (ticket j)).sum (b,a) = (m.count a : ℤ) * (if b then j else -j) := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons t m ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih, Multiset.count_cons,
      Nat.cast_add, add_mul]
    cases b <;> by_cases e : a = t <;> simp [ticket, postAt, e, add_comm]

/-! ## Sparsity -/

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseASpeed
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local descriptions through mesoscopic certification

A fast loom with small vertex labels and a cheap local test gives a
locally describable soup. The only changes are the separator certificate,
the peer environment, and socket charges. This is a bit-level check of
the costs.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Codec

set_option exponentiation.threshold 6000

abbrev Scale.loomBudget (s : Scale) := s.B (10^20)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: factoring a soup

For phase B in `Final`. Compare *Exponential approximate stabilizer
rank and Pauli tests for product states*, "Diagonal assembly" (map
packing into short programs). Here, the second spatial cut shrinks
a multiset of rows.

* Group configurations by a profile: distinct keys, each with
  **net** charges, serialized sparsely. This profile must have
  small volume by hypothesis and pass the public conditions on the input.
* At a fixed profile, the sum factors. Each factor will be a small
  slab with few terminals, exposing just that key and summary.
* Since the total profile description budget is well below host
  bandwidth, we'll use slab compression, then repackage the result
  as the value of a new smaller soup.

Important: We sum over profiles passing only **simple** public checks.
Thus profiles can represent impossible key groups or even noncanonical
serializations. Their contributions are exactly zero at this stage.
Compression later deals with all profiles (not necessarily preserving
these zeros).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ## Canonical serialization of sparse vectors -/

namespace Sparse

variable {C : Type} {n b : ℕ}

/-- Summary of a packet list. -/
def summary (f : Fin n → C × Signed b) : C → ℤ :=
  ∑ i, postAt (f i).1 (f i).2.val

variable [LinearOrder C]

def Sorted (f : Fin n → C × Signed b) : Prop :=
  (∀ i, (f i).2.val ≠ 0) ∧ StrictMono (fun i => (f i).1)

end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)

/-- Fan-in budget for local recognition before the recut. -/
abbrev width := s.B 1000
/-- Cost budget for local recognition before the recut. -/
abbrev fuel := s.B (10^200)

/-- Group row-count bound. -/
abbrev block := s.B (10^950)
/-- Upper bound on packets per group. -/
abbrev packetLimit := s.B (10^960)
/-- Bit length budget for packet amounts. -/
abbrev amountFuel := s.B (10^220)
/-- Total volume (number of packets) budget. -/
def quota := 3 * (s.N * s.B (peak-gap))

abbrev Index := Fin (packetLimit s)
abbrev Slots {s : Scale} (n : Index s) := Fin (n.val+1)

/-- Supply a fixed charge from one pid. -/
def once {C : Type} (v : C → ℤ) (p : s.pid) : C → ℤ :=
  if p = (fun _ => false) then v else 0

/-! ## Encoding budget and profile entropy -/

/-- Bits per packet slot. -/
abbrev tape := s.B (10^230)
/-- Compression budget exponent. -/
def recutIndex := peak - gap / 2
/-- Total bits budget. -/
def volume := s.N * s.B recutIndex

variable {s}

/-- Terminals for a job of this length. -/
def terminals (n : Index s) := (n.val+1) * tape s

abbrev Terminals (n : Index s) := Fin (terminals n)

def terminal (n : Index s) : (Slots n × Fin (tape s)) ≃ Terminals n :=
  Fintype.equivOfCardEq (by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin]; rfl)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Merging parts by heavy arcs

Given a connected partition p (i.e., each part is connected), merge according
to a star forest on the quotient, via an idempotent f on part names. Each
merger must use an arc whose weight (number of parallel edges) is "heavy" for
the source: at least a constant fraction of its load, where

    load = boundary degree + size / Q.

This ensures the loads are controlled (hence sizes are, too). Choose the stars
greedily, in descending load order, each part becoming a center just if no
earlier center has enough parallel edges to it. Then all arcs between distinct
centers are light for *both* endpoints. A layer-cake argument exploits sparsity
of simple minors to bound the total weight of these arcs by a small fraction of
all crossing darts plus error. The incident weight at non-centers is controlled
by progress: charging it to the heavy merging arcs. Thus the cross-edge count
decreases geometrically to a floor.

Here we prove the requisite estimates for one round. To keep everything
integral the `load` definition is scaled by Q throughout.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator

open Finset

variable {V I : Type}
structure Led (G : Map V) (n p : V → I) : Prop where
  part : G.Part p
  leader : ∀ v, ∃ w, p w = p v ∧ n w = p v

theorem Led.base (G : Map V) (n : V → I) (hn : Function.Injective n) : Led G n n := by
  refine ⟨fun i x y => ?_, fun _ => ⟨_, rfl, rfl⟩⟩
  have : x = y := Subtype.ext (hn (x.property.trans y.property.symm))
  subst y
  exact .refl _

variable [DecidableEq I] [Fintype V]

def wt (G : Map V) (p : V → I) (i j : I) : ℕ :=
  ∑ d : Dart V, if p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j then 1 else 0

variable {G : Map V} {n p : V → I}

theorem wt_symm (G : Map V) (p : V → I) (i j) : wt G p i j = wt G p j i :=
  Fintype.sum_equiv G.involutive.toPerm _ _ fun d => by
    change _ = if p (G.flip d).1 = j ∧ j ≠ i ∧ p (G.flip (G.flip d)).1 = i then _ else _
    rw [G.flip_flip]
    congr 1
    exact propext ⟨fun h => ⟨h.2.2, h.2.1.symm, h.1⟩, fun h => ⟨h.2.2, h.2.1.symm, h.1⟩⟩

theorem dart_of_pos {i j} (h : 0 < wt G p i j) :
    ∃ d, p d.1 = i ∧ i ≠ j ∧ p (G.flip d).1 = j := by
  by_contra hn
  have : wt G p i j = 0 := sum_eq_zero fun d _ => ite_eq_right (not_exists.mp hn d)
  omega

variable [Fintype I]

def degree (G : Map V) (p : V → I) (i) := ∑ j, wt G p i j

def load (G : Map V) (p : V → I) (Q : ℕ) (i) := Q * degree G p i + vol p i

/-- Predicate isolating the sufficient properties of a round. -/
structure Step (G : Map V) (p : V → I) (Q : ℕ) (f : I → I) : Prop where
  idem : ∀ i, f (f i) = f i
  heavy : ∀ i, f i ≠ i → load G p Q i < (1024 * Q) * wt G p i (f i)
  light : ∀ i j, f i = i → f j = j → (1024 * Q) * wt G p i j ≤ load G p Q i

variable {f : I → I} {Q : ℕ}

theorem Step.dart (h : Step G p Q f) {i} (hi : f i ≠ i) :
    ∃ d, p d.1 = i ∧ i ≠ f i ∧ p (G.flip d).1 = f i := by
  refine dart_of_pos (Nat.pos_of_ne_zero fun e => ?_)
  simpa [e] using h.heavy i hi

theorem hist (G : Map V) (p : V → I) (i) (P : I → Prop) [DecidablePred P] :
    ∑ j, (if P j then wt G p i j else 0) =
      ∑ v, if p v = i then
        ∑ t : Port, if i ≠ p (G.flip (v, t)).1 ∧ P (p (G.flip (v, t)).1) then 1 else 0
      else 0 := by
  simp only [wt, Fintype.sum_prod_type]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  by_cases hv : p v = i
  · rw [ite_eq_left hv]
    refine sum_congr rfl fun t _ => ?_
    rw [sum_filter, sum_eq_single_of_mem (p (G.flip (v, t)).1) (mem_univ _)]
    · by_cases h : P (p (G.flip (v, t)).1)
      · simp only [↓reduceIte, hv, true_and, and_true, h]
      · simp [h]
    · intro j _ hj
      simp [Ne.symm hj]
  · simp [hv]

theorem degree_eq (G : Map V) (p : V → I) (i) :
    degree G p i = ∑ v, if p v = i then
        ∑ t : Port, if p v ≠ p (G.flip (v, t)).1 then 1 else 0
      else 0 := by
  simpa +contextual [degree] using hist G p i (fun _ => True)

theorem degree_le (G : Map V) (p : V → I) (i) :
    degree G p i ≤ 4 * vol p i := by
  rw [degree_eq, vol, mul_sum]
  refine sum_le_sum fun v _ => ?_
  split
  · conv_rhs => rw [mul_one, show (4:ℕ) = ∑ _ : Port, (1 : ℕ) by simp [Port]]
    exact sum_le_sum (fun t _ => by split <;> omega)
  · simp

theorem sum_degree (G : Map V) (p : V → I) :
    ∑ i, degree G p i = G.cross p := by
  simp_rw [degree_eq]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ↓reduceIte]
  rw [Map.cross, Nat.card_eq_fintype_card, Fintype.card_subtype,
      card_filter, Fintype.sum_prod_type]

theorem sum_load (G : Map V) (p : V → I) (Q : ℕ) :
    ∑ i, load G p Q i = Q * G.cross p + Nat.card V := by
  simp only [load]
  rw [sum_add_distrib, ←mul_sum, sum_degree]
  congr 1
  simp only [vol]
  rw [sum_comm]
  simp [Nat.card_eq_fintype_card]

theorem load_singleton (G : Map V) (n : V → I) (hn : Function.Injective n) (Q : ℕ) (i) :
    load G n Q i ≤ Q * 4 + 1 := by
  have vol1 : vol n i ≤ 1 := by
    rw [vol_card]
    have : Subsingleton {v // n v = i} :=
      ⟨fun x y => Subtype.ext (hn (x.2.trans y.2.symm))⟩
    exact (Nat.card_eq_fintype_card (α := {v // n v = i})).le.trans (Fintype.card_le_one_iff_subsingleton.mpr inferInstance)
  have deg := degree_le G n i
  exact Nat.add_le_add (Nat.mul_le_mul_left Q (by omega)) vol1

theorem degree_coarsen (G : Map V) (p : V → I) (f : I → I) (i) :
    degree G (fun v => f (p v)) i =
      ∑ j, if f j = i then ∑ l, if f l ≠ i then wt G p j l else 0 else 0 := by
  simp_rw [hist]
  rw [degree_eq]
  symm
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]
  split
  · next e =>
      refine sum_congr rfl fun t _ => ?_
      by_cases h : p v = p (G.flip (v, t)).1
      · simp [h]
      · simp [h, e, ne_comm]
  · rfl

theorem load_coarsen_le (G : Map V) (p : V → I) (f : I → I) (Q : ℕ) (i) :
    load G (fun v => f (p v)) Q i ≤ ∑ j, if f j = i then load G p Q j else 0 := by
  simp only [load]
  rw [← sum_filter, sum_add_distrib, ← mul_sum]
  apply Nat.add_le_add

  · rw [degree_coarsen, ← sum_filter]
    exact Nat.mul_le_mul_left Q (sum_le_sum fun _ _ =>
      sum_le_sum fun _ _ => by split <;> omega)
  · simp only [vol]
    conv_rhs => rw [sum_comm]
    simp

theorem Step.load_le (h : Step G p Q f) (i) :
    load G (fun v => f (p v)) Q i ≤ 1025 * load G p Q i := calc
  _ ≤ _ := load_coarsen_le ..
  _ ≤ ∑ j, ((if j = i then load G p Q j else 0) + 1024 * Q * wt G p i j) := by
    refine sum_le_sum fun j _ => ?_
    by_cases ej : f j = i
    · rw [ite_eq_left ej]
      split
      · exact Nat.le_add_right ..
      · rw [wt_symm, zero_add, ←ej]
        exact (h.heavy j (by rwa [ej, ne_comm])).le
    · rw [ite_eq_right ej]
      exact Nat.zero_le _
  _ ≤ _ := by
    rw [sum_add_distrib, ←mul_sum, sum_ite_eq' univ]
    simp only [mem_univ, ↓reduceIte]
    rw [mul_assoc, ←degree]
    unfold load
    omega

theorem Step.centers (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
  let a (ij : I × I) := if f ij.1 = ij.1 ∧ f ij.2 = ij.2 then
    1024 * Q * wt G p ij.1 ij.2 else 0
  let b := load G p Q
  have ha (ij) : a ij ≤ m := by
    dsimp [a]
    split
    · next e => exact (h.light ij.1 ij.2 e.1 e.2).trans (hm ij.1)
    · omega
  rw [show (∑ i, ∑ j, if f i = i ∧ f j = j then 1024 * Q * wt G p i j else 0) =
      ∑ ij, a ij from (Fintype.sum_prod_type a).symm, layer m _ ha]

  have hb (t) : (univ.filter fun ij => t < a ij).card ≤
      200 * ((univ.filter fun i => t < b i).card + k) := by
    refine (card_le_card ?_).trans (hs p hp _)
    rintro ⟨i, j⟩ hij
    have hij := (mem_filter.mp hij).2
    dsimp [a] at hij
    split at hij
    · next e =>
        obtain ⟨d, hi, ne, hj⟩ := dart_of_pos (Nat.pos_of_ne_zero (fun hx => by
          simp [hx] at hij) : 0 < wt G p i j)
        have hi' := lt_of_lt_of_le hij (h.light i j e.1 e.2)
        rw [wt_symm] at hij
        have hj' := lt_of_lt_of_le hij (h.light j i e.2 e.1)
        exact (G.mem_arcs ..).mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hi'⟩,
            mem_filter.mpr ⟨mem_univ _, hj'⟩, ne, d, hi, hj⟩
    · omega
  rw [←sum_load, layer m b hm]
  simpa only [←mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, Nat.cast_id] using
    sum_le_sum (s := range m) (fun t _ => hb t)

theorem cross_coarsen (G : Map V) (p : V → I) (f : I → I) :
    G.cross (fun v => f (p v)) =
      ∑ i, ∑ j, if f j ≠ f i then wt G p i j else 0 := by
  rw [←sum_degree]
  simp_rw [degree_coarsen]
  rw [sum_comm]
  simp

theorem Step.cross_le (h : Step G p Q f) :
    G.cross (fun v => f (p v)) + (∑ i, wt G p i (f i)) ≤ G.cross p := by
  rw [cross_coarsen, ←sum_add_distrib, ←sum_degree G p]
  refine sum_le_sum fun i _ => ?_
  rw [show wt G p i (f i) = ∑ j, if j = f i then wt G p i j else 0 by simp,
    ← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  by_cases e : j = f i
  · simp [e, h.idem]
  · rw [ite_eq_right e, add_zero]
    split <;> omega

theorem Step.progress (h : Step G p Q f) (hp : G.Part p) {m}
    (hm : ∀ i, load G p Q i ≤ m) {k} (hs : G.Sparse k) :
    let N := Nat.card V
    let x := Q * G.cross p
    let y := Q * G.cross (fun v => f (p v))
    x + 4096 * y ≤ 4096 * x + N + m * k := by
  let c (i j) := if f i = i ∧ f j = j then Q * wt G p i j else 0
  let s (i j) := if f i = i then 0 else Q * wt G p i j
  have pt (i j) : Q * wt G p i j ≤ c i j + s i j + s j i := by
    dsimp [c, s]
    rw [wt_symm G p j]
    by_cases hi : f i = i
    · by_cases hj : f j = j <;> simp [hi, hj]
    · rw [ite_eq_right hi]
      omega
  have full : Q * G.cross p ≤
      (∑ i, ∑ j, c i j) + (∑ i, ∑ j, s i j) + ∑ i, ∑ j, s i j := by
    conv_rhs => rhs; rw [sum_comm]
    rw [←sum_degree]
    simp only [degree, mul_sum, ←sum_add_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => pt i j
  have leaf : ∑ i, ∑ j, s i j ≤ 1024 * (Q * ∑ i, wt G p i (f i)) := by
    rw [←mul_assoc, mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : f i = i
    · simp [s, hi]
    · simp only [s, ite_eq_right hi, ←mul_sum]
      exact le_trans (Nat.le_add_right _ _) (h.heavy i hi).le

  have center : 1024 * (∑ i, ∑ j, c i j) ≤
      200 * ((Q * G.cross p + Nat.card V) + m * k) := by
    simpa only [mul_sum, c, mul_ite, mul_zero, mul_assoc] using h.centers hp hm hs
  have rem := Nat.mul_le_mul_left Q h.cross_le
  rw [mul_add] at rem
  dsimp only
  omega

/-! ## Iterating -/

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local parent trees and aggregation

Certify a directed tree by breadth-first distances with port-number
tie-breaking. Certify sums with subtree totals. Tools for local separator labels.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

variable {I V : Type}
/-- Unique solution of a triangular recursion. -/
theorem triangular {I A : Type} [Nonempty A] {r : I → I → Prop} (h : WellFounded r)
    (Φ : (I → A) → I → A)
    (tri : ∀ i f g, (∀ j, r j i → f j = g j) → Φ f i = Φ g i) :
    ∃! f, ∀ i, f i = Φ f i := by
  classical
  let Ψ : ∀ i, (∀ j, r j i → A) → A :=
    fun i g => Φ (fun j => if hj : r j i then g j hj else Classical.ofNonempty) i
  let f := h.fix (C := fun _ => A) Ψ
  have hf : ∀ i, f i = Φ f i := by
    intro i
    refine (h.fix_eq Ψ i).trans ?_
    exact tri _ _ _ fun j hj => dite_eq_left hj
  refine ⟨f, hf, fun g hg => funext fun i => ?_⟩
  induction i using h.induction with
  | h i ih => exact (hg i).trans ((tri i g f ih).trans (hf i).symm)

namespace Parent

variable {M : ℕ}

/-- Distance and uphill port. -/
abbrev Label (M : ℕ) := Fin M × Port

def depth (c : Label M) : ℕ := c.1.val

def Test (e : Env (Label M)) (root : Bool) : Prop :=
  (∀ i, depth e.self ≤ depth (e.nbr i).1 + 1) ∧
  (root = true → depth e.self = 0 ∧ e.self.2 = 0) ∧
  (root = false → depth e.self = depth (e.nbr e.self.2).1 + 1 ∧
    ∀ i, depth e.self = depth (e.nbr i).1 + 1 → e.self.2 ≤ i)

def Valid (G : Map V) (root : V → Bool) (p : V → Label M) :=
  ∀ v, Test (G.env p v) (root v)

variable {G : Map V} {root : V → Bool} {p : V → Label M}

inductive Path (G : Map V) (root : V → Bool) : V → ℕ → Prop
  | nil (x : V) : root x = true → Path G root x 0
  | step {x y : V} {n : ℕ} : G.Adj x y → Path G root y n → Path G root x (n+1)

theorem Valid.root_iff (h : Valid G root p) (v : V) : root v = true ↔ depth (p v) = 0 := by
  refine ⟨fun e => ((h v).2.1 e).1, fun e => ?_⟩
  cases hr : root v
  · have he := ((h v).2.2 hr).1
    simp [e] at he
  · rfl

theorem Valid.depth_le (h : Valid G root p) {v : V} {n : ℕ} (hp : Path G root v n) :
    depth (p v) ≤ n := by
  induction hp with
  | nil x e => exact ((h.root_iff x).mp e).le
  | step a _ ih =>
    obtain ⟨i, rfl⟩ := a
    exact le_trans ((h _).1 i) (Nat.succ_le_succ ih)

/-- Uphill along port `i`. -/
abbrev sends (p : Label M) (i : Port) := depth p ≠ 0 ∧ i = p.2

def child (G : Map V) (p : V → Label M) (v : V) (i : Port) :=
  sends (p (G.flip (v, i)).1) (G.flip (v, i)).2

instance instDecidableChild {v : V} {i : Port} : Decidable (child G p v i) := by unfold child; infer_instance

theorem child_flip (G : Map V) (p : V → Label M) (d : Dart V) :
    child G p (G.flip d).1 (G.flip d).2 ↔ sends (p d.1) d.2 := by simp [child]

theorem Valid.send_lt (h : Valid G root p) (d : Dart V) (hs : sends (p d.1) d.2) :
    depth (p (G.flip d).1) < depth (p d.1) := by
  rcases d with ⟨v, i⟩
  change sends (p v) i at hs
  obtain ⟨hn, rfl : i = _⟩ := hs
  exact Nat.lt_of_succ_le (((h v).2.2 (Bool.eq_false_iff.mpr (mt (h.root_iff v).mp hn))).1.symm.le)

theorem Valid.child_lt (h : Valid G root p) (v : V) (i : Port) (hc : child G p v i) :
    depth (p v) < depth (p (G.flip (v, i)).1) := by
  simpa using h.send_lt (G.flip (v, i)) hc

/-- Induct from root(s) toward leaves. -/
theorem Valid.topDown (h : Valid G root p) {P : V → Prop}
    (base : ∀ v, root v = true → P v)
    (step : ∀ v i, child G p v i → P v → P (G.flip (v, i)).1) (v : V) :
    P v := by

  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    by_cases hr : root v = true
    · exact base v hr
    let d := (v, (p v).2)
    have hs : sends (p d.1) d.2 := ⟨mt (h.root_iff v).mpr hr, rfl⟩
    simpa using step (G.flip d).1 (G.flip d).2 ((child_flip ..).mpr hs) (ih _ (h.send_lt d hs))

def subpay (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  if child G p v i then s (G.flip (v, i)).1 else 0

def Totals (G : Map V) (p : V → Label M) (wt s : V → ℕ) : Prop :=
  ∀ v, s v = wt v + ∑ i, subpay G p s v i

variable {s wt : V → ℕ}

theorem totals (h : Valid G root p) (wt : V → ℕ) :
    ∃! s, Totals G p wt s := by
  apply triangular (measure (fun v => M - depth (p v))).wf
    (fun f v => wt v + ∑ i, subpay G p f v i)
  intro v a b hab
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold subpay
  split
  · next hc =>
      have lt := h.child_lt v i hc
      have bound : depth (p (G.flip (v, i)).1) < M := (p _).1.isLt
      apply hab
      change M - depth _ < M - depth _
      omega
  · rfl

theorem Totals.root_val [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (r : V) (er : root r = true) :
    s r = ∑ v, wt v := by
  classical
  have eq : ∑ v, ∑ i, subpay G p s v i = ∑ v, if v = r then 0 else s v := calc
    _ = ∑ d : Dart V, subpay G p s d.1 d.2 := (Fintype.sum_prod_type ..).symm
    _ = ∑ d : Dart V, if sends (p d.1) d.2 then s d.1 else 0 :=
      Fintype.sum_equiv G.involutive.toPerm _ _ fun _ => rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : v = r
      · subst v
        simp [sends, (hp.root_iff r).mp er]
      · have hd : depth (p v) ≠ 0 := fun h => hv (hr.unique ((hp.root_iff v).mpr h) er)
        simp [sends, hd, hv]
  have full : ∑ v, s v = _ := Finset.sum_congr rfl (fun v _ => ht v)
  rw [Finset.sum_add_distrib, eq] at full
  refine Nat.add_right_cancel (m := ∑ v, if v = r then 0 else s v) ?_
  rw [←full]
  conv_lhs => lhs; rw [show s r = ∑ v, if v = r then s v else 0 by simp]
  rw [←Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun v _ => by split <;> simp)

theorem Totals.child_le (ht : Totals G p wt s) (v : V) (i : Port) (hc : child G p v i) :
    s (G.flip (v, i)).1 ≤ s v := by
  have single : subpay G p s v i ≤ ∑ j, subpay G p s v j :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [ht v]
  rw [subpay, ite_eq_left hc] at single
  exact single.trans (Nat.le_add_left ..)

theorem Totals.bound [Fintype V] (ht : Totals G p wt s) (hp : Valid G root p)
    (hr : ∃! x, root x = true) (v : V) : s v ≤ ∑ u, wt u :=
  hp.topDown (P := fun v => s v ≤ ∑ u, wt u)
    (fun v e => (ht.root_val hp hr v e).le)
    (fun v i hc ih => (ht.child_le v i hc).trans ih) v

/-! ## Names by intervals -/

def start (G : Map V) (p : V → Label M) (s : V → ℕ) (v : V) (i : Port) : ℕ :=
  1 + ∑ j, if j < i then subpay G p s v j else 0

def Prefix (G : Map V) (root : V → Bool) (p : V → Label M) (s n : V → ℕ) : Prop :=
  ∀ v, (root v = true → n v = 0) ∧
    ∀ i, child G p v i → n (G.flip (v, i)).1 = n v + start G p s v i

theorem prefix_exists (hp : Valid G root p) (s : V → ℕ) :
    ∃ n, Prefix G root p s n := by
  let up (v) := G.flip (v, (p v).2)
  let Φ (n : V → ℕ) (v) := if root v then 0 else n (up v).1 + start G p s (up v).1 (up v).2
  obtain ⟨n, hn, _⟩ := triangular (measure (fun v => depth (p v))).wf Φ (by
    intro v a b hab
    dsimp only [Φ]
    split
    · rfl
    · next hr => rw [hab _ (hp.send_lt (v, (p v).2) ⟨mt (hp.root_iff v).mpr hr, rfl⟩)]
  )
  refine ⟨n, fun v => ⟨fun e => (hn v).trans (ite_eq_left e), fun i hc => ?_⟩⟩
  have hr : ¬root (G.flip (v, i)).1 = true := mt (hp.root_iff _).mp hc.1
  have he : up (G.flip (v, i)).1 = (v, i) := by
    simp [up, ← hc.2]
  exact hn _ |>.trans (by simp [Φ, hr, he])

variable {n : V → ℕ}

theorem Prefix.unique (hn : Prefix G root p s n) (hp : Valid G root p)
    {n' : V → ℕ} (hn' : Prefix G root p s n') : n = n' := by
  funext v
  refine hp.topDown (P := fun v => n v = n' v)
    (fun v e => by rw [(hn v).1 e, (hn' v).1 e])
    (fun v i hc ih => by rw [(hn v).2 i hc, (hn' v).2 i hc, ih]) v

theorem four (a : ℕ) (f : Port → ℕ) (x : ℕ)
    (lo : a < x) (hi : x < a + (1 + ∑ j, f j)) :
    ∃ i : Port, (let b := a + (1 + ∑ j, if j < i then f j else 0)
      b ≤ x ∧ x < b + f i) := by
  by_contra hn
  have h (i) := not_exists.mp hn i
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  have h3 := h 3
  simp only [Fin.sum_univ_four] at hi h0 h1 h2 h3
  simp +decide only [↓reduceIte] at h0 h1 h2 h3
  omega

theorem Prefix.window (hn : Prefix G root p s n) (ht : Totals G p (fun _ => 1) s)
    (x) (v : V) (lo : n v ≤ x) (hi : x < n v + s v) :
    ∃ y, n y = x := by
  induction v using (measure (fun v => x - n v)).wf.induction with
  | h v ih =>
    rcases lo.eq_or_lt with e | h
    · exact ⟨v, e⟩
    rw [ht v] at hi
    obtain ⟨i, lo', hi'⟩ := four (n v) (subpay G p s v) x h hi
    change n v + start G p s v i ≤ x at lo'
    change x < n v + start G p s v i + subpay G p s v i at hi'
    have hc : child G p v i := by
      by_contra hc
      rw [subpay, ite_eq_right hc] at hi'
      omega
    rw [←(hn v).2 i hc] at lo' hi'
    rw [subpay, ite_eq_left hc] at hi'
    refine ih _ ?_ lo' hi'
    change x - n _ < x - n v
    rw [(hn v).2 i hc, start]
    omega

theorem Prefix.numbering [Fintype V] (hn : Prefix G root p s n)
    (hp : Valid G root p) (ht : Totals G p (fun _ => 1) s)
    (hr : ∃! x, root x = true) :
    Injective n ∧ ∀ v, n v < Nat.card V := by
  obtain ⟨r, er, _⟩ := id hr
  have lower := (hn r).1 er
  have upper : s r = Nat.card V := by simpa [Nat.card_eq_fintype_card] using ht.root_val hp hr r er

  choose f hf using fun i : Fin (Nat.card V) =>
    hn.window ht i.val r (by simp [lower]) (by simpa [lower, upper] using i.isLt)
  have inj : Injective f :=
    fun i j e => Fin.ext ((hf i).symm.trans ((congrArg n e).trans (hf j)))
  have sur : Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr
      ⟨inj, by simp [Nat.card_eq_fintype_card]⟩).2
  constructor
  · intro v w e
    obtain ⟨i, rfl⟩ := sur v
    obtain ⟨j, rfl⟩ := sur w
    rw [hf, hf] at e
    rw [Fin.ext e]
  · intro v
    obtain ⟨i, rfl⟩ := sur v
    rw [hf]
    exact i.isLt

/-! ## Packaging the local certificates -/

abbrev Row (M t u : ℕ) := Label M × Fin (t+1) × Fin u

theorem row_card (M t u X : ℕ) (hX : 2 ≤ X) (h : M ≤ X)
    (ht : t + 1 ≤ X^2) (hu : u ≤ X^2) :
    Nat.card (Row M t u) ≤ X^10 := by
  simp only [Row, Label, Port, Nat.card_prod, Nat.card_fin]
  have b : 4 ≤ X^2 := Nat.pow_le_pow_left hX 2
  calc
    _ ≤ X * X^2 * (X^2 * X^2) :=
      Nat.mul_le_mul (Nat.mul_le_mul h b) (Nat.mul_le_mul ht hu)
    _ = X^7 := by simp only [← pow_add]; rw [show X * X^2 = X^(2+1) by rw [pow_succ X 2, mul_comm], ←pow_add]
    _ ≤ X^10 := Nat.pow_le_pow_right (by omega) (by decide)

variable {t u : ℕ}

def read (e : Env (Row M t u)) (i : Port) : ℕ :=
  if sends (e.nbr i).1.1 (e.nbr i).2 then (e.nbr i).1.2.1.val else 0

def Check (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Test (e.map Prod.fst) r ∧ e.self.2.1.val = w + ∑ i, read e i

def CountCheck (e : Env (Row M t u)) (r : Bool) (w : ℕ) : Prop :=
  Check e r w ∧
  (r = true → e.self.2.2.val = e.self.2.1.val) ∧
  ∀ i, e.self.2.2 = (e.nbr i).1.2.2

def NameCheck (e : Env (Row M t u)) (r : Bool) : Prop :=
  Check e r 1 ∧
  (r = true → e.self.2.2.val = 0) ∧
  ∀ i, sends (e.nbr i).1.1 (e.nbr i).2 →
    (e.nbr i).1.2.2.val = e.self.2.2.val + (1 + ∑ j, if j < i then read e j else 0)

theorem checked (c : V → Row M t u)
    (h : ∀ v, Check (G.env c v) (root v) (wt v)) :
    Valid G root (fun v => (c v).1) ∧
    Totals G (fun v => (c v).1) wt (fun v => (c v).2.1.val) :=
  ⟨fun v => (h v).1, fun v => (h v).2⟩

theorem checkedPrefix (c : V → Row M t u)
    (h : ∀ v, NameCheck (G.env c v) (root v)) :
    Prefix G root (fun v => (c v).1) (fun v => (c v).2.1.val) (fun v => (c v).2.2.val) :=
  fun v => (h v).2

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorBlock
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Compiling block rules with aggregates to local tests

At a given connected partition, we wish to assign a header to each block
uniquely determined by equations involving certain totals in the block. A
vertex's contribution may depend on block names and headers at itself and
neighbors.

We compile the system into local constraints on auxiliary vertex-level
labels. Replicate headers on blocks, and use sum certificates via the
leaders in the induced maps of the blocks.

Even absent blocks have equations in the semantics; this doesn't entail
cost as there the aggregates are zero.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function Finset

namespace Block

variable {M : ℕ} {V A : Type}

/-- Restrict to one's block: ignore external edges (replace by stubs). -/
def mask (e : Env (Fin M × A)) : Env A :=
  ⟨e.self.2, fun t => if (e.nbr t).1.1 = e.self.1 then
    ((e.nbr t).1.2, (e.nbr t).2) else (e.self.2, t)⟩

theorem masked (G : Map V) (p : V → Fin M) (L : V → A)
    (i : Fin M) (x : {v // p v = i}) :
    mask (G.env (fun v => (p v, L v)) x) =
      (G.induce (p · = i)).env (fun v => L v.val) x := by
  refine Env.ext rfl ?_
  funext t
  simp only [mask, Map.env_self, Map.env_nbr, x.property]
  split
  · next h => rw [G.induce_flip_of_pos (p · = i) (x, t) h]
  · next h => rw [G.induce_flip_of_neg (p · = i) (x, t) h]

variable {G : Map V} {n p : V → Fin M}

theorem fiberRoot (hn : Injective n) (hp : Led G n p)
    (i) (x : {v // p v = i}) :
    ∃! y : {v // p v = i}, decide (n y = p y) = true := by
  simp only [decide_eq_true_eq, show ∀ y : {v // p v = i}, p y = i from Subtype.property]
  obtain ⟨y, hy, hy'⟩ := hp.leader x
  exact ⟨⟨y, hy.trans x.property⟩, hy'.trans x.property,
    fun _ h => Subtype.ext (hn (h.trans (hy'.trans x.property).symm))⟩

section aggregate
variable {B : ℕ} (S : SumScheme M B)

def Checks (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (a : V → S.alphabet) : Prop :=
  ∀ v, S.test (mask (G.env (fun v => (p v, a v)) v)) (decide (n v = p v)) (w v)

def onFiber (G : Map V) (n p : V → Fin M) (w : V → ℕ)
    (i) (b : {v // p v = i} → S.alphabet) : Prop :=
  ∀ x, S.test ((G.induce (p · = i)).env b x) (decide (n x = p x)) (w x)

theorem checks_iff (G : Map V) (n p : V → Fin M) (w : V → ℕ) (a) :
    Checks S G n p w a ↔ ∀ i, onFiber S G n p w i (fun v => a v.val) := by
  simp_rw [onFiber, ← masked]
  exact ⟨fun h _ v => h v, fun h v => h (p v) ⟨v, rfl⟩⟩

variable [Fintype V]

theorem chk (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) (hw : ∀ v, w v ≤ B) :
    ∃! a, Checks S G n p w a := by
  have each (i) : ∃! b, onFiber S G n p w i b := by
    cases isEmpty_or_nonempty {v // p v = i} with
    | inl h => exact ⟨isEmptyElim, fun x => isEmptyElim x, fun _ _ => Subsingleton.elim ..⟩
    | inr h =>
      obtain ⟨x⟩ := h
      exact S.valid _ _
        (by simpa using Nat.card_le_card_of_injective (fun y : {v // p v = i} => n y) (hn.comp Subtype.val_injective))
        (fiberRoot hn hp i x) (hp.part i) _ (fun y => hw y)
  choose b hb uniq using each
  let a v := b (p v) ⟨v, rfl⟩
  simp_rw [checks_iff]
  refine ⟨a, fun i => ?_, fun a' h => funext fun v => congrFun (uniq _ _ (h (p v))) ⟨v, rfl⟩⟩
  have : (fun x => a x.val) = b i := by
    funext x
    rcases x with ⟨v, rfl⟩
    rfl
  rw [this]
  exact hb i

theorem total (hn : Injective n) (hp : Led G n p)
    (w : V → ℕ) {a} (ha : Checks S G n p w a) (v) :
    S.total (a v) = ∑ u, if p u = p v then w u else 0 := by
  let x : {u // p u = p v} := ⟨v, rfl⟩
  refine (S.sound _ _ (fiberRoot hn hp _ x) (fun y => w y)
    (fun y => a y) ((checks_iff ..).mp ha (p v)) x).trans ?_
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) w).symm

end aggregate

/-- A system of equations for the headers. -/
structure System (M B : ℕ) (A St : Type) where
  weight : Env (Fin M × A) → St → ℕ
  bound : ∀ e s, weight e s ≤ B
  check : Fin M → A → (St → ℕ) → Prop

variable {B : ℕ} {St : Type} (S : SumScheme M B) (R : System M B A St)

def pay (G : Map V) (p : V → Fin M) (a : V → A) (s : St) (v : V) : ℕ :=
  R.weight (G.env (fun u => (p u, a u)) v) s

def tot [Fintype V] (G : Map V) (p : V → Fin M) (a : V → A)
    (i : Fin M) (s : St) : ℕ :=
  ∑ v, if p v = i then pay R G p a s v else 0

def Solution [Fintype V] (G : Map V) (p : V → Fin M) (h : Fin M → A) : Prop :=
  ∀ i, R.check i (h i) (tot R G p (h ∘ p) i)

abbrev Label (A St : Type) := A × (St → S.alphabet)

def Test (e : Env (Fin M × Fin M × Label S A St)) : Prop :=
  let head := e.map fun r => (r.2.1, r.2.2.1)
  (∀ t, (head.nbr t).1.1 = head.self.1 → head.self.2 = (head.nbr t).1.2) ∧
  (∀ s, S.test (mask (e.map fun r => (r.2.1, r.2.2.2 s)))
    (decide (e.self.1 = head.self.1)) (R.weight head s)) ∧
  R.check head.self.1 head.self.2 (fun s => S.total (e.self.2.2.2 s))

def Valid (G : Map V) (n p : V → Fin M) (c : V → Label S A St) : Prop :=
  ∀ v, Test S R (G.env (fun u => (n u, p u, c u)) v)

variable {S R} {c : V → Label S A St}

theorem Valid.agree (hc : Valid S R G n p c) (hp : Led G n p)
    (x y : V) (eq : p x = p y) :
    (c x).1 = (c y).1 := by
  apply (hp.part (p y) ⟨x, eq⟩ ⟨y, rfl⟩).const (fun v => (c v).1)
  intro d
  by_cases e : p (G.flip (d.1.val, d.2)).1 = p y
  · rw [G.induce_flip_of_pos _ d e]
    exact (hc d.1).1 d.2 (e.trans d.1.property.symm)
  · rw [G.induce_flip_of_neg _ d e]

theorem Valid.chk (hc : Valid S R G n p c) (s) :
    Checks S G n p (pay R G p (fun v => (c v).1) s) (fun v => (c v).2 s) :=
  fun v => (hc v).2.1 s

variable [Fintype V]

theorem Valid.solution (hc : Valid S R G n p c)
    (hn : Injective n) (hp : Led G n p) (exists_sol : ∃ h, Solution R G p h) :
    ∃ h, Solution R G p h ∧ (fun v => (c v).1) = h ∘ p := by
  classical
  obtain ⟨h₀, h₀ok⟩ := exists_sol
  let h (i) := if e : ∃ v, p v = i then (c e.choose).1 else h₀ i
  have eq (v) : (c v).1 = h (p v) := by
    have e : ∃ u, p u = p v := ⟨v, rfl⟩
    rw [show h _ = _ from dite_eq_left e]
    exact hc.agree hp v _ e.choose_spec.symm
  have eq' : (fun v => (c v).1) = h ∘ p := funext eq
  refine ⟨h, fun i => ?_, eq'⟩
  by_cases e : ∃ v, p v = i
  · obtain ⟨v, rfl⟩ := e
    rw [← eq v, ← eq']
    have totals : (fun s => S.total ((c v).2 s)) = tot R G p (fun v => (c v).1) (p v) :=
      funext fun s => total S hn hp _ (hc.chk s) v
    rw [← totals]
    exact (hc v).2.2
  · have totals : tot R G p (h ∘ p) i = tot R G p (h₀ ∘ p) i := by
      funext s
      simp [tot, not_exists.mp e]
    rw [totals, show h i = _ from dite_eq_right e]
    exact h₀ok i

variable (S)

theorem compile (hn : Injective n) (hp : Led G n p)
    (ok : ∃! h, Solution R G p h) :
    ∃! c, Valid S R G n p c := by
  obtain ⟨h, hh⟩ := ok.exists
  choose payCert pass uniq using fun s =>
    chk S hn hp (pay R G p (h ∘ p) s) (fun _ => R.bound ..)
  let c v := (h (p v), fun s => payCert s v)
  refine ⟨c, fun v => ⟨fun _ e => congrArg h e.symm, fun s => pass s v, ?_⟩, ?_⟩
  · have totals : (fun s => S.total (payCert s v)) = tot R G p (h ∘ p) (p v) :=
      funext fun s => total S hn hp _ (pass s) v
    exact totals.symm ▸ hh (p v)
  · intro d hd
    obtain ⟨h', hh', eq⟩ := hd.solution hn hp ok.exists
    obtain rfl := ok.unique hh hh'
    funext v
    refine Prod.ext (congrFun eq v) (funext fun s => ?_)
    exact congrFun (uniq s _ (eq ▸ hd.chk s)) v

end Block
end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorDecision
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A bounded-arity decision rule

To find a heavy candidate among the neighbors of a block—to decide to
which other block to attach it—we need not record the entire histogram of
neighbor names. Any candidate whose edge weight is more than 1/1024 of
degree appears among just 1024 quantiles. A quantile claim needs just two
additive stats. We'll also count edges to the candidate *that meet the
eligibility condition* (earlier survivor).

The round's decisions are unique by priority-order triangularity.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Finset

variable {M : ℕ}

section histogram
variable (w : Fin M → ℕ)

theorem window (i : ℕ) (t : Fin M)
    (h : i < 1024 * (below w t + w t)) :
    ∃ x, 1024 * below w x ≤ i ∧ i < 1024 * (below w x + w x) := by
  induction t using WellFoundedLT.induction with
  | ind t ih =>
    rcases le_or_gt (1024 * below w t) i with hi | hi
    · exact ⟨t, hi, h⟩
    have pos : 0 < t.val := by
      by_contra he
      have : below w t = 0 := sum_eq_zero fun j _ => ite_eq_right (by omega)
      omega
    let x : Fin M := ⟨t.val-1, by omega⟩
    have : x.val = t.val - 1 := rfl
    apply ih x (by omega)
    rw [below_plus, show (∑ j, if j ≤ x then w j else 0) = below w t from
      sum_congr rfl fun j _ => if_congr (by omega) rfl rfl]
    exact hi

theorem hit (i : Fin M) (k : Trial) :
    ∃! x, Hit i k (∑ j, w j) x (below w x) (w x) := by
  by_cases hd : (∑ j, w j) = 0
  · simp [Hit, hd]
  let last : Fin M := ⟨M-1, by have := i.isLt; omega⟩
  have : last.val = M-1 := rfl
  obtain ⟨x, hx, hx'⟩ := window w (k.val * ∑ j, w j) last (by
    rw [below_plus]
    rw [show (∑ j, if j ≤ last then w j else 0) = ∑ j, w j from
      sum_congr rfl fun j _ => ite_eq_left (by omega)]
    exact Nat.mul_lt_mul_of_pos_right k.isLt (Nat.pos_of_ne_zero hd))

  refine ⟨x, ⟨fun e => (hd e).elim, fun _ => ⟨hx, hx'⟩⟩, ?_⟩
  intro y hy
  obtain ⟨hy, hy'⟩ := hy.2 hd
  rcases lt_trichotomy y x with lt|eq|gt
  · have := below_lt w lt; omega
  · exact eq
  · have := below_lt w gt; omega

def quantile (i : Fin M) (k : Trial) : Fin M := (hit w i k).exists.choose

theorem hit_iff (i : Fin M) (k : Trial) (x) :
    Hit i k (∑ j, w j) x (below w x) (w x) ↔ x = quantile w i k :=
  ⟨fun h => (hit w i k).unique h (hit w i k).exists.choose_spec,
   fun e => e.symm ▸ (hit w i k).exists.choose_spec⟩

theorem heavy_quantile (i x : Fin M) (h : ∑ j, w j < 1024 * w x) :
    ∃ k, x = quantile w i k := by
  let d := ∑ j, w j
  change d < _ at h
  let t := below w x + w x
  have ht : t ≤ d := by
    rw [show t = _ from below_plus w x]
    exact sum_le_sum fun _ _ => by split <;> omega
  have hd : 0 < d := by dsimp only [t] at ht; omega
  have ht' : 0 < t := by dsimp only [t]; omega
  let k := (1024*t-1)/d
  have hk : k < 1024 := (Nat.div_lt_iff_lt_mul hd).mpr (by omega)
  refine ⟨⟨k, hk⟩, (hit_iff ..).mp ⟨fun e => (hd.ne' e).elim, fun _ => ?_⟩⟩
  change 1024 * below w x ≤ k*d ∧ k*d < 1024*t

  have k1 : k*d ≤ 1024*t-1 := Nat.div_mul_le_self ..
  have k2 : 1024*t-1 < (k+1)*d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self k)
  rw [add_mul, one_mul] at k2
  have : t = below w x + w x := rfl
  omega

end histogram

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)

def targets (i : Fin M) : Trial → Fin M := quantile (wt G p i) i

def Ok (f : Fin M → Fin M) (i j : Fin M) : Prop :=
  Before j i (load G p Q j) (load G p Q i) ∧ f j = j ∧
  load G p Q i < 1024 * Q * wt G p i j

def Rule (f : Fin M → Fin M) : Prop :=
  ∀ i, Pick i (targets G p i) (fun k => Ok G p Q f i (targets G p i k)) (f i)

theorem rule : ∃! f, Rule G p Q f := by
  cases isEmpty_or_nonempty (Fin M)
  · exact ⟨id, fun i => isEmptyElim i, fun _ _ => funext fun i => isEmptyElim i⟩
  let q := targets G p
  let P f i k := Ok G p Q f i (q i k)
  let F f i := (pick i (q i) (P f i)).exists.choose
  have hF f i : Pick i (q i) (P f i) (F f i) := (pick ..).exists.choose_spec

  have fix : ∃! f, ∀ i, f i = F f i := by
    refine triangular (before_wf (load G p Q)) F ?_
    intro i f g h
    refine (pick i (q i) (P f i)).unique (hF f i) ?_
    have : P f i = P g i := funext fun k => by
      dsimp [P, Ok]
      refine propext (and_congr_right fun e => ?_)
      rw [h _ e]
    rw [this]
    exact hF g i
  obtain ⟨f, hf, uniq⟩ := fix
  refine ⟨f, fun i => ?_, fun g hg => uniq g fun i => ?_⟩
  · rw [hf i]
    exact hF f i
  · exact (pick ..).unique (hg i) (hF g i)

theorem targeted (i j)
    (h : load G p Q i < 1024 * Q * wt G p i j) :
    ∃ k, j = targets G p i k := by
  apply heavy_quantile
  change degree G p i < _
  apply lt_of_not_ge
  intro le
  apply h.not_ge
  rw [mul_comm 1024 Q, mul_assoc]
  exact (Nat.mul_le_mul_left Q le).trans (Nat.le_add_right ..)

variable {G p Q} {f : Fin M → Fin M}

theorem Rule.ok (h : Rule G p Q f) (i) (hi : f i ≠ i) :
    Ok G p Q f i (f i) := by
  rcases h i with ⟨_, e⟩ | ⟨_, ok, e, _⟩
  · exact (hi e).elim
  · rwa [e]

theorem Rule.no (h : Rule G p Q f) (i j) (hi : f i = i) :
    ¬Ok G p Q f i j := by
  intro ok
  obtain ⟨k, rfl⟩ := targeted G p Q i j ok.2.2
  rcases h i with ⟨no, _⟩ | ⟨l, ok', e, _⟩
  · exact no k ok
  · rw [e.symm.trans hi] at ok'
    have := ok'.1
    unfold Before at this
    omega

theorem Rule.light (h : Rule G p Q f) (i j) (hi : f i = i) (hj : f j = j)
    (first : Before j i (load G p Q j) (load G p Q i)) :
    1024 * Q * wt G p i j ≤ load G p Q i :=
  le_of_not_gt (fun gt => h.no i j hi ⟨first, hj, gt⟩)

theorem Rule.step (h : Rule G p Q f) : Step G p Q f where
  idem i := by
    by_cases e : f i = i
    · rw [e, e]
    · exact (h.ok i e).2.1
  heavy i e := (h.ok i e).2.2
  light i j hi hj := by
    by_cases he : i = j
    · simp [wt, he]
    by_cases first : Before j i (load G p Q j) (load G p Q i)
    · exact h.light i j hi hj first
    · rw [wt_symm]
      unfold Before at first
      exact (h.light j i hj hi (by unfold Before; omega)).trans (by omega)

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local certificate for a separator round

We instantiate the block-aggregate compiler for the bounded-arity decision
rule.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Round
open Function Finset

variable {M : ℕ}

open Classical in
def weight (Q : ℕ) (e : Env (Fin M × Header M)) : Stat → ℕ
  | none => 1
  | some s => ∑ t : Port, if e.self.1 ≠ (e.nbr t).1.1 ∧
      counts Q e.self.1 e.self.2 (e.nbr t).1.1 (e.nbr t).1.2 s then 1 else 0

def system (M Q : ℕ) : Block.System M 4 (Header M) Stat where
  weight := weight Q
  bound e s := by
    cases s with
    | none => exact (by decide : 1 ≤ 4)
    | some s =>
      conv_rhs => rw [show 4 = ∑ _t : Port, (1:ℕ) by simp [Port]]
      exact sum_le_sum fun t _ => by split <;> omega
  check := Check Q

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

abbrev total := Block.tot (system M Q) G p (h ∘ p)

theorem totalVol (i) : total G p Q h i none = vol p i := rfl

open Classical in
theorem census (i) (s : DartStat) :
    total G p Q h i (some s) =
      ∑ j, if counts Q i (h i) j (h j) s then wt G p i j else 0 := by
  rw [hist G p i (fun j => counts Q i (h i) j (h j) s)]
  refine sum_congr rfl fun v _ => ?_
  split
  · next e =>
      rw [←e]
      rfl
  · rfl

theorem totalDeg (i) : total G p Q h i (some none) = degree G p i := by
  simp [census, counts, degree]

theorem totalLess (i k) :
    total G p Q h i (some (less k)) = below (wt G p i) (targetsOf (h i) k) := by
  classical
  rw [census, below]
  exact sum_congr rfl fun _ _ => by apply if_congr <;> rfl

theorem totalMass (i k) :
    total G p Q h i (some (mass k)) = wt G p i (targetsOf (h i) k) := by
  rw [census, sum_eq_single_of_mem (targetsOf (h i) k) (mem_univ _)]
  · rw [ite_eq_left]; rfl
  · exact fun _ _ e => by rw [ite_eq_right]; exact e

theorem totalElig (i k) :
    let j := targetsOf (h i) k
    total G p Q h i (some (eligible k)) =
      if Before j i (loadOf Q (h j)) (loadOf Q (h i)) ∧ (h j).1 = j then wt G p i j else 0 := by
  classical
  intro j
  rw [census, sum_eq_single_of_mem j (mem_univ _)]
  · apply if_congr
    · exact and_iff_right rfl
    · rfl
    · rfl
  · intro _ _ hj
    rw [ite_eq_right]; exact fun e => hj e.1

theorem solution_iff :
    Block.Solution (system M Q) G p h ↔
    (∀ i, volOf (h i) = vol p i) ∧
    (∀ i, degOf (h i) = degree G p i) ∧
    (∀ i, targetsOf (h i) = targets G p i) ∧
    Rule G p Q (fun i => (h i).1) := by
  change (∀ i, Check Q i (h i) (total G p Q h i)) ↔ _
  simp only [Check, totalVol, totalDeg, totalLess, totalMass, forall_and]
  refine and_congr_right fun hv => and_congr_right fun hd => ?_
  simp only [hd, degree, hit_iff, ←funext_iff]
  refine and_congr_right fun ht => ?_
  have ht (i) : targetsOf (h i) = targets G p i := congrFun ht i
  have hl (i) : loadOf Q (h i) = load G p Q i := by rw [loadOf, hv, hd]; rfl
  have ok (i k) : loadOf Q (h i) < 1024 * Q * total G p Q h i (some (eligible k)) ↔
      Ok G p Q (fun j => (h j).1) i (targets G p i k) := by
    rw [totalElig, ht, hl, hl, Ok, ← and_assoc]
    split
    · next h => exact (and_iff_right h).symm
    · next h => simp [h]
  simp only [ok, ht]
  rfl

theorem solved {n : V → Fin M} (hn : Injective n) :
    ∃! a, Block.Solution (system M Q) G p a := by
  have small (i) : vol p i ≤ M := by
    rw [vol_card]
    simpa using Nat.card_le_card_of_injective (fun v : {v // p v = i} => n v)
      (hn.comp Subtype.val_injective)
  obtain ⟨f, hf, uniq⟩ := rule G p Q
  let a (i) : Header M := (f i, ⟨vol p i, Nat.lt_succ_of_le (small i)⟩,
    ⟨degree G p i, Nat.lt_succ_of_le ((degree_le ..).trans (Nat.mul_le_mul_left _ (small i)))⟩,
    targets G p i)
  simp_rw [solution_iff]
  refine ⟨a, ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl, hf⟩, ?_⟩
  rintro b ⟨v, d, t, r⟩
  exact funext fun i => Prod.ext (congrFun (uniq _ r) i)
    (Prod.ext (Fin.ext (v i)) (Prod.ext (Fin.ext (d i)) (t i)))

/-! ## Local certificate -/

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The separator tests in the DSL

They involve only bounded scans and arithmetic on unsigned quantities. We
assume (very generous) budgets; see `room` hypotheses in the final results
here.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator.Fast
open Graded

variable {M Q t : ℕ}
  {σ : Type}

abbrev port := Codec.fin 4

/-- Codec for sum labels. -/
abbrev label (M : ℕ) := (Codec.fin M).prod port

abbrev header (M : ℕ) : Codec (Round.Header M) :=
  (Codec.fin M).prod ((Codec.fin (M+1)).prod ((Codec.fin (4*M+1)).prod
    (Codec.pi fun _ : Trial => Codec.fin M)))

/-! ## Tree checks -/

/-! ## Header stats and checks -/

/-! ## Iteration -/

end Separator.Fast
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorMeso
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mesoscopic separator

Apply the local separator scheme at an intermediate scale, with a cheap
test. Combined with the bounded-scale scheme this supports two-stage
diagonalization.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Graded

set_option exponentiation.threshold 6000

namespace Separator.Fast

variable (s : Scale)

abbrev depth := (10^905) * s.T

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Price_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Basic tensor price calculus

No obstruction assumptions are required. Even the distances can be
arbitrary for many of the upper bounds (we then use just `[Dist S]`).

For network upper bounds one useful pattern is:

* enlarge the layout with pairs of wire indices as needed
  (`.prod (Layout.wire a b X)`, etc.);
* establish TP there using local factors (`Layout.At.tp`), local reindexing
  (`TP.pull`) and multiplication (`TP.mul`);
* contract, paying for the wires (`TP.trace`, `TP.send`);
* or sum out variables for free (`TP.contract`).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor

variable {S S' X Y Z : Type}

/-! ## Size -/

/-! ## Wires -/

namespace Wires

def map (W : Wires S) (f : S → S') : Wires S' where
  E := W.E
  src := fun i => f (W.src i)
  dst := fun i => f (W.dst i)
  alphabet := W.alphabet

end Wires

/-! ## Exact supply -/

/-! ## Short sums -/

/-! ## Tensor price upper bounds -/

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tensor-price profiles

We need the full family of ordinary flat prices for transfer in
EP (e and π). As an intermediate object, we use profiles that
needn't pay full price for wires. They transparently allow compactness
arguments.

Here we prove scaling and spectral-type addition laws: on any fixed
finite set `s` of sites, there is a sharp overhead per summation bit;
and if positive we get exact direct sum additivity in an appropriate
normalization. As in `Price/Sums` we expand a powered sum and group
by word type, relying on the weak sum hypothesis only once, to combine
type classes.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Flat

open Filter Topology
open scoped Classical

namespace Profile

variable {s : Finset Plane}

variable {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {L : Layout Plane X} {M : Layout Plane Y} {T : X → ℂ} {U : Y → ℂ}

/-! ### Selector scaling -/

/-! ### Sharp sum bounds -/

variable {I : Type} [Fintype I] {n : ℕ}

/-! ### Direct sum -/

def Block (s : Finset Plane) (L : Layout Plane X) (t : I → X → ℂ) : Prop :=
  ∀ a ∈ s, ∀ i j x y, L.rel a x y → t i x ≠ 0 → t j y ≠ 0 → i = j

end Profile

/-! ### Dropping labels -/

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Separation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {A : Type*} [CommMonoid A] [SemilatticeSup A]

variable {R : A → A → Prop} {u x y z a b : A}

namespace IsPrice
variable {v : A → ℝ} (hv : IsPrice R v)
include hv

lemma prod {ι : Type*} (s : Finset ι) (f : ι → A) :
    v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv.one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, hv.mul, ih]

lemma scale {c : ℝ} (hc : 0 ≤ c) : IsPrice R (fun x => c * v x) where
  mono h := mul_le_mul_of_nonneg_left (hv.mono h) hc
  mul x y := by rw [hv.mul, mul_add]
  sup x y := by rw [hv.sup, mul_max_of_nonneg _ _ hc]

end IsPrice

lemma isPrice_zero : IsPrice R (fun _ => 0) where
  mono _ := le_rfl
  mul _ _ := (add_zero _).symm
  sup _ _ := (max_self _).symm

lemma isClosed_price (R : A → A → Prop) : IsClosed {v | IsPrice R v} := by
  refine isClosed_of_closure_subset fun v hv => ?_
  have c (x : A) : Continuous (fun v : A → ℝ => v x) := continuous_apply x
  constructor
  · intro x y h
    exact closure_minimal (fun _ hw => IsPrice.mono hw h) (isClosed_le (c x) (c y)) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.mul hw x y)
      (isClosed_eq (c (x * y)) ((c x).add (c y))) hv
  · intro x y
    exact closure_minimal (fun _ hw => IsPrice.sup hw x y)
      (isClosed_eq (c (x ⊔ y)) ((c x).max (c y))) hv

lemma Compatible.isCompact_price (hR : Compatible R) (hu : IsPowerUnit R u) (B : ℝ) :
    IsCompact {v | IsPrice R v ∧ v u ≤ B} := by
  choose n hn using hu
  have h : IsCompact {v : A → ℝ | ∀ x, v x ∈ Set.Icc 0 (n x * B)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  refine h.of_isClosed_subset ?_ ?_
  · exact (isClosed_price R).inter (isClosed_le (continuous_apply _) continuous_const)
  rintro v ⟨hv, hB⟩ x
  refine ⟨hv.nonneg hR x, (hv.mono (hn x)).trans ?_⟩
  rw [hv.pow]
  exact mul_le_mul_of_nonneg_left hB (Nat.cast_nonneg _)

/-! ### Extending to a cancellative total preorder avoiding forbidden comparisons -/

/-! ### Normalization in a total preorder -/

/-! ### Comparison -/

/-! ### Price extension -/

variable {L U : A → ℝ → Prop} {c p : ℝ}

lemma Compatible.total_consistent [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ S, TotalOrder S ∧ R ≤ S ∧ Consistent S L U := by
  let bad x y := ∃ p q, L x p ∧ U y q ∧ q < p
  have hd : BadDirected bad := by
    rintro x y a b ⟨p, q, hx, hy, hqp⟩ ⟨r, s, ha, hb, hsr⟩
    refine ⟨x * a, y * a ⊔ x * b, ⟨_, _, hC.mul hx ha, hC.sup (hC.mul_upper hy (hC.upper ha))
      (hC.mul_upper (hC.upper hx) hb), max_lt (by gcongr) (by gcongr)⟩, ?_⟩
    rintro S hs (g|g)
    · exact hs.trans (hs.mul_right _ g) (hs.of_le le_sup_left)
    · exact hs.trans (hs.mul_left _ g) (hs.of_le le_sup_right)
  have hn : ∀ x y, bad x y → ¬ catalytic R x y := by
    rintro x y ⟨p, q, hx, hy, hqp⟩ hxy
    obtain ⟨k, hk⟩ := hR.powers_of_catalytic hu hxy
    refine not_le_of_gt hqp (le_of_amortized (k * c) fun n _ => ?_)
    exact h (hC.pow hx n) (hC.mul_upper (hC.pow_upper hy n) (hC.pow_upper hc k)) (hk n)
  obtain ⟨S, hs, hRS, hall⟩ := hR.exists_total hd hn
  exact ⟨S, hs, hRS, fun _ _ _ _ hx hy hxy => le_of_not_gt fun g =>
    hall _ _ ⟨_, _, hx, hy, g⟩ hxy⟩

/-- Tropical price extension principle. -/
theorem Compatible.extend [SupDistrib A] (hR : Compatible R)
    (hu : IsPowerUnit R u) (hc : U u c) (hC : Constraints L U) (h : Consistent R L U) :
    ∃ v, IsPrice R v ∧ (∀ x p, L x p → v x = p) ∧ (∀ x p, U x p → v x ≤ p) := by
  by_cases hex : ∃ w d, L w d ∧ 0 < d
  swap
  · have hn {x p} (hx : U x p) : 0 ≤ p := h hC.one hx (hR.one_le _)
    exact ⟨_, isPrice_zero, fun _ _ hx => le_antisymm (hn (hC.upper hx))
      (le_of_not_gt fun hp => hex ⟨_, _, hx, hp⟩), fun _ _ => hn⟩
  obtain ⟨w, d, hw, hd⟩ := hex
  obtain ⟨S, hs, hRS, g⟩ := hR.total_consistent hu hc hC h
  -- w can serve as an order unit; normalize there.
  have hwu : IsPowerUnit S w := by
    obtain ⟨k, hk⟩ := exists_nat_gt (c / d)
    have huv := (hs.total u (w ^ k)).resolve_right fun huv =>
      not_lt_of_ge (g (hC.pow hw k) hc huv) ((div_lt_iff₀ hd).mp hk)
    intro x
    obtain ⟨n, hn⟩ := hu x
    exact ⟨k * n, by rw [pow_mul]; exact hs.trans (hRS _ _ hn) (hs.pow n huv)⟩
  have hpos : ¬ S w 1 := fun hw1 => not_lt_of_ge (g hw (hC.upper hC.one) hw1) hd
  obtain ⟨v, hv, hvw⟩ : ∃ v, IsPrice S v ∧ v w = d := by
    obtain ⟨v, hv, hvw⟩ := hs.normalize hwu hpos
    exact ⟨_, hv.scale hd.le, by rw [hvw, mul_one]⟩
  -- The bounds follow by consistency on powers.
  have upper (x p) (hx : U x p) : v x ≤ p := by
    refine le_of_amortized d fun n _ => ?_
    obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
    rw [← hv.pow]
    refine (hv.mono hr).trans ?_
    rw [hv.pow, hvw, Nat.cast_succ, add_mul, one_mul]
    exact add_le_add_left (g (hC.pow hw m) (hC.pow_upper hx n) hl) _
  refine ⟨v, hv.weaken hRS, ?_, upper⟩
  intro x p hx
  refine le_antisymm (upper _ _ (hC.upper hx)) (le_of_amortized d fun n _ => ?_)
  obtain ⟨m, hl, hr⟩ := hs.bracket hwu (x ^ n)
  refine (g (hC.pow hx n) (hC.upper (hC.pow hw _)) hr).trans ?_
  rw [Nat.cast_succ, add_mul, one_mul, ← hvw, ← hv.pow, ← hv.pow]
  exact add_le_add_left (hv.mono hl) _

/-! ### Special cases of extension -/

variable {B : Type*} [CommMonoid B] [SemilatticeSup B]
  {S : B → B → Prop} {v : B → ℝ}

/-- If f preserves product, 1 and join, and reflects preorder, prices extend along f,
provided the image contains an order unit. -/
theorem Compatible.extend_image [SupDistrib A] (hR : Compatible R)
    (hv : IsPrice S v) (f : B →* A)
    (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (href : ∀ x y, R (f x) (f y) → S x y)
    {u : B} (hu : IsPowerUnit R (f u)) :
    ∃ w, IsPrice R w ∧ ∀ x, w (f x) = v x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hm {x y p q} : L x p → L y q → L (x * y) (p + q) := by
    rintro ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
    exact ⟨b * c, map_mul .., hv.mul ..⟩
  have hc : Constraints L L :=
    ⟨⟨1, map_one _, hv.one⟩, fun h => h, hm, hm, by
      rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b ⊔ c, hf .., hv.sup ..⟩⟩
  have h : Consistent R L L := by
    rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩ g
    exact hv.mono (href b c g)
  obtain ⟨w, hw, he, _⟩ := hR.extend hu ⟨u, rfl, rfl⟩ hc h
  exact ⟨w, hw, fun x => he _ _ ⟨x, rfl, rfl⟩⟩

lemma UpperJoin.mul [SupDistrib A] {r : A → ℝ} (hr : ∀ x y, r (x * y) = r x + r y)
    {q} (h : UpperJoin r x p) (g : UpperJoin r y q) : UpperJoin r (x * y) (p + q) := by
  induction h with
  | single x =>
    induction g with
    | single y => rw [← hr]; exact .single _
    | join _ _ ih ig => rw [SupDistrib.mul_sup, add_max]; exact .join ih ig
  | join _ _ ih ig => rw [SupDistrib.sup_mul, ← max_add_add_right]; exact .join ih ig

/-- Suppose `r` is multiplicative (but needn't respect joins) and agrees with an old price
on old resources. We want to extend this price and stay bounded above by `r`. The key
assumption is "relocation": a way `M` of moving new resources to old ones, closed under
joins, with

* transfer: if an old resource is dominated by a new one, and the latter is moved to an old
  resource, it still dominates (for the old preorder);
* each new resource can be moved cheaply: at old price at most the `r`-value.

We use this for `r` a convex combination of two prices (taking the cheaper of two movements). -/
theorem Compatible.extend_move [SupDistrib A] (hR : Compatible R) (hu : IsPowerUnit R u)
    (hv : IsPrice S v) (f : B →* A)
    (r : A → ℝ) (hr : ∀ x y, r (x * y) = r x + r y) (he : ∀ b, r (f b) = v b)
    (M : A → B → Prop)
    (join : ∀ x y b c, M x b → M y c → M (x ⊔ y) (b ⊔ c))
    (transfer : ∀ b x c, R (f b) x → M x c → S b c)
    (cheap : ∀ x, ∃ b, M x b ∧ v b ≤ r x) :
    ∃ w, IsPrice R w ∧ (∀ b, w (f b) = v b) ∧ ∀ x, w x ≤ r x := by
  let L x p := ∃ b, f b = x ∧ v b = p
  have hc : Constraints L (UpperJoin r) := by
    refine ⟨⟨1, map_one _, hv.one⟩, ?_, ?_, UpperJoin.mul hr, .join⟩
    · rintro _ _ ⟨b, rfl, rfl⟩
      rw [← he]
      exact .single _
    · rintro _ _ _ _ ⟨b, rfl, rfl⟩ ⟨c, rfl, rfl⟩
      exact ⟨b * c, map_mul .., hv.mul ..⟩
  have move {x p} (h : UpperJoin r x p) : ∃ b, M x b ∧ v b ≤ p := by
    induction h with
    | single x => exact cheap x
    | join _ _ ih ig =>
      obtain ⟨b, hb, hvb⟩ := ih
      obtain ⟨c, hc, hvc⟩ := ig
      exact ⟨_, join _ _ _ _ hb hc, by rw [hv.sup]; exact max_le_max hvb hvc⟩
  have h : Consistent R L (UpperJoin r) := by
    rintro _ y _ _ ⟨b, rfl, rfl⟩ g h
    obtain ⟨c, hc, hvc⟩ := move g
    exact (hv.mono (transfer b y c h hc)).trans hvc
  obtain ⟨w, hw, hl, hr⟩ := hR.extend hu (.single _) hc h
  exact ⟨w, hw, fun b => hl _ _ ⟨b, rfl, rfl⟩, fun x => hr _ _ (.single _)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

/-- A raw nonzero tensor. -/
structure Raw (S : Type) where
  X : Type
  [finite : Finite X]
  lay : Layout S X
  val : X → ℂ
  ne_zero : val ≠ 0

attribute [instance] Raw.finite

variable {r s t : Raw S}

namespace Raw

abbrev of [Finite X] (L : Layout S X) (T : X → ℂ) (h : T ≠ 0) : Raw S := ⟨X, L, T, h⟩

lemma exists_ne (r : Raw S) : ∃ x, r.val x ≠ 0 := by
  by_contra! h
  exact r.ne_zero (funext h)

instance instNonemptyX (r : Raw S) : Nonempty r.X :=
  let ⟨x, _⟩ := r.exists_ne
  ⟨x⟩

end Raw

/-! ### Commutative monoid -/

/-! ### Bounds -/

/-! ### Allowed objects -/

/-! ### Wires -/

open Classical

/-! ### One bounded restriction -/

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_WireGeometry_Defs
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Geometry interface for finite wire metrics

Following the spectral geometry argument (shifted crossing and its
consequences) in *Euclidean geometry in the asymptotic spectrum of
tensors*. We use classes of finite distance matrices instead of spaces and
ultralimits. Two outputs:
* Kirszbraun for wire metrics. This also extends auxiliary constraints.
* A non-tree wire metric yields the Euclidean plane.

See §2 of *Robust Euclidean tensor costs...* for context about the
ordinary and modular spectra.
-/

section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

variable {I J : Type}

abbrev IsPseudo.space {d : Distance I} (h : IsPseudo d) : PseudoMetricSpace I where
  dist := d
  dist_self := h.self
  dist_comm := h.comm
  dist_triangle := h.triangle

/-- Strict violation of the four-point condition. -/
def NonTree (d : Distance I) : Prop :=
  ∃ a b c e, max (d a c + d b e) (d a e + d b c) < d a b + d c e

/-- An extra condition to be preserved while inserting new points.
The condition can depend on an arbitrary marking of sites parametrized by A. -/
structure Constraint (F : Family) (A : Type) where
  holds : ∀ {I : Type} [Fintype I] [Nonempty I], (A → I) → Distance I → Prop
  closed : ∀ {I : Type} [Fintype I] [Nonempty I] (i : A → I), IsClosed {d | holds i d}
  pull : ∀ {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance J} (f : I → J) (i : A → I), holds (f ∘ i) d → holds i (d.pull f)
  good : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → F.good d
  insert : ∀ {I : Type} [Fintype I] [Nonempty I] {d : Distance I} {i : A → I},
    holds i d → ∀ a b : I, ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ∃ d' : Distance (Option I), holds (some ∘ i) d' ∧ d'.pull some = d ∧
      Between d' (some a) (some b) none t

/-- Results in the purely metric part of the argument. -/
class MetricResults : Prop where
  /-- Kirszbraun-type theorem with extra constraints. If the allowed
  distances are majorized by planar distances (with a fixed factor),
  more points can be added preserving the majorization. -/
  extend (F : Family) {A : Type} (C : Constraint F A)
    {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {d : Distance I} {i : A → I} (h : C.holds i d)
    (f : I → J) (hf : Function.Injective f)
    (p : J → EuclideanSpace ℝ (Fin 2)) {s : ℝ} (hs : 0 ≤ s)
    (hd : ∀ a b, d a b ≤ s * dist (p (f a)) (p (f b))) :
    ∃ d' : Distance J, C.holds (f ∘ i) d' ∧ d'.pull f = d ∧
      ∀ a b, d' a b ≤ s * dist (p a) (p b)
  /-- A non-tree metric gives rise to planar metrics. -/
  plane (F : Family) {I : Type} [Fintype I] [Nonempty I] {d : Distance I}
    (hd : F.good d) (hnt : NonTree d) {J : Type} [Fintype J] [Nonempty J]
    (p : J → EuclideanSpace ℝ (Fin 2)) :
    F.good (fun x y => dist (p x) (p y))

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Wire laws for tropical tensor prices

* A price evaluates on wires of given endpoints proportionally to log dimension.
* Prices in strict mode induce `LogPrice`. We prove an ordinary sum inequality
  charging for sharing the index along a star of wires. This uses word types
  (subexponential count) and baskets.
* In either mode there results a family of wire metrics for the metric geometry
  interface. For Kirszbraun we give the additional constraint of extending
  any fixed price.

We rely on `WireGeometry` results as explicit assembly hypotheses as needed.

-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open WireGeometry Filter

variable {S S' X Y I : Type} {m : Mode}

/-! ### Wire prices -/

lemma bits_fin_two : bits (Fin 2) = 1 := by norm_num [bits_eq]

lemma bits_le_bits [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    bits X ≤ bits Y ↔ Fintype.card X ≤ Fintype.card Y := by
  rw [bits_le_iff, rpow_bits, Nat.cast_le]

variable [Fintype S] [Nonempty S]

/-! ### Ordinary sums -/

/-! ### The family for metric geometry -/

/-! ### Upper bounds from the synthetic predicate -/

/-- A set of all the endpoints. -/
def endpoints (W : Wires S') : Set S' :=
  Set.range W.src ∪ Set.range W.dst

lemma endpoints_finite (W : Wires S') : (endpoints W).Finite :=
  (Set.finite_range _).union (Set.finite_range _)

lemma src_mem (W : Wires S') (i) : W.src i ∈ endpoints W := .inl ⟨_, rfl⟩
lemma dst_mem (W : Wires S') (i) : W.dst i ∈ endpoints W := .inr ⟨_, rfl⟩

/-- Model a finite subset of sites by a finite type, with a retraction onto it. -/
lemma finite_sites (A : Set Plane) (h : A.Finite) :
    ∃ (J : Type) (_ : Fintype J) (_ : Nonempty J) (q : J → Plane) (r : Plane → J),
      Function.Injective q ∧ ∀ x ∈ A, q (r x) = x := by
  let D := insert (0 : Plane) A
  let q : D → Plane := Subtype.val
  have : Nonempty D := ⟨⟨_, Set.mem_insert _ _⟩⟩
  obtain ⟨r, hr⟩ := (Subtype.val_injective (p := (· ∈ D))).hasLeftInverse
  exact ⟨D, (h.insert 0).fintype, inferInstance, q, r, Subtype.val_injective,
    fun x hx => congrArg q (hr ⟨x, Set.mem_insert_of_mem _ hx⟩)⟩

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_WireGeometry_Realize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Realization in geodesic metric spaces

A compactness argument. Every finite seed metric in the family embeds into
a Busemann convex geodesic metric space with all finite configurations in
the family. This lets us access the sector geometry of the release.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set OAI.NumberTheory.Transcendence.Shared.SpectralBooks

variable {I J : Type}

variable {F : Family}

/-! ## Compactness -/

open Term

def req (v : Request I) : Set (Distance (Term I)) :=
  {d | Between d v.a v.b v.z v.t}

/-! ## Passing to a metric space -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_WireGeometry_Comparison
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparison geometry

We derive squared-distance comparison and obtain a plane from non-treeness.
We streamline the blow-up argument. Rather than classifying tangent cones,
we tighten a finite configuration (preserving specified lengths, shortening
the others). Minimality then forces radial scaling to be exact. The release's
sector geometry and norm rigidity identify sectors as Euclidean; a length
comparison glues the sectors at the comparison point.

The sector-to-linear-space argument follows in part the release's
`SectorQuadratic`; here we also track admissibility and dimension.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology OAI.NumberTheory.Transcendence.Shared.SpectralBooks

variable {F : Family}

def HasPlane (F : Family) : Prop :=
  Local F (dist : Distance (EuclideanSpace ℝ (Fin 2)))

/-! ## Sector geometry -/

/-- Two consequences of realizing the lengths in a Euclidean sector. -/
structure SectorLaws (F : Family) (a c d : ℝ) (D : ℝ → ℝ) : Prop where
  quadratic : ∀ t ∈ Icc (0 : ℝ) 1, D t ^2 = (1-t)*a^2 + t*d^2 - t*(1-t)*c^2
  acute : ¬HasPlane F → d < a+c → d^2 < a^2+c^2

variable {X : Type} [MetricSpace X]

/-! ## Tightening a finite configuration -/

variable {I : Type} [Fintype I] [Nonempty I] {d : Distance I}

/-- Cannot shrink the metric preserving distances from o and the edge xy. -/
def Tight (F : Family) (o x y : I) (d : Distance I) : Prop :=
  ∀ e : Distance I, F.good e → e ≤ d → e o = d o → e x y = d x y → e = d

/-! ## Gluing two sectors -/

/-! ## Results -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_WireGeometry_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Filter Topology

abbrev W (X : Type) := wire X ℂ

variable {X Y R R' : Type}

def Works [Fintype R] [Fintype R'] (f : Cut X Y R) (g : Cut X Y R') :=
  tmul (W X) (W Y) = f.eval + g.eval ∘ rev

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-- Predicate on dimension rates and scale, with all the types existential. -/
def CutSizes (x y r r' : ℝ) (n : ℕ) :=
  ∃ (X Y R R' : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Fintype R) (_ : Fintype R')
    (f : Cut X Y R) (g : Cut X Y R'),
    bits X = x * n ∧ bits Y = y * n ∧ bits R = r * n ∧ bits R' = r' * n ∧ Works f g

/-! ## A charge calculus (compare TP) -/

namespace LogPrice

variable {S : Type}

/-! ## Splitting a moving leg

We now aim at joint convexity. Given a tensor with two movable legs,
we use the unbalanced decomposition to split the first one, relative
to a chosen pair of sites a,b. Specifically, we view that leg as
attached to an output leg by an identity wire, take a power, add a large
auxiliary wire between a and b, and apply the decomposition to this
pair of wires.

A summand has high price (for any chosen target placement). Each
summand has upper bounds when placing the output along [a,b]. After
accounting for auxiliary wire cost:

* It costs no more than the parent at the same position, since the
  replacement can be done right there.
* The plus summand costs at most the parent's cost with first leg at
  b, plus cut size excess (over the auxiliary wire size) times distance
  from b. Indeed the cut separates output (and auxiliary a) from input
  (and auxiliary b). The other summand satisfies the bound with a,b
  reversed.

Thus we get a new landscape of two-leg placement costs with **one**
of two shifted bounds. We allow affine rescaling throughout.
-/

variable {Z I : Type}
abbrev placed (X Z : Type) (L : Layout S I) (x y : S) :=
  (Layout.atom x X).prod ((Layout.atom y Z).prod L)

/-! ## Coupling two moves

First split to interpolate one leg by balancing both outcomes at the
usual interpolated value. Then we start with the bound obtained by
independent moves and bootstrap it to synchronized moves. This avoids
compactness/exposure arguments about low-discrepancy tensors. In fact
any universal coupling bound bootstraps to one with both off-diagonal
masses halved: apply the bound to the landscape from another split. One
of the off-diagonal outcomes can be charged to a diagonal one (plus the
shift), and we can set the shift to equalize.
-/

open Set

end LogPrice

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_WireGeometry_Kirsz
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Kirszbraun extension with auxiliary constraints

Here is a simple proof from CAT(0) comparison. For one more point, first
allow its majorizing Euclidean position to vary. Feasible positions form a
closed set. For an active constraint we can move the position *towards*
that site by moving the added metric point along a geodesic; this follows
from CAT(0) comparison. At a position closest to a given target, therefore,
the squared distances to all active sites have nonnegative directional
derivative towards target. Thus if we are not at target we can move
a little towards target (with no change to the metric), contradiction.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.WireGeometry

open Set Filter Topology AffineMap

variable {F : Family} {A : Type} (C : Constraint F A)
variable {I J : Type} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

section Insert

-- just a predicate on positions and metrics
def feasible (i : A → I) (d : Distance I) (p : I → E)
    (x : E) (e : Distance (Option I)) : Prop :=
  C.holds (some ∘ i) e ∧ e.pull some = d ∧
  ∀ a, e none (some a) ≤ dist x (p a)

end Insert

open Function

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end

section
-- module Solutions.OAIQ846ER.Transcendence_Torsion_ZHat
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.instFactPrimeQ _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Profinite integers

We use the product of the p-adic integers, with its product topology.
Here we develop its reduction maps and their inverse-limit property.
Also records our name `QZ` for rational numbers mod 1.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace ZHat
open Function Topology Filter

instance instCharZero : CharZero ZHat := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  constructor
  intro m n h
  simpa using congrArg (proj p) h

end ZHat
end OAI.NumberTheory.Transcendence
end
end
end


