-- Prove2me | Definitions.hex_84.hex_c3.Def_OAIQ846ER018
-- name    : OAIQ846ER018
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:56:27.819368+00:00
-- url     : https://prove2.me/theorems/84c38118-9a41-5bc8-b357-3eabb407328f
-- title:
--   Definitions bundle OAIQ846ER018 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 1184 declarations of OpenAI's Lean: 899 definitions, 18 inductive types or structures, 14 instances and 253 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.centers`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.hi`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.lo`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.mid`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.seedBlock`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_0`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_100`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_102`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_106`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_107`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_108`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_109`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_111`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_112`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_113`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_114`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_115`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_117`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_118`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_119`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_120`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_121`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_122`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_123`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_124`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_125`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_126`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_127`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_128`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_129`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_13`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_130`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_131`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_132`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_133`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_134`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_135`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_136` and 877 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Activation_High_Seed`, `ExtendedRiemannHypothesis_Clock_Bits_Expansion`, `ExtendedRiemannHypothesis_Clock_Bits_Result`, `Transcendence_Tensor_Diagonal_DSL`, `Transcendence_Tensor_Diagonal_DSLGrid`, `Transcendence_Tensor_Diagonal_DiskBasic`, `Transcendence_Tensor_Diagonal_DiskEuler`, `Transcendence_Tensor_Diagonal_DiskPanel`, `Transcendence_Tensor_Diagonal_DiskRouting`, `Transcendence_Tensor_Diagonal_GrammarProject`, `Transcendence_Tensor_Diagonal_GrammarSpec`, `Transcendence_Tensor_Diagonal_GrammarZipper`, `Transcendence_Tensor_Diagonal_Host`, `Transcendence_Tensor_Diagonal_HostCargo`, `Transcendence_Tensor_Diagonal_HostPacket`, `Transcendence_Tensor_Diagonal_HostSimulate`, `Transcendence_Tensor_Diagonal_Map`, `Transcendence_Tensor_Diagonal_PatchDecoder`, `Transcendence_Tensor_Diagonal_PatchFinish`, `Transcendence_Tensor_Diagonal_PatchNetwork`, `Transcendence_Tensor_Diagonal_PatchStraighten`, `Transcendence_Tensor_Diagonal_PhaseA`, `Transcendence_Tensor_Diagonal_PhaseALoom`, `Transcendence_Tensor_Diagonal_PhaseASpeed`, `Transcendence_Tensor_Diagonal_PhaseBOutput`, `Transcendence_Tensor_Diagonal_PhaseBProfile`, `Transcendence_Tensor_Diagonal_PhaseBRows`, `Transcendence_Tensor_Diagonal_PhaseBSlabs`, `Transcendence_Tensor_Diagonal_SeparatorConstruction`, `Transcendence_Tensor_Diagonal_SeparatorFast`, `Transcendence_Tensor_Diagonal_SeparatorMeso`, `Transcendence_Tensor_Diagonal_SeparatorProgress`, `Transcendence_Tensor_Diagonal_SeparatorRound`, `Transcendence_Tensor_Diagonal_SeparatorTree`, `Transcendence_Tensor_Diagonal_SocketCharge`, `Transcendence_Tensor_Diagonal_Soup`, `Transcendence_Tensor_Flat_Profile`, `Transcendence_Tensor_Robust_AmplifierSpec`, `Transcendence_Tensor_Robust_Final`, `Transcendence_Tensor_Robust_Labels`, `Transcendence_Tensor_Robust_Routes`, `Transcendence_Tensor_Tropical_Crossing`, `Transcendence_Tensor_Tropical_Laws`, `Transcendence_Tensor_Tropical_Object`, `Transcendence_Tensor_Tropical_Simulation`, `Transcendence_Tensor_Tropical_Trajectory`, `Transcendence_Tensor_WireGeometry_Crossing`.
--
--   **Imports.** It imports the bundles `OAIQ846ER005`, `OAIQ846ER006`, `OAIQ846ER007`, `OAIQ846ER009`, `OAIQ846ER010` and `OAIQ846ER011` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER031` and `OAIQ846ER034`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_1590_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast_q846` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt_easy_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.expansion_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Bus.Small.fast_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.CompressionImpliesPhaseA.assemblyStep_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchImpliesCompression.assemblyStep_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Stage.fast_q846`, `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.Starter.wt_easy_q846` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.SparseGenus.assemblyStep_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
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
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.Abel
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Order.WithTop
import Definitions.hex_3a.hex_dc.Def_OAIQ846ER005
import Definitions.hex_d7.hex_26.Def_OAIQ846ER006
import Definitions.hex_db.hex_5d.Def_OAIQ846ER007
import Definitions.hex_b0.hex_49.Def_OAIQ846ER009
import Definitions.hex_0d.hex_d3.Def_OAIQ846ER010
import Definitions.hex_f2.hex_1d.Def_OAIQ846ER011

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Activation_High_Seed
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

def hi : ℝ := s.b / s.X
def lo : ℝ := (1 / s.b) / s.X

def mid (i : ℝ × ℝ) :=
  (log i.1 + log i.2) / 2 - log s.X

def centers := s.H.intervals.image (mid s)

def seedBlock : Block :=
  (centers s).toList.map (Batch.mk .first)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.High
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

@[reducible] noncomputable def ec55528_3449_1_82 :
    Nat :=
  ec55528_3449_1_62 (nat_lit 1)

@[reducible] noncomputable def ec55528_3449_1_495 :
    Nat :=
  Nat.mul (nat_lit 4) ec55528_3449_1_486

@[reducible] noncomputable def ec55528_3449_1_496 :
    Nat :=
  Nat.mul (nat_lit 4) ec55528_3449_1_491

@[reducible] noncomputable def ec55528_3449_1_497 :
    Nat :=
  ec55528_3449_1_312 ec55528_3449_1_296

@[reducible] noncomputable def ec55528_3449_1_498 :
    Nat :=
  ec55528_3449_1_310 ec55528_3449_1_296

@[reducible] noncomputable def ec55528_3449_1_499 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_291

@[reducible] noncomputable def ec55528_3449_1_500 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_291

@[reducible] noncomputable def ec55528_3449_1_501 :
    Nat :=
  Nat.mul (nat_lit 100) ec55528_3449_1_488

@[reducible] noncomputable def ec55528_3449_1_502 :
    Nat :=
  ec55528_3449_1_313 ec55528_3449_1_298

@[reducible] noncomputable def ec55528_3449_1_503 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_299

@[reducible] noncomputable def ec55528_3449_1_504 :
    Nat :=
  Nat.mul (nat_lit 65536) ec55528_3449_1_497

@[reducible] noncomputable def ec55528_3449_1_505 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_299

@[reducible] noncomputable def ec55528_3449_1_506 :
    Nat :=
  Nat.mul (nat_lit 65536) ec55528_3449_1_494

@[reducible] noncomputable def ec55528_3449_1_507 :
    Nat :=
  ec55528_3449_1_324 ec55528_3449_1_304

@[reducible] noncomputable def ec55528_3449_1_508 :
    Nat :=
  ec55528_3449_1_323 ec55528_3449_1_304

@[reducible] noncomputable def ec55528_3449_1_509 :
    Nat :=
  Nat.add ec55528_3449_1_365 ec55528_3449_1_335

@[reducible] noncomputable def ec55528_3449_1_510 :
    Nat :=
  Nat.add ec55528_3449_1_366 ec55528_3449_1_336

@[reducible] noncomputable def ec55528_3449_1_511 :
    Nat :=
  Nat.add ec55528_3449_1_264 ec55528_3449_1_454

@[reducible] noncomputable def ec55528_3449_1_512 :
    Nat :=
  Nat.add ec55528_3449_1_388 ec55528_3449_1_328

@[reducible] noncomputable def ec55528_3449_1_513 :
    Nat :=
  Nat.add ec55528_3449_1_297 ec55528_3449_1_413

@[reducible] noncomputable def ec55528_3449_1_514 :
    Nat :=
  Nat.add ec55528_3449_1_463 ec55528_3449_1_255

@[reducible] noncomputable def ec55528_3449_1_515 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4503599627370495)) ec55528_3449_1_510

@[reducible] noncomputable def ec55528_3449_1_516 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 198158383604301823)) ec55528_3449_1_509

@[reducible] noncomputable def ec55528_3449_1_517 :
    Nat :=
  ec55528_3449_1_28 ec55528_3449_1_511

@[reducible] noncomputable def ec55528_3449_1_518 :
    Nat :=
  Nat.add ec55528_3449_1_399 ec55528_3449_1_327

@[reducible] noncomputable def ec55528_3449_1_519 :
    Nat :=
  Nat.add ec55528_3449_1_359 ec55528_3449_1_363

@[reducible] noncomputable def ec55528_3449_1_520 :
    Nat :=
  Nat.add ec55528_3449_1_341 ec55528_3449_1_391

@[reducible] noncomputable def ec55528_3449_1_521 :
    Nat :=
  Nat.add ec55528_3449_1_300 ec55528_3449_1_424

@[reducible] noncomputable def ec55528_3449_1_522 :
    Nat :=
  Nat.add ec55528_3449_1_402 ec55528_3449_1_334

@[reducible] noncomputable def ec55528_3449_1_523 :
    Nat :=
  Nat.add ec55528_3449_1_398 ec55528_3449_1_328

@[reducible] noncomputable def ec55528_3449_1_524 :
    Nat :=
  Nat.add ec55528_3449_1_330 ec55528_3449_1_398

@[reducible] noncomputable def ec55528_3449_1_525 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26214374)) ec55528_3449_1_513

@[reducible] noncomputable def ec55528_3449_1_526 :
    Nat :=
  Nat.add ec55528_3449_1_329 ec55528_3449_1_410

@[reducible] noncomputable def ec55528_3449_1_527 :
    Nat :=
  Nat.add ec55528_3449_1_410 ec55528_3449_1_327

@[reducible] noncomputable def ec55528_3449_1_528 :
    Nat :=
  Nat.add ec55528_3449_1_344 ec55528_3449_1_400

@[reducible] noncomputable def ec55528_3449_1_529 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_519

@[reducible] noncomputable def ec55528_3449_1_530 :
    Nat :=
  ec55528_3449_1_28 ec55528_3449_1_521

@[reducible] noncomputable def ec55528_3449_1_531 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 29514790517935282585574)) ec55528_3449_1_524

@[reducible] noncomputable def ec55528_3449_1_532 :
    Nat :=
  ec55528_3449_1_12 ec55528_3449_1_522

@[reducible] noncomputable def ec55528_3449_1_533 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9444732965739289378815)) ec55528_3449_1_520

@[reducible] noncomputable def ec55528_3449_1_534 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113336867647015345979392) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113336867647015345979392) ec55528_3449_1_131) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113336867647015345979392) ec55528_3449_1_131 ec55528_3449_1_232 ec55528_3449_1_462

@[reducible] noncomputable def ec55528_3449_1_535 :
    Nat :=
  ec55528_3449_1_12 ec55528_3449_1_528

@[reducible] noncomputable def ec55528_3449_1_536 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1298650782789152433764674)) ec55528_3449_1_526

@[reducible] noncomputable def ec55528_3449_1_537 :
    Nat :=
  Nat.add ec55528_3449_1_364 ec55528_3449_1_409

@[reducible] noncomputable def ec55528_3449_1_538 :
    Nat :=
  Nat.add ec55528_3449_1_360 ec55528_3449_1_414

@[reducible] noncomputable def ec55528_3449_1_539 :
    Nat :=
  ec55528_3449_1_14 ec55528_3449_1_537

@[reducible] noncomputable def ec55528_3449_1_540 :
    Nat :=
  ec55528_3449_1_443 ec55528_3449_1_348

@[reducible] noncomputable def ec55528_3449_1_541 :
    Nat :=
  ec55528_3449_1_0 ec55528_3449_1_538

@[reducible] noncomputable def ec55528_3449_1_542 :
    Nat :=
  ec55528_3449_1_443 ec55528_3449_1_361

@[reducible] noncomputable def ec55528_3449_1_543 :
    Nat :=
  Nat.add ec55528_3449_1_452 ec55528_3449_1_348

@[reducible] noncomputable def ec55528_3449_1_544 :
    Nat :=
  Nat.add ec55528_3449_1_395 ec55528_3449_1_427

@[reducible] noncomputable def ec55528_3449_1_545 :
    Nat :=
  Nat.add ec55528_3449_1_404 ec55528_3449_1_418

@[reducible] noncomputable def ec55528_3449_1_546 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_545

@[reducible] noncomputable def ec55528_3449_1_547 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9007199254740990)) ec55528_3449_1_544

@[reducible] noncomputable def ec55528_3449_1_548 :
    Nat :=
  Nat.add ec55528_3449_1_465 ec55528_3449_1_362

@[reducible] noncomputable def ec55528_3449_1_549 :
    Nat :=
  Nat.add ec55528_3449_1_433 ec55528_3449_1_420

@[reducible] noncomputable def ec55528_3449_1_550 :
    Nat :=
  Nat.add ec55528_3449_1_475 ec55528_3449_1_357

@[reducible] noncomputable def ec55528_3449_1_551 :
    Nat :=
  Nat.add ec55528_3449_1_488 ec55528_3449_1_327

@[reducible] noncomputable def ec55528_3449_1_552 :
    Nat :=
  Nat.add ec55528_3449_1_486 ec55528_3449_1_328

@[reducible] noncomputable def ec55528_3449_1_553 :
    Nat :=
  Nat.add ec55528_3449_1_416 ec55528_3449_1_436

@[reducible] noncomputable def ec55528_3449_1_554 :
    Nat :=
  Nat.add ec55528_3449_1_478 ec55528_3449_1_356

@[reducible] noncomputable def ec55528_3449_1_555 :
    Nat :=
  ec55528_3449_1_8 ec55528_3449_1_549

@[reducible] noncomputable def ec55528_3449_1_556 :
    Nat :=
  Nat.add ec55528_3449_1_403 ec55528_3449_1_464

@[reducible] noncomputable def ec55528_3449_1_557 :
    Nat :=
  Nat.add ec55528_3449_1_470 ec55528_3449_1_394

@[reducible] noncomputable def ec55528_3449_1_558 :
    Nat :=
  Nat.add ec55528_3449_1_441 ec55528_3449_1_425

@[reducible] noncomputable def ec55528_3449_1_559 :
    Nat :=
  Nat.add ec55528_3449_1_386 ec55528_3449_1_477

@[reducible] noncomputable def ec55528_3449_1_560 :
    Nat :=
  Nat.add ec55528_3449_1_481 ec55528_3449_1_358

@[reducible] noncomputable def ec55528_3449_1_561 :
    Nat :=
  Nat.add ec55528_3449_1_473 ec55528_3449_1_383

@[reducible] noncomputable def ec55528_3449_1_562 :
    Nat :=
  ec55528_3449_1_14 ec55528_3449_1_550

@[reducible] noncomputable def ec55528_3449_1_563 :
    Nat :=
  ec55528_3449_1_8 ec55528_3449_1_553

@[reducible] noncomputable def ec55528_3449_1_564 :
    Nat :=
  Nat.add ec55528_3449_1_431 ec55528_3449_1_449

@[reducible] noncomputable def ec55528_3449_1_565 :
    Nat :=
  Nat.add ec55528_3449_1_466 ec55528_3449_1_406

@[reducible] noncomputable def ec55528_3449_1_566 :
    Nat :=
  ec55528_3449_1_11 ec55528_3449_1_558

@[reducible] noncomputable def ec55528_3449_1_567 :
    Nat :=
  ec55528_3449_1_0 ec55528_3449_1_560

@[reducible] noncomputable def ec55528_3449_1_568 :
    Nat :=
  Nat.add ec55528_3449_1_439 ec55528_3449_1_445

@[reducible] noncomputable def ec55528_3449_1_569 :
    Nat :=
  Nat.add ec55528_3449_1_505 ec55528_3449_1_345

@[reducible] noncomputable def ec55528_3449_1_570 :
    Nat :=
  Nat.add ec55528_3449_1_430 ec55528_3449_1_461

@[reducible] noncomputable def ec55528_3449_1_571 :
    Nat :=
  ec55528_3449_1_11 ec55528_3449_1_564

@[reducible] noncomputable def ec55528_3449_1_572 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_565

@[reducible] noncomputable def ec55528_3449_1_573 :
    Nat :=
  Nat.add ec55528_3449_1_412 ec55528_3449_1_472

@[reducible] noncomputable def ec55528_3449_1_574 :
    Nat :=
  ec55528_3449_1_8 ec55528_3449_1_568

@[reducible] noncomputable def ec55528_3449_1_575 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9007199254740991)) ec55528_3449_1_570

@[reducible] noncomputable def ec55528_3449_1_577 :
    Nat :=
  Nat.add ec55528_3449_1_397 ec55528_3449_1_501

@[reducible] noncomputable def ec55528_3449_1_578 :
    Nat :=
  Nat.add ec55528_3449_1_451 ec55528_3449_1_457

@[reducible] noncomputable def ec55528_3449_1_579 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_573

@[reducible] noncomputable def ec55528_3449_1_580 :
    Nat :=
  Nat.add ec55528_3449_1_446 ec55528_3449_1_467

@[reducible] noncomputable def ec55528_3449_1_581 :
    Nat :=
  ec55528_3449_1_8 ec55528_3449_1_577

@[reducible] noncomputable def ec55528_3449_1_582 :
    Nat :=
  ec55528_3449_1_11 ec55528_3449_1_578

@[reducible] noncomputable def ec55528_3449_1_583 :
    Nat :=
  Nat.add ec55528_3449_1_492 ec55528_3449_1_427

@[reducible] noncomputable def ec55528_3449_1_584 :
    Nat :=
  Nat.add ec55528_3449_1_458 ec55528_3449_1_471

@[reducible] noncomputable def ec55528_3449_1_585 :
    Nat :=
  Nat.add ec55528_3449_1_484 ec55528_3449_1_437

@[reducible] noncomputable def ec55528_3449_1_586 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_580

@[reducible] noncomputable def ec55528_3449_1_587 :
    Nat :=
  Nat.add ec55528_3449_1_447 ec55528_3449_1_479

@[reducible] noncomputable def ec55528_3449_1_591 :
    Nat :=
  ec55528_3449_1_11 ec55528_3449_1_585

@[reducible] noncomputable def ec55528_3449_1_592 :
    Nat :=
  ec55528_3449_1_8 ec55528_3449_1_587

@[reducible] noncomputable def ec55528_3449_1_593 :
    Nat :=
  Nat.add ec55528_3449_1_379 ec55528_3449_1_515

@[reducible] noncomputable def ec55528_3449_1_594 :
    Nat :=
  Nat.add ec55528_3449_1_368 ec55528_3449_1_516

@[reducible] noncomputable def ec55528_3449_1_595 :
    Nat :=
  Nat.add ec55528_3449_1_482 ec55528_3449_1_489

@[reducible] noncomputable def ec55528_3449_1_596 :
    Nat :=
  Nat.add ec55528_3449_1_408 ec55528_3449_1_512

@[reducible] noncomputable def ec55528_3449_1_597 :
    Nat :=
  Nat.add ec55528_3449_1_485 ec55528_3449_1_495

@[reducible] noncomputable def ec55528_3449_1_598 :
    Nat :=
  Nat.add ec55528_3449_1_496 ec55528_3449_1_483

@[reducible] noncomputable def ec55528_3449_1_599 :
    Nat :=
  Nat.add ec55528_3449_1_493 ec55528_3449_1_499

@[reducible] noncomputable def ec55528_3449_1_600 :
    Nat :=
  ec55528_3449_1_11 ec55528_3449_1_598

@[reducible] noncomputable def ec55528_3449_1_601 :
    Nat :=
  ec55528_3449_1_8 ec55528_3449_1_597

@[reducible] noncomputable def ec55528_3449_1_602 :
    Nat :=
  ec55528_3449_1_15 ec55528_3449_1_596

@[reducible] noncomputable def ec55528_3449_1_603 :
    Nat :=
  Nat.add ec55528_3449_1_417 ec55528_3449_1_523

@[reducible] noncomputable def ec55528_3449_1_604 :
    Nat :=
  Nat.add ec55528_3449_1_419 ec55528_3449_1_518

@[reducible] noncomputable def ec55528_3449_1_605 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_599

@[reducible] noncomputable def ec55528_3449_1_606 :
    Nat :=
  ec55528_3449_1_27 ec55528_3449_1_604

@[reducible] noncomputable def ec55528_3449_1_607 :
    Nat :=
  ec55528_3449_1_20 ec55528_3449_1_603

@[reducible] noncomputable def ec55528_3449_1_608 :
    Nat :=
  Nat.add ec55528_3449_1_426 ec55528_3449_1_527

@[reducible] noncomputable def ec55528_3449_1_609 :
    Nat :=
  Nat.add ec55528_3449_1_442 ec55528_3449_1_517

@[reducible] noncomputable def ec55528_3449_1_610 :
    Nat :=
  Nat.add ec55528_3449_1_333 ec55528_3449_1_548

@[reducible] noncomputable def ec55528_3449_1_611 :
    Nat :=
  Nat.add ec55528_3449_1_444 ec55528_3449_1_525

@[reducible] noncomputable def ec55528_3449_1_612 :
    Nat :=
  Nat.add ec55528_3449_1_503 ec55528_3449_1_507

@[reducible] noncomputable def ec55528_3449_1_613 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1724)) ec55528_3449_1_608

@[reducible] noncomputable def ec55528_3449_1_614 :
    Nat :=
  Nat.add ec55528_3449_1_331 ec55528_3449_1_554

@[reducible] noncomputable def ec55528_3449_1_615 :
    Nat :=
  ec55528_3449_1_27 ec55528_3449_1_610

@[reducible] noncomputable def ec55528_3449_1_616 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_612

@[reducible] noncomputable def ec55528_3449_1_617 :
    Nat :=
  ec55528_3449_1_15 ec55528_3449_1_614

@[reducible] noncomputable def ec55528_3449_1_618 :
    Nat :=
  Nat.add ec55528_3449_1_563 ec55528_3449_1_350

@[reducible] noncomputable def ec55528_3449_1_619 :
    Nat :=
  Nat.add ec55528_3449_1_571 ec55528_3449_1_352

@[reducible] noncomputable def ec55528_3449_1_620 :
    Nat :=
  Nat.add ec55528_3449_1_455 ec55528_3449_1_540

@[reducible] noncomputable def ec55528_3449_1_621 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2097151)) ec55528_3449_1_620

@[reducible] noncomputable def ec55528_3449_1_622 :
    Nat :=
  Nat.add ec55528_3449_1_469 ec55528_3449_1_543

@[reducible] noncomputable def ec55528_3449_1_623 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 137438953471)) ec55528_3449_1_622

@[reducible] noncomputable def ec55528_3449_1_624 :
    Nat :=
  Nat.add ec55528_3449_1_583 ec55528_3449_1_371

@[reducible] noncomputable def ec55528_3449_1_625 :
    Nat :=
  Nat.add ec55528_3449_1_456 ec55528_3449_1_559

@[reducible] noncomputable def ec55528_3449_1_626 :
    Nat :=
  ec55528_3449_1_11 ec55528_3449_1_625

@[reducible] noncomputable def ec55528_3449_1_627 :
    Nat :=
  Nat.add ec55528_3449_1_508 ec55528_3449_1_542

@[reducible] noncomputable def ec55528_3449_1_628 :
    Nat :=
  Nat.add ec55528_3449_1_584 ec55528_3449_1_434

@[reducible] noncomputable def ec55528_3449_1_630 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_627

@[reducible] noncomputable def ec55528_3449_1_631 :
    Nat :=
  ec55528_3449_1_8 ec55528_3449_1_628

@[reducible] noncomputable def ec55528_3449_1_632 :
    Nat :=
  Nat.add ec55528_3449_1_506 ec55528_3449_1_551

@[reducible] noncomputable def ec55528_3449_1_633 :
    Nat :=
  Nat.add ec55528_3449_1_561 ec55528_3449_1_498

@[reducible] noncomputable def ec55528_3449_1_634 :
    Nat :=
  Nat.add ec55528_3449_1_504 ec55528_3449_1_552

@[reducible] noncomputable def ec55528_3449_1_635 :
    Nat :=
  Nat.add ec55528_3449_1_557 ec55528_3449_1_502

@[reducible] noncomputable def ec55528_3449_1_636 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 302365697638399)) ec55528_3449_1_632

@[reducible] noncomputable def ec55528_3449_1_637 :
    Nat :=
  ec55528_3449_1_15 ec55528_3449_1_633

@[reducible] noncomputable def ec55528_3449_1_638 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6871947673599)) ec55528_3449_1_634

@[reducible] noncomputable def ec55528_3449_1_639 :
    Nat :=
  ec55528_3449_1_27 ec55528_3449_1_635

@[reducible] noncomputable def ec55528_3449_1_640 :
    Nat :=
  Nat.add ec55528_3449_1_500 ec55528_3449_1_569

@[reducible] noncomputable def ec55528_3449_1_641 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_640

@[reducible] noncomputable def ec55528_3449_1_642 :
    Nat :=
  Nat.add ec55528_3449_1_514 ec55528_3449_1_556

@[reducible] noncomputable def ec55528_3449_1_643 :
    Nat :=
  Nat.add ec55528_3449_1_476 ec55528_3449_1_595

@[reducible] noncomputable def ec55528_3449_1_644 :
    Nat :=
  ec55528_3449_1_23 ec55528_3449_1_643

@[reducible] noncomputable def ec55528_3449_1_645 :
    Nat :=
  Nat.add ec55528_3449_1_532 ec55528_3449_1_572

@[reducible] noncomputable def ec55528_3449_1_646 :
    Nat :=
  Nat.add ec55528_3449_1_539 ec55528_3449_1_555

@[reducible] noncomputable def ec55528_3449_1_647 :
    Nat :=
  Nat.add ec55528_3449_1_575 ec55528_3449_1_533

@[reducible] noncomputable def ec55528_3449_1_648 :
    Nat :=
  Nat.add ec55528_3449_1_541 ec55528_3449_1_566

@[reducible] noncomputable def ec55528_3449_1_649 :
    Nat :=
  Nat.add ec55528_3449_1_536 ec55528_3449_1_581

@[reducible] noncomputable def ec55528_3449_1_650 :
    Nat :=
  Nat.add ec55528_3449_1_530 ec55528_3449_1_609

@[reducible] noncomputable def ec55528_3449_1_651 :
    Nat :=
  Nat.add ec55528_3449_1_616 ec55528_3449_1_535

@[reducible] noncomputable def ec55528_3449_1_652 :
    Nat :=
  Nat.add ec55528_3449_1_617 ec55528_3449_1_531

@[reducible] noncomputable def ec55528_3449_1_653 :
    Nat :=
  Nat.add ec55528_3449_1_562 ec55528_3449_1_602

@[reducible] noncomputable def ec55528_3449_1_654 :
    Nat :=
  Nat.add ec55528_3449_1_600 ec55528_3449_1_567

@[reducible] noncomputable def ec55528_3449_1_655 :
    Nat :=
  Nat.add ec55528_3449_1_586 ec55528_3449_1_605

@[reducible] noncomputable def ec55528_3449_1_656 :
    Nat :=
  Nat.add ec55528_3449_1_592 ec55528_3449_1_601

@[reducible] noncomputable def ec55528_3449_1_657 :
    Nat :=
  Nat.add ec55528_3449_1_547 ec55528_3449_1_621

@[reducible] noncomputable def ec55528_3449_1_658 :
    Nat :=
  Nat.add ec55528_3449_1_618 ec55528_3449_1_593

@[reducible] noncomputable def ec55528_3449_1_659 :
    Nat :=
  Nat.add ec55528_3449_1_606 ec55528_3449_1_613

@[reducible] noncomputable def ec55528_3449_1_660 :
    Nat :=
  Nat.add ec55528_3449_1_619 ec55528_3449_1_594

@[reducible] noncomputable def ec55528_3449_1_661 :
    Nat :=
  Nat.add ec55528_3449_1_641 ec55528_3449_1_546

@[reducible] noncomputable def ec55528_3449_1_662 :
    Nat :=
  Nat.add ec55528_3449_1_574 ec55528_3449_1_631

@[reducible] noncomputable def ec55528_3449_1_663 :
    Nat :=
  Nat.add ec55528_3449_1_626 ec55528_3449_1_591

@[reducible] noncomputable def ec55528_3449_1_664 :
    Nat :=
  Nat.add ec55528_3449_1_607 ec55528_3449_1_637

@[reducible] noncomputable def ec55528_3449_1_665 :
    Nat :=
  Nat.add ec55528_3449_1_529 ec55528_3449_1_657

@[reducible] noncomputable def ec55528_3449_1_666 :
    Nat :=
  Nat.add ec55528_3449_1_615 ec55528_3449_1_649

@[reducible] noncomputable def ec55528_3449_1_667 :
    Nat :=
  Nat.add ec55528_3449_1_623 ec55528_3449_1_644

@[reducible] noncomputable def ec55528_3449_1_668 :
    Nat :=
  Nat.add ec55528_3449_1_639 ec55528_3449_1_636

@[reducible] noncomputable def ec55528_3449_1_669 :
    Nat :=
  Nat.add ec55528_3449_1_624 ec55528_3449_1_647

@[reducible] noncomputable def ec55528_3449_1_670 :
    Nat :=
  Nat.add ec55528_3449_1_611 ec55528_3449_1_650

@[reducible] noncomputable def ec55528_3449_1_671 :
    Nat :=
  Nat.add ec55528_3449_1_579 ec55528_3449_1_655

@[reducible] noncomputable def ec55528_3449_1_672 :
    Nat :=
  Nat.add ec55528_3449_1_582 ec55528_3449_1_663

@[reducible] noncomputable def ec55528_3449_1_673 :
    Nat :=
  Nat.add ec55528_3449_1_638 ec55528_3449_1_652

@[reducible] noncomputable def ec55528_3449_1_674 :
    Nat :=
  Nat.add ec55528_3449_1_630 ec55528_3449_1_661

@[reducible] noncomputable def ec55528_3449_1_675 :
    Nat :=
  Nat.add ec55528_3449_1_646 ec55528_3449_1_662

@[reducible] noncomputable def ec55528_3449_1_676 :
    Nat :=
  Nat.add ec55528_3449_1_656 ec55528_3449_1_653

@[reducible] noncomputable def ec55528_3449_1_677 :
    Nat :=
  Nat.add ec55528_3449_1_654 ec55528_3449_1_659

@[reducible] noncomputable def ec55528_3449_1_678 :
    Nat :=
  Nat.add ec55528_3449_1_645 ec55528_3449_1_671

@[reducible] noncomputable def ec55528_3449_1_679 :
    Nat :=
  Nat.add ec55528_3449_1_651 ec55528_3449_1_665

@[reducible] noncomputable def ec55528_3449_1_680 :
    Nat :=
  Nat.add ec55528_3449_1_648 ec55528_3449_1_672

@[reducible] noncomputable def ec55528_3449_1_681 :
    Nat :=
  Nat.add ec55528_3449_1_668 ec55528_3449_1_666

@[reducible] noncomputable def ec55528_3449_1_682 :
    Nat :=
  Nat.add ec55528_3449_1_664 ec55528_3449_1_673

@[reducible] noncomputable def ec55528_3449_1_683 :
    Nat :=
  Nat.add ec55528_3449_1_658 ec55528_3449_1_675

@[reducible] noncomputable def ec55528_3449_1_684 :
    Nat :=
  Nat.add ec55528_3449_1_667 ec55528_3449_1_674

@[reducible] noncomputable def ec55528_3449_1_685 :
    Nat :=
  Nat.add ec55528_3449_1_660 ec55528_3449_1_680

@[reducible] noncomputable def ec55528_3449_1_686 :
    Nat :=
  Nat.add ec55528_3449_1_669 ec55528_3449_1_678

@[reducible] noncomputable def ec55528_3449_1_688 :
    Nat :=
  Nat.add ec55528_3449_1_676 ec55528_3449_1_682

@[reducible] noncomputable def ec55528_3449_1_689 :
    Nat :=
  Nat.add ec55528_3449_1_677 ec55528_3449_1_681

@[reducible] noncomputable def ec55528_3449_1_690 :
    Nat :=
  Nat.add ec55528_3449_1_679 ec55528_3449_1_684

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Bits_Result
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low signals shared by the jobs

This is the bit decomposition, padding tensor extension and preparation of low
signals (including price and budget), as in the ERH manuscript. See also
`Statement`, `Expansion`, `Chunks` in this directory.

Our variant begins with the entries **already** localized; it is the seed
provider who has split at sector walls. Thus we arrange the wall here as a
pure overlap bound: regardless of momentum, at most two entries can have
small support in that direction.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open NumberField Filter OAI.NumberTheory.Transcendence.Tensor Primes
open scoped Classical

namespace Bits.Build

/-! ### Angular budget -/

@[reducible] noncomputable def ec8799_2327_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_13 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec8799_2327_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_9

@[reducible] noncomputable def ec8799_2327_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec8799_2327_1_0

@[reducible] noncomputable def ec8799_2327_1_21 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec8799_2327_1_23 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec8799_2327_1_24 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec8799_2327_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec8799_2327_1_4

@[reducible] noncomputable def ec8799_2327_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec8799_2327_1_3

@[reducible] noncomputable def ec8799_2327_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_28

@[reducible] noncomputable def ec8799_2327_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_28

@[reducible] noncomputable def ec8799_2327_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_26

@[reducible] noncomputable def ec8799_2327_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_20

@[reducible] noncomputable def ec8799_2327_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_20

@[reducible] noncomputable def ec8799_2327_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_26

@[reducible] noncomputable def ec8799_2327_1_39 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_24 p)

@[reducible] noncomputable def ec8799_2327_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_19

@[reducible] noncomputable def ec8799_2327_1_41 :
    Nat :=
  ec8799_2327_1_33 (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_42 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_23 p)

@[reducible] noncomputable def ec8799_2327_1_43 :
    Nat :=
  ec8799_2327_1_35 (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_45 :
    Nat :=
  ec8799_2327_1_37 (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_46 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_21 p)

@[reducible] noncomputable def ec8799_2327_1_47 :
    Nat :=
  ec8799_2327_1_34 (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_48 :
    Nat :=
  ec8799_2327_1_32 (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_52 :
    Nat :=
  ec8799_2327_1_37 ec8799_2327_1_4

@[reducible] noncomputable def ec8799_2327_1_53 :
    Nat :=
  Nat.mul (nat_lit 1000) ec8799_2327_1_45

@[reducible] noncomputable def ec8799_2327_1_54 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec8799_2327_1_41

@[reducible] noncomputable def ec8799_2327_1_55 :
    Nat :=
  ec8799_2327_1_36 ec8799_2327_1_0

@[reducible] noncomputable def ec8799_2327_1_56 :
    Nat :=
  ec8799_2327_1_35 ec8799_2327_1_0

@[reducible] noncomputable def ec8799_2327_1_57 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_2327_1_48

@[reducible] noncomputable def ec8799_2327_1_58 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) (nat_lit 1) ec8799_2327_1_16 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 145990096))

@[reducible] noncomputable def ec8799_2327_1_59 :
    Nat :=
  ec8799_2327_1_34 ec8799_2327_1_4

@[reducible] noncomputable def ec8799_2327_1_60 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_2327_1_47

@[reducible] noncomputable def ec8799_2327_1_61 :
    Nat :=
  Nat.mul (nat_lit 2) ec8799_2327_1_43

@[reducible] noncomputable def ec8799_2327_1_62 :
    Nat :=
  ec8799_2327_1_32 ec8799_2327_1_3

@[reducible] noncomputable def ec8799_2327_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_40

@[reducible] noncomputable def ec8799_2327_1_64 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec8799_2327_1_24 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec8799_2327_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_63

@[reducible] noncomputable def ec8799_2327_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec8799_2327_1_38 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec8799_2327_1_70 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_2327_1_56

@[reducible] noncomputable def ec8799_2327_1_71 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec8799_2327_1_57

@[reducible] noncomputable def ec8799_2327_1_72 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec8799_2327_1_60

@[reducible] noncomputable def ec8799_2327_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_67

@[reducible] noncomputable def ec8799_2327_1_75 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_44 (ec8799_2327_1_23 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec8799_2327_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_74

@[reducible] noncomputable def ec8799_2327_1_79 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_75 p)

@[reducible] noncomputable def ec8799_2327_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_76

@[reducible] noncomputable def ec8799_2327_1_81 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec8799_2327_1_22

@[reducible] noncomputable def ec8799_2327_1_82 :
    Nat :=
  Nat.add ec8799_2327_1_53 ec8799_2327_1_59

@[reducible] noncomputable def ec8799_2327_1_83 :
    Nat :=
  Nat.add ec8799_2327_1_55 ec8799_2327_1_61

@[reducible] noncomputable def ec8799_2327_1_85 :
    Nat :=
  Nat.add ec8799_2327_1_54 ec8799_2327_1_62

@[reducible] noncomputable def ec8799_2327_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_80

@[reducible] noncomputable def ec8799_2327_1_88 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_9 ec8799_2327_1_38 ec8799_2327_1_58

@[reducible] noncomputable def ec8799_2327_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_87

@[reducible] noncomputable def ec8799_2327_1_91 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_73 (ec8799_2327_1_21 p) ec8799_2327_1_22

@[reducible] noncomputable def ec8799_2327_1_92 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_5 (ec8799_2327_1_81 p)

@[reducible] noncomputable def ec8799_2327_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_89

@[reducible] noncomputable def ec8799_2327_1_94 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_92 p)

@[reducible] noncomputable def ec8799_2327_1_95 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec8799_2327_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec8799_2327_1_3 ec8799_2327_1_51 ec8799_2327_1_68

@[reducible] noncomputable def ec8799_2327_1_96 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_91 p)

@[reducible] noncomputable def ec8799_2327_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_93

@[reducible] noncomputable def ec8799_2327_1_100 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_73 (ec8799_2327_1_75 p)

@[reducible] noncomputable def ec8799_2327_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_99

@[reducible] noncomputable def ec8799_2327_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_101

@[reducible] noncomputable def ec8799_2327_1_106 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_100 p ec8799_2327_1_25

@[reducible] noncomputable def ec8799_2327_1_107 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_2327_1_28 ec8799_2327_1_95

@[reducible] noncomputable def ec8799_2327_1_108 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_44 ec8799_2327_1_86 (ec8799_2327_1_24 p)

@[reducible] noncomputable def ec8799_2327_1_109 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_100 p ec8799_2327_1_18

@[reducible] noncomputable def ec8799_2327_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_102

@[reducible] noncomputable def ec8799_2327_1_112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_19 ec8799_2327_1_14 ec8799_2327_1_88

@[reducible] noncomputable def ec8799_2327_1_113 :
    Nat :=
  Nat.add ec8799_2327_1_72 ec8799_2327_1_82

@[reducible] noncomputable def ec8799_2327_1_114 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_108 p)

@[reducible] noncomputable def ec8799_2327_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_111

@[reducible] noncomputable def ec8799_2327_1_116 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_106 p)

@[reducible] noncomputable def ec8799_2327_1_117 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_109 p)

@[reducible] noncomputable def ec8799_2327_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_115

@[reducible] noncomputable def ec8799_2327_1_119 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) (ec8799_2327_1_109 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec8799_2327_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_118

@[reducible] noncomputable def ec8799_2327_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_120

@[reducible] noncomputable def ec8799_2327_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_121

@[reducible] noncomputable def ec8799_2327_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2327_1_122

@[reducible] noncomputable def ec8799_2327_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2327_1_122

@[reducible] noncomputable def ec8799_2327_1_125 :
    Nat :=
  ec8799_2327_1_123 (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_126 :
    Nat :=
  ec8799_2327_1_124 (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_127 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_9

@[reducible] noncomputable def ec8799_2327_1_128 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_9

@[reducible] noncomputable def ec8799_2327_1_129 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec8799_2327_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec8799_2327_1_4 (ec8799_2327_1_108 p) (ec8799_2327_1_64 p)

@[reducible] noncomputable def ec8799_2327_1_130 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_19

@[reducible] noncomputable def ec8799_2327_1_131 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_19

@[reducible] noncomputable def ec8799_2327_1_132 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_2327_1_127

@[reducible] noncomputable def ec8799_2327_1_133 :
    Nat :=
  Nat.mul (nat_lit 3) ec8799_2327_1_130

@[reducible] noncomputable def ec8799_2327_1_134 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_2327_1_130

@[reducible] noncomputable def ec8799_2327_1_135 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_40

@[reducible] noncomputable def ec8799_2327_1_136 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_40

@[reducible] noncomputable def ec8799_2327_1_137 :
    Nat :=
  Nat.mul (nat_lit 256) ec8799_2327_1_131

@[reducible] noncomputable def ec8799_2327_1_138 :
    Nat :=
  ec8799_2327_1_1 ec8799_2327_1_132

@[reducible] noncomputable def ec8799_2327_1_139 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_63

@[reducible] noncomputable def ec8799_2327_1_140 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_63

@[reducible] noncomputable def ec8799_2327_1_141 :
    Nat :=
  Nat.mul (nat_lit 594) ec8799_2327_1_135

@[reducible] noncomputable def ec8799_2327_1_145 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec8799_2327_1_26 (ec8799_2327_1_129 p)

@[reducible] noncomputable def ec8799_2327_1_146 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_67

@[reducible] noncomputable def ec8799_2327_1_147 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_67

@[reducible] noncomputable def ec8799_2327_1_150 :
    Nat :=
  Nat.mul (nat_lit 40) ec8799_2327_1_147

@[reducible] noncomputable def ec8799_2327_1_151 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_74

@[reducible] noncomputable def ec8799_2327_1_152 :
    Nat :=
  Nat.mul (nat_lit 60) ec8799_2327_1_146

@[reducible] noncomputable def ec8799_2327_1_153 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_74

@[reducible] noncomputable def ec8799_2327_1_155 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2327_1_44 ec8799_2327_1_84 (ec8799_2327_1_109 p)

@[reducible] noncomputable def ec8799_2327_1_156 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_76

@[reducible] noncomputable def ec8799_2327_1_157 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_76

@[reducible] noncomputable def ec8799_2327_1_158 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_80

@[reducible] noncomputable def ec8799_2327_1_159 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_80

@[reducible] noncomputable def ec8799_2327_1_160 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2327_1_155 p)

@[reducible] noncomputable def ec8799_2327_1_161 :
    Nat :=
  Nat.mul (nat_lit 500) ec8799_2327_1_157

@[reducible] noncomputable def ec8799_2327_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_40 ec8799_2327_1_90 ec8799_2327_1_112

@[reducible] noncomputable def ec8799_2327_1_163 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_87

@[reducible] noncomputable def ec8799_2327_1_164 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_87

@[reducible] noncomputable def ec8799_2327_1_166 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_89

@[reducible] noncomputable def ec8799_2327_1_167 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_89

@[reducible] noncomputable def ec8799_2327_1_168 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_93

@[reducible] noncomputable def ec8799_2327_1_169 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_93

@[reducible] noncomputable def ec8799_2327_1_170 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_99

@[reducible] noncomputable def ec8799_2327_1_171 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_99

@[reducible] noncomputable def ec8799_2327_1_172 :
    Nat → Nat :=
  Nat.add ec8799_2327_1_170

@[reducible] noncomputable def ec8799_2327_1_173 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_101

@[reducible] noncomputable def ec8799_2327_1_174 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_101

@[reducible] noncomputable def ec8799_2327_1_175 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_102

@[reducible] noncomputable def ec8799_2327_1_176 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_102

@[reducible] noncomputable def ec8799_2327_1_177 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_111

@[reducible] noncomputable def ec8799_2327_1_178 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_111

@[reducible] noncomputable def ec8799_2327_1_179 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_115

@[reducible] noncomputable def ec8799_2327_1_180 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_115

@[reducible] noncomputable def ec8799_2327_1_181 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_118

@[reducible] noncomputable def ec8799_2327_1_182 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_118

@[reducible] noncomputable def ec8799_2327_1_183 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_120

@[reducible] noncomputable def ec8799_2327_1_184 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_120

@[reducible] noncomputable def ec8799_2327_1_185 :
    Nat :=
  ec8799_2327_1_123 ec8799_2327_1_121

@[reducible] noncomputable def ec8799_2327_1_186 :
    Nat :=
  Nat.mul (nat_lit 3) ec8799_2327_1_184

@[reducible] noncomputable def ec8799_2327_1_187 :
    Nat :=
  ec8799_2327_1_124 ec8799_2327_1_121

@[reducible] noncomputable def ec8799_2327_1_188 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_2327_1_184

@[reducible] noncomputable def ec8799_2327_1_191 :
    Nat :=
  Nat.add ec8799_2327_1_133 ec8799_2327_1_125

@[reducible] noncomputable def ec8799_2327_1_192 :
    Nat :=
  Nat.add ec8799_2327_1_128 ec8799_2327_1_136

@[reducible] noncomputable def ec8799_2327_1_193 :
    Nat :=
  ec8799_2327_1_2 ec8799_2327_1_191

@[reducible] noncomputable def ec8799_2327_1_194 :
    Nat :=
  ec8799_2327_1_1 ec8799_2327_1_192

@[reducible] noncomputable def ec8799_2327_1_195 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec8799_2327_1_0) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec8799_2327_1_0 (ec8799_2327_1_155 p) (ec8799_2327_1_119 p)

@[reducible] noncomputable def ec8799_2327_1_196 :
    Nat :=
  Nat.add ec8799_2327_1_141 ec8799_2327_1_137

@[reducible] noncomputable def ec8799_2327_1_197 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15044)) ec8799_2327_1_196

@[reducible] noncomputable def ec8799_2327_1_201 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_63) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_63 (ec8799_2327_1_116 p) ec8799_2327_1_162

@[reducible] noncomputable def ec8799_2327_1_202 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec8799_2327_1_20 (ec8799_2327_1_195 p)

@[reducible] noncomputable def ec8799_2327_1_203 :
    Nat :=
  Nat.add ec8799_2327_1_152 ec8799_2327_1_139

@[reducible] noncomputable def ec8799_2327_1_204 :
    Nat :=
  ec8799_2327_1_6 ec8799_2327_1_203

@[reducible] noncomputable def ec8799_2327_1_205 :
    Nat :=
  Nat.add ec8799_2327_1_161 ec8799_2327_1_153

@[reducible] noncomputable def ec8799_2327_1_206 :
    Nat :=
  ec8799_2327_1_2 ec8799_2327_1_205

@[reducible] noncomputable def ec8799_2327_1_207 :
    Nat :=
  Nat.add ec8799_2327_1_167 ec8799_2327_1_150

@[reducible] noncomputable def ec8799_2327_1_208 :
    Nat :=
  Nat.add ec8799_2327_1_159 ec8799_2327_1_164

@[reducible] noncomputable def ec8799_2327_1_209 :
    Nat :=
  ec8799_2327_1_6 ec8799_2327_1_207

@[reducible] noncomputable def ec8799_2327_1_210 :
    Nat :=
  Nat.add ec8799_2327_1_186 ec8799_2327_1_126

@[reducible] noncomputable def ec8799_2327_1_211 :
    Nat :=
  Nat.add ec8799_2327_1_151 ec8799_2327_1_174

@[reducible] noncomputable def ec8799_2327_1_212 :
    Nat :=
  ec8799_2327_1_172 ec8799_2327_1_156

@[reducible] noncomputable def ec8799_2327_1_213 :
    Nat :=
  Nat.add ec8799_2327_1_140 ec8799_2327_1_178

@[reducible] noncomputable def ec8799_2327_1_214 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec8799_2327_1_212

@[reducible] noncomputable def ec8799_2327_1_215 :
    Nat :=
  ec8799_2327_1_6 ec8799_2327_1_213

@[reducible] noncomputable def ec8799_2327_1_216 :
    Nat :=
  ec8799_2327_1_2 ec8799_2327_1_211

@[reducible] noncomputable def ec8799_2327_1_217 :
    Nat :=
  Nat.add ec8799_2327_1_173 ec8799_2327_1_158

@[reducible] noncomputable def ec8799_2327_1_218 :
    Nat :=
  Nat.add ec8799_2327_1_135 ec8799_2327_1_183

@[reducible] noncomputable def ec8799_2327_1_219 :
    Nat :=
  Nat.add ec8799_2327_1_134 ec8799_2327_1_185

@[reducible] noncomputable def ec8799_2327_1_220 :
    Nat :=
  ec8799_2327_1_2 ec8799_2327_1_217

@[reducible] noncomputable def ec8799_2327_1_221 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3851455)) ec8799_2327_1_218

@[reducible] noncomputable def ec8799_2327_1_222 :
    Nat :=
  Nat.add ec8799_2327_1_175 ec8799_2327_1_163

@[reducible] noncomputable def ec8799_2327_1_223 :
    Nat :=
  Nat.add ec8799_2327_1_169 ec8799_2327_1_171

@[reducible] noncomputable def ec8799_2327_1_224 :
    Nat :=
  ec8799_2327_1_8 ec8799_2327_1_219

@[reducible] noncomputable def ec8799_2327_1_225 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_67 (ec8799_2327_1_79 p) (ec8799_2327_1_201 p)

@[reducible] noncomputable def ec8799_2327_1_226 :
    Nat :=
  ec8799_2327_1_8 ec8799_2327_1_223

@[reducible] noncomputable def ec8799_2327_1_227 :
    Nat :=
  ec8799_2327_1_2 ec8799_2327_1_222

@[reducible] noncomputable def ec8799_2327_1_228 :
    Nat :=
  Nat.add ec8799_2327_1_179 ec8799_2327_1_168

@[reducible] noncomputable def ec8799_2327_1_229 :
    Nat :=
  Nat.add ec8799_2327_1_166 ec8799_2327_1_183

@[reducible] noncomputable def ec8799_2327_1_230 :
    Nat :=
  ec8799_2327_1_8 ec8799_2327_1_228

@[reducible] noncomputable def ec8799_2327_1_231 :
    Nat :=
  ec8799_2327_1_172 ec8799_2327_1_181

@[reducible] noncomputable def ec8799_2327_1_234 :
    Nat :=
  Nat.add ec8799_2327_1_188 ec8799_2327_1_187

@[reducible] noncomputable def ec8799_2327_1_235 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_74) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_74 (ec8799_2327_1_96 p) (ec8799_2327_1_225 p)

@[reducible] noncomputable def ec8799_2327_1_236 :
    Nat :=
  Nat.add ec8799_2327_1_208 ec8799_2327_1_147

@[reducible] noncomputable def ec8799_2327_1_237 :
    Nat :=
  ec8799_2327_1_2 ec8799_2327_1_236

@[reducible] noncomputable def ec8799_2327_1_238 :
    Nat :=
  Nat.add ec8799_2327_1_215 ec8799_2327_1_138

@[reducible] noncomputable def ec8799_2327_1_239 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_76 (ec8799_2327_1_46 p) (ec8799_2327_1_235 p)

@[reducible] noncomputable def ec8799_2327_1_240 :
    Nat :=
  Nat.add ec8799_2327_1_210 ec8799_2327_1_182

@[reducible] noncomputable def ec8799_2327_1_241 :
    Nat :=
  ec8799_2327_1_2 ec8799_2327_1_240

@[reducible] noncomputable def ec8799_2327_1_243 :
    Nat :=
  Nat.add ec8799_2327_1_177 ec8799_2327_1_229

@[reducible] noncomputable def ec8799_2327_1_244 :
    Nat :=
  Nat.add ec8799_2327_1_231 ec8799_2327_1_176

@[reducible] noncomputable def ec8799_2327_1_245 :
    Nat :=
  ec8799_2327_1_6 ec8799_2327_1_243

@[reducible] noncomputable def ec8799_2327_1_246 :
    Nat :=
  ec8799_2327_1_2 ec8799_2327_1_244

@[reducible] noncomputable def ec8799_2327_1_247 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_80) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_80 (ec8799_2327_1_42 p) (ec8799_2327_1_239 p)

@[reducible] noncomputable def ec8799_2327_1_248 :
    Nat :=
  Nat.add ec8799_2327_1_234 ec8799_2327_1_180

@[reducible] noncomputable def ec8799_2327_1_249 :
    Nat :=
  Nat.add ec8799_2327_1_216 ec8799_2327_1_204

@[reducible] noncomputable def ec8799_2327_1_250 :
    Nat :=
  Nat.add ec8799_2327_1_206 ec8799_2327_1_209

@[reducible] noncomputable def ec8799_2327_1_251 :
    Nat :=
  Nat.add ec8799_2327_1_197 ec8799_2327_1_226

@[reducible] noncomputable def ec8799_2327_1_252 :
    Nat :=
  ec8799_2327_1_8 ec8799_2327_1_248

@[reducible] noncomputable def ec8799_2327_1_253 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_87) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_87 (ec8799_2327_1_13 p) (ec8799_2327_1_247 p)

@[reducible] noncomputable def ec8799_2327_1_254 :
    Nat :=
  Nat.add ec8799_2327_1_221 ec8799_2327_1_224

@[reducible] noncomputable def ec8799_2327_1_255 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_89) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_89 (ec8799_2327_1_117 p) (ec8799_2327_1_253 p)

@[reducible] noncomputable def ec8799_2327_1_257 :
    Nat :=
  Nat.add ec8799_2327_1_237 ec8799_2327_1_220

@[reducible] noncomputable def ec8799_2327_1_258 :
    Nat :=
  Nat.add ec8799_2327_1_194 ec8799_2327_1_249

@[reducible] noncomputable def ec8799_2327_1_259 :
    Nat :=
  Nat.add ec8799_2327_1_193 ec8799_2327_1_251

@[reducible] noncomputable def ec8799_2327_1_260 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_93) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_93 ec8799_2327_1_65 (ec8799_2327_1_255 p)

@[reducible] noncomputable def ec8799_2327_1_261 :
    Nat :=
  Nat.add ec8799_2327_1_227 ec8799_2327_1_246

@[reducible] noncomputable def ec8799_2327_1_262 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_99) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_99 (ec8799_2327_1_39 p) (ec8799_2327_1_260 p)

@[reducible] noncomputable def ec8799_2327_1_263 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_101 (ec8799_2327_1_94 p) (ec8799_2327_1_262 p)

@[reducible] noncomputable def ec8799_2327_1_264 :
    Nat :=
  Nat.add ec8799_2327_1_252 ec8799_2327_1_241

@[reducible] noncomputable def ec8799_2327_1_265 :
    Nat :=
  Nat.add ec8799_2327_1_214 ec8799_2327_1_261

@[reducible] noncomputable def ec8799_2327_1_266 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_102) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_102 (ec8799_2327_1_114 p) (ec8799_2327_1_263 p)

@[reducible] noncomputable def ec8799_2327_1_267 :
    Nat :=
  Nat.add ec8799_2327_1_238 ec8799_2327_1_258

@[reducible] noncomputable def ec8799_2327_1_268 :
    Nat :=
  Nat.add ec8799_2327_1_245 ec8799_2327_1_257

@[reducible] noncomputable def ec8799_2327_1_269 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_111) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_111 (ec8799_2327_1_160 p) (ec8799_2327_1_266 p)

@[reducible] noncomputable def ec8799_2327_1_270 :
    Nat :=
  Nat.add ec8799_2327_1_230 ec8799_2327_1_264

@[reducible] noncomputable def ec8799_2327_1_271 :
    Nat :=
  Nat.add ec8799_2327_1_254 ec8799_2327_1_259

@[reducible] noncomputable def ec8799_2327_1_273 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_115 ec8799_2327_1_15 (ec8799_2327_1_269 p)

@[reducible] noncomputable def ec8799_2327_1_274 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_118 ec8799_2327_1_17 (ec8799_2327_1_273 p)

@[reducible] noncomputable def ec8799_2327_1_275 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_120 ec8799_2327_1_12 (ec8799_2327_1_274 p)

@[reducible] noncomputable def ec8799_2327_1_276 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 145990096) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 145990096) ec8799_2327_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 145990096) ec8799_2327_1_121 ec8799_2327_1_11 (ec8799_2327_1_275 p)

@[reducible] noncomputable def ec8799_2327_1_279 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 145990096) ec8799_2327_1_122 (ec8799_2327_1_276 p)

@[reducible] noncomputable def ec8799_2327_1_291 :
    Nat :=
  Nat.add ec8799_2327_1_250 ec8799_2327_1_270

@[reducible] noncomputable def ec8799_2327_1_296 :
    Nat :=
  Nat.add ec8799_2327_1_265 ec8799_2327_1_268

@[reducible] noncomputable def ec8799_2327_1_297 :
    Nat :=
  Nat.add ec8799_2327_1_267 ec8799_2327_1_291

@[reducible] noncomputable def ec8799_2327_1_298 :
    Nat :=
  Nat.add ec8799_2327_1_271 ec8799_2327_1_296

@[reducible] noncomputable def ec8799_2954_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_25 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec8799_2954_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec8799_2954_1_4

@[reducible] noncomputable def ec8799_2954_1_28 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec8799_2954_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_15

@[reducible] noncomputable def ec8799_2954_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_0

@[reducible] noncomputable def ec8799_2954_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_12

@[reducible] noncomputable def ec8799_2954_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_10

@[reducible] noncomputable def ec8799_2954_1_34 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_13 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec8799_2954_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_2954_1_27

@[reducible] noncomputable def ec8799_2954_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_2954_1_27

@[reducible] noncomputable def ec8799_2954_1_45 :
    Nat :=
  ec8799_2954_1_40 (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_46 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_34 p)

@[reducible] noncomputable def ec8799_2954_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_29

@[reducible] noncomputable def ec8799_2954_1_48 :
    Nat :=
  ec8799_2954_1_38 (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_49 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_28 p)

@[reducible] noncomputable def ec8799_2954_1_50 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_25 p)

@[reducible] noncomputable def ec8799_2954_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_31

@[reducible] noncomputable def ec8799_2954_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_32

@[reducible] noncomputable def ec8799_2954_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_33

@[reducible] noncomputable def ec8799_2954_1_63 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2954_1_46 p)

@[reducible] noncomputable def ec8799_2954_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_53

@[reducible] noncomputable def ec8799_2954_1_65 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec8799_2954_1_48

@[reducible] noncomputable def ec8799_2954_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_54

@[reducible] noncomputable def ec8799_2954_1_68 :
    Nat :=
  ec8799_2954_1_40 ec8799_2954_1_4

@[reducible] noncomputable def ec8799_2954_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_55

@[reducible] noncomputable def ec8799_2954_1_70 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_2954_1_50 p)

@[reducible] noncomputable def ec8799_2954_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_47

@[reducible] noncomputable def ec8799_2954_1_72 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) (ec8799_2954_1_50 p)

@[reducible] noncomputable def ec8799_2954_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) (nat_lit 1) ec8799_2954_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14471344))

@[reducible] noncomputable def ec8799_2954_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_66

@[reducible] noncomputable def ec8799_2954_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_69

@[reducible] noncomputable def ec8799_2954_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) (nat_lit 1) ec8799_2954_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7410114576))

@[reducible] noncomputable def ec8799_2954_1_79 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) (nat_lit 1) ec8799_2954_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22355017756))

@[reducible] noncomputable def ec8799_2954_1_80 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec8799_2954_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec8799_2954_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_64

@[reducible] noncomputable def ec8799_2954_1_82 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) (nat_lit 1) ec8799_2954_1_39 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1475408))

@[reducible] noncomputable def ec8799_2954_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_71

@[reducible] noncomputable def ec8799_2954_1_87 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_56 (ec8799_2954_1_34 p)

@[reducible] noncomputable def ec8799_2954_1_88 :
    (X Bit : Type) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Prod X (Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) :=
  fun (X Bit : Type) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @Prod.mk X (Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) a j

@[reducible] noncomputable def ec8799_2954_1_92 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ L (ec8799_2954_1_88 X Bit p n j a)

@[reducible] noncomputable def ec8799_2954_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_81

@[reducible] noncomputable def ec8799_2954_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_76

@[reducible] noncomputable def ec8799_2954_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_77

@[reducible] noncomputable def ec8799_2954_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_84

@[reducible] noncomputable def ec8799_2954_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_96

@[reducible] noncomputable def ec8799_2954_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_95

@[reducible] noncomputable def ec8799_2954_1_101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_93

@[reducible] noncomputable def ec8799_2954_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_94

@[reducible] noncomputable def ec8799_2954_1_107 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_100

@[reducible] noncomputable def ec8799_2954_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_99

@[reducible] noncomputable def ec8799_2954_1_109 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_89 (ec8799_2954_1_25 p)

@[reducible] noncomputable def ec8799_2954_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_102

@[reducible] noncomputable def ec8799_2954_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_101

@[reducible] noncomputable def ec8799_2954_1_112 :
    Nat :=
  Nat.add ec8799_2954_1_65 ec8799_2954_1_68

@[reducible] noncomputable def ec8799_2954_1_113 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_110

@[reducible] noncomputable def ec8799_2954_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_107

@[reducible] noncomputable def ec8799_2954_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_108

@[reducible] noncomputable def ec8799_2954_1_117 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Low.h K ec_h2 ec_h3 Q E (ec8799_2954_1_92 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_118 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec8799_2954_1_24

@[reducible] noncomputable def ec8799_2954_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_111

@[reducible] noncomputable def ec8799_2954_1_121 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Low.s K ec_h2 ec_h3 Q E (ec8799_2954_1_92 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_123 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_117 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_126 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_114

@[reducible] noncomputable def ec8799_2954_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_120

@[reducible] noncomputable def ec8799_2954_1_128 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_113

@[reducible] noncomputable def ec8799_2954_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_115

@[reducible] noncomputable def ec8799_2954_1_130 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @Inv.inv Real Real.instInv (ec8799_2954_1_121 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_131 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_109 p ec8799_2954_1_24

@[reducible] noncomputable def ec8799_2954_1_132 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_13 (ec8799_2954_1_118 p)

@[reducible] noncomputable def ec8799_2954_1_133 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_109 p ec8799_2954_1_26

@[reducible] noncomputable def ec8799_2954_1_134 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_109 p ec8799_2954_1_23

@[reducible] noncomputable def ec8799_2954_1_136 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_128

@[reducible] noncomputable def ec8799_2954_1_137 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_127

@[reducible] noncomputable def ec8799_2954_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_129

@[reducible] noncomputable def ec8799_2954_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_126

@[reducible] noncomputable def ec8799_2954_1_144 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_130 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_145 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_134 p)

@[reducible] noncomputable def ec8799_2954_1_146 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_131 p)

@[reducible] noncomputable def ec8799_2954_1_148 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_2954_1_130 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_149 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_133 p)

@[reducible] noncomputable def ec8799_2954_1_150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_132 p)

@[reducible] noncomputable def ec8799_2954_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec8799_2954_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec8799_2954_1_4 ec8799_2954_1_61 ec8799_2954_1_80

@[reducible] noncomputable def ec8799_2954_1_152 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_137

@[reducible] noncomputable def ec8799_2954_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_136

@[reducible] noncomputable def ec8799_2954_1_154 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_141

@[reducible] noncomputable def ec8799_2954_1_155 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_138

@[reducible] noncomputable def ec8799_2954_1_156 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2954_1_39 (ec8799_2954_1_117 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_154

@[reducible] noncomputable def ec8799_2954_1_159 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_152

@[reducible] noncomputable def ec8799_2954_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_155

@[reducible] noncomputable def ec8799_2954_1_161 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_153

@[reducible] noncomputable def ec8799_2954_1_163 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_159

@[reducible] noncomputable def ec8799_2954_1_164 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ ec8799_2954_1_56 (ec8799_2954_1_130 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_165 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_158

@[reducible] noncomputable def ec8799_2954_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_160

@[reducible] noncomputable def ec8799_2954_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_161

@[reducible] noncomputable def ec8799_2954_1_170 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_2954_1_63 p (ec8799_2954_1_140 u)

@[reducible] noncomputable def ec8799_2954_1_171 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_2954_1_27 ec8799_2954_1_151

@[reducible] noncomputable def ec8799_2954_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_165

@[reducible] noncomputable def ec8799_2954_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_166

@[reducible] noncomputable def ec8799_2954_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_167

@[reducible] noncomputable def ec8799_2954_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_163

@[reducible] noncomputable def ec8799_2954_1_179 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @HAdd.hAdd Real Real Real (@instHAdd Real Real.instAdd) ec8799_2954_1_39 (ec8799_2954_1_117 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_180 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_63 p (ec8799_2954_1_149 p)

@[reducible] noncomputable def ec8799_2954_1_183 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_176

@[reducible] noncomputable def ec8799_2954_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_172

@[reducible] noncomputable def ec8799_2954_1_185 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_2954_1_87 p (ec8799_2954_1_124 u)

@[reducible] noncomputable def ec8799_2954_1_186 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_173

@[reducible] noncomputable def ec8799_2954_1_188 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_177

@[reducible] noncomputable def ec8799_2954_1_189 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_2954_1_87 p (ec8799_2954_1_133 p)

@[reducible] noncomputable def ec8799_2954_1_190 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_179 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_184

@[reducible] noncomputable def ec8799_2954_1_192 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_185 p u)

@[reducible] noncomputable def ec8799_2954_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_186

@[reducible] noncomputable def ec8799_2954_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_188

@[reducible] noncomputable def ec8799_2954_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_183

@[reducible] noncomputable def ec8799_2954_1_196 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ ec8799_2954_1_164 X Bit K E ec_h2 ec_h3 Q p n L j a ec8799_2954_1_39

@[reducible] noncomputable def ec8799_2954_1_197 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_189 p)

@[reducible] noncomputable def ec8799_2954_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_194

@[reducible] noncomputable def ec8799_2954_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_193

@[reducible] noncomputable def ec8799_2954_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_0) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_0 ec8799_2954_1_125 ec8799_2954_1_75

@[reducible] noncomputable def ec8799_2954_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_195

@[reducible] noncomputable def ec8799_2954_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_191

@[reducible] noncomputable def ec8799_2954_1_203 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_198

@[reducible] noncomputable def ec8799_2954_1_204 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ ec8799_2954_1_56 (ec8799_2954_1_179 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_205 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_202

@[reducible] noncomputable def ec8799_2954_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_199

@[reducible] noncomputable def ec8799_2954_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_201

@[reducible] noncomputable def ec8799_2954_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_207

@[reducible] noncomputable def ec8799_2954_1_212 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_205

@[reducible] noncomputable def ec8799_2954_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_206

@[reducible] noncomputable def ec8799_2954_1_221 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2954_1_197 p) (ec8799_2954_1_41 u)

@[reducible] noncomputable def ec8799_2954_1_223 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_215

@[reducible] noncomputable def ec8799_2954_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_210

@[reducible] noncomputable def ec8799_2954_1_230 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_224

@[reducible] noncomputable def ec8799_2954_1_231 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ ec8799_2954_1_204 X Bit K E ec_h2 ec_h3 Q p n L j a ec8799_2954_1_39

@[reducible] noncomputable def ec8799_2954_1_233 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_2954_1_56 (ec8799_2954_1_189 p) (ec8799_2954_1_21 u)

@[reducible] noncomputable def ec8799_2954_1_238 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_223

@[reducible] noncomputable def ec8799_2954_1_246 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_233 p u)

@[reducible] noncomputable def ec8799_2954_1_247 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_230

@[reducible] noncomputable def ec8799_2954_1_248 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_238

@[reducible] noncomputable def ec8799_2954_1_253 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_12) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_12 (ec8799_2954_1_179 X Bit K E ec_h2 ec_h3 Q p n L j a) ec8799_2954_1_78

@[reducible] noncomputable def ec8799_2954_1_254 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2954_1_144 X Bit K E ec_h2 ec_h3 Q p n L j a) ec8799_2954_1_135

@[reducible] noncomputable def ec8799_2954_1_256 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ ec8799_2954_1_164 X Bit K E ec_h2 ec_h3 Q p n L j a (ec8799_2954_1_117 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_316 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2954_1_190 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_144 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_320 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (ec8799_2954_1_179 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_121 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_326 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ ec8799_2954_1_204 X Bit K E ec_h2 ec_h3 Q p n L j a (ec8799_2954_1_130 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_340 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_326 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_362 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_31) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_31 (ec8799_2954_1_146 p) ec8799_2954_1_200

@[reducible] noncomputable def ec8799_2954_1_375 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_2954_1_130 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_256 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_391 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ ec8799_2954_1_164 X Bit K E ec_h2 ec_h3 Q p n L j a (ec8799_2954_1_231 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_420 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_15) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_15 (ec8799_2954_1_340 X Bit K E ec_h2 ec_h3 Q p n L j a) ec8799_2954_1_82

@[reducible] noncomputable def ec8799_2954_1_421 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_10) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_10 (ec8799_2954_1_340 X Bit K E ec_h2 ec_h3 Q p n L j a) ec8799_2954_1_79

@[reducible] noncomputable def ec8799_2954_1_467 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_53) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_53 (ec8799_2954_1_149 p) (ec8799_2954_1_362 p)

@[reducible] noncomputable def ec8799_2954_1_477 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_33) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_33 ec8799_2954_1_125 (ec8799_2954_1_421 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_497 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_32) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_32 (ec8799_2954_1_340 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_253 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_502 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_29) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_29 (ec8799_2954_1_190 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_420 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_503 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_64) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_64 ec8799_2954_1_73 (ec8799_2954_1_467 p)

@[reducible] noncomputable def ec8799_2954_1_552 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_55) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_55 (ec8799_2954_1_146 p) (ec8799_2954_1_477 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_557 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_81 (ec8799_2954_1_49 p) (ec8799_2954_1_503 p)

@[reducible] noncomputable def ec8799_2954_1_574 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_47) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_47 ec8799_2954_1_125 (ec8799_2954_1_502 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_593 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_54) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_54 (ec8799_2954_1_190 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_497 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_613 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_93) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_93 (ec8799_2954_1_150 p) (ec8799_2954_1_557 p)

@[reducible] noncomputable def ec8799_2954_1_619 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_71) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_71 (ec8799_2954_1_146 p) (ec8799_2954_1_574 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_627 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_66) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_66 ec8799_2954_1_125 (ec8799_2954_1_593 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_633 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_69) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_69 (ec8799_2954_1_256 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_552 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_634 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_101) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_101 ec8799_2954_1_22 (ec8799_2954_1_613 p)

@[reducible] noncomputable def ec8799_2954_1_640 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_84) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_84 (ec8799_2954_1_149 p) (ec8799_2954_1_619 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_641 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_77) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_77 ec8799_2954_1_73 (ec8799_2954_1_633 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_645 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_111) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_111 ec8799_2954_1_18 (ec8799_2954_1_634 p)

@[reducible] noncomputable def ec8799_2954_1_648 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_76) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_76 (ec8799_2954_1_146 p) (ec8799_2954_1_627 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_657 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_95) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_95 (ec8799_2954_1_49 p) (ec8799_2954_1_641 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_658 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_120) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_120 ec8799_2954_1_20 (ec8799_2954_1_645 p)

@[reducible] noncomputable def ec8799_2954_1_662 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_96) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_96 (ec8799_2954_1_123 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_640 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_666 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_94) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_94 (ec8799_2954_1_149 p) (ec8799_2954_1_648 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_670 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_127) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_127 ec8799_2954_1_19 (ec8799_2954_1_658 p)

@[reducible] noncomputable def ec8799_2954_1_675 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_99) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_99 ec8799_2954_1_73 (ec8799_2954_1_662 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_676 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_100) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_100 (ec8799_2954_1_150 p) (ec8799_2954_1_657 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_680 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_102) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_102 ec8799_2954_1_73 (ec8799_2954_1_666 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_684 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_137) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_137 (ec8799_2954_1_50 p) (ec8799_2954_1_670 p)

@[reducible] noncomputable def ec8799_2954_1_685 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_108) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_108 (ec8799_2954_1_49 p) (ec8799_2954_1_675 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_689 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_110) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_110 (ec8799_2954_1_49 p) (ec8799_2954_1_680 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_690 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_107) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_107 (ec8799_2954_1_130 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_676 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_695 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_114) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_114 ec8799_2954_1_22 (ec8799_2954_1_690 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_697 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_115) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_115 (ec8799_2954_1_150 p) (ec8799_2954_1_685 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_699 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_152) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_152 (ec8799_2954_1_144 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_684 p)

@[reducible] noncomputable def ec8799_2954_1_701 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_113) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_113 (ec8799_2954_1_150 p) (ec8799_2954_1_689 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_703 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_126) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_126 ec8799_2954_1_18 (ec8799_2954_1_695 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_705 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_129) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_129 ec8799_2954_1_22 (ec8799_2954_1_697 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_710 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_141) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_141 ec8799_2954_1_20 (ec8799_2954_1_703 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_712 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_128) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_128 (ec8799_2954_1_117 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_701 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_714 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_138) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_138 ec8799_2954_1_18 (ec8799_2954_1_705 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_718 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_159) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_159 (ec8799_2954_1_246 p u) (ec8799_2954_1_699 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_719 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_136) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_136 ec8799_2954_1_22 (ec8799_2954_1_712 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_720 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_155) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_155 ec8799_2954_1_20 (ec8799_2954_1_714 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_723 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_154) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_154 (ec8799_2954_1_185 p u) (ec8799_2954_1_710 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_724 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_153) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_153 ec8799_2954_1_18 (ec8799_2954_1_719 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_726 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_160) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_160 ec8799_2954_1_19 (ec8799_2954_1_720 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_731 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_161) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_161 ec8799_2954_1_20 (ec8799_2954_1_724 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_732 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_163) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_163 (ec8799_2954_1_197 p) (ec8799_2954_1_718 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_735 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_166) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_166 (ec8799_2954_1_145 p) (ec8799_2954_1_726 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_736 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_167) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_167 ec8799_2954_1_19 (ec8799_2954_1_731 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_737 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_177) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_177 (ec8799_2954_1_41 u) (ec8799_2954_1_732 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_741 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_158) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_158 (ec8799_2954_1_326 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_723 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_742 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_173) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_173 (ec8799_2954_1_50 p) (ec8799_2954_1_735 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_743 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_176) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_176 (ec8799_2954_1_50 p) (ec8799_2954_1_736 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_745 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_165) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_165 ec8799_2954_1_19 (ec8799_2954_1_741 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_750 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_188) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_188 (ec8799_2954_1_192 p u) (ec8799_2954_1_737 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_752 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_186) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_186 (ec8799_2954_1_144 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_742 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_753 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_172) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_172 (ec8799_2954_1_50 p) (ec8799_2954_1_745 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_754 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_183) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_183 (ec8799_2954_1_144 X Bit K E ec_h2 ec_h3 Q p n L j a) (ec8799_2954_1_743 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_755 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_194) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_194 (ec8799_2954_1_46 p) (ec8799_2954_1_750 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_757 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_184) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_184 (ec8799_2954_1_41 u) (ec8799_2954_1_753 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_759 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_193) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_193 (ec8799_2954_1_246 p u) (ec8799_2954_1_752 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_760 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14471344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14471344) ec8799_2954_1_198) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14471344) ec8799_2954_1_198 (ec8799_2954_1_140 u) (ec8799_2954_1_755 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_761 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_195) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_195 (ec8799_2954_1_246 p u) (ec8799_2954_1_754 X Bit K E ec_h2 ec_h3 Q p n L j a)

@[reducible] noncomputable def ec8799_2954_1_762 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_191) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_191 (ec8799_2954_1_192 p u) (ec8799_2954_1_757 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_764 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14471344) ec8799_2954_1_203 (ec8799_2954_1_760 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_778 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_199) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_199 (ec8799_2954_1_197 p) (ec8799_2954_1_759 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_779 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_202) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_202 (ec8799_2954_1_46 p) (ec8799_2954_1_762 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_781 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_201) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_201 (ec8799_2954_1_197 p) (ec8799_2954_1_761 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_782 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_206) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_206 (ec8799_2954_1_41 u) (ec8799_2954_1_778 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_783 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_207) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_207 (ec8799_2954_1_41 u) (ec8799_2954_1_781 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_785 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22355017756) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22355017756) ec8799_2954_1_205) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22355017756) ec8799_2954_1_205 (ec8799_2954_1_140 u) (ec8799_2954_1_779 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_791 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22355017756) ec8799_2954_1_212 (ec8799_2954_1_785 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_807 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_215) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_215 (ec8799_2954_1_192 p u) (ec8799_2954_1_782 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_808 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_210) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_210 (ec8799_2954_1_192 p u) (ec8799_2954_1_783 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_811 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_223) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_223 (ec8799_2954_1_46 p) (ec8799_2954_1_807 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_812 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_224) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_224 (ec8799_2954_1_46 p) (ec8799_2954_1_808 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_816 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1475408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1475408) ec8799_2954_1_238) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1475408) ec8799_2954_1_238 (ec8799_2954_1_140 u) (ec8799_2954_1_811 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_817 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7410114576) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7410114576) ec8799_2954_1_230) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7410114576) ec8799_2954_1_230 (ec8799_2954_1_140 u) (ec8799_2954_1_812 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_823 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1475408) ec8799_2954_1_248 (ec8799_2954_1_816 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_839 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7410114576) ec8799_2954_1_247 (ec8799_2954_1_817 X Bit K E ec_h2 ec_h3 Q p u n L j a)

@[reducible] noncomputable def ec8799_2954_1_1573 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_2954_1_185 p u

@[reducible] noncomputable def ec8799_2954_1_1575 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ ec8799_2954_1_326 X Bit K E ec_h2 ec_h3 Q p n L j a

@[reducible] noncomputable def ec8799_2954_1_1576 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p))) → X → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (j : Prod (Fin n) (Prod Bit (Fin (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)))) (a : X) ↦ ec8799_2954_1_179 X Bit K E ec_h2 ec_h3 Q p n L j a

/-! ### Pad tensor -/

/-! ### Width-cost estimates -/

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSL
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bit constraints for witness graphs

This file sets up *bookkeeping* of bits needed to construct the little planar
graphs used in diagonalization. We track derived bits semantically (the Boolean
function on an arbitrary type of situations), with an inference rule allowing any
local combination below the width cutoff. Evidence describing one finite derivation
is all that will matter for turning the job into a graph.

This file defines `Makes` (many bits at once), `Bit` / `Test` / `Digits` (cost per
requested bit), and `Codec`, a record of what bits represent a structured value.
For an application, there is no obligation that a derived bit be correct outside
the domain of situations modeled. The separate hypothesis `Codec.Fast` asks for
testing wellformedness, on arbitrary bit strings. No dependence on table sizes
of local combinations, only on their width.

The specific semantic formalism lets the API handle partial functions and promised
inputs directly; existing network libraries about fixed fan-in or explicit addressed
programs would not give the same rules unchanged.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

variable {σ α : Type}

instance instFiniteSigned (n : ℕ) : Finite (Signed n) := (Codec.signed n).finite_dom

/-! ### Monotonicity and composition -/

/-! ### Monotonicity for per-bit forms

For each of `Bit`, `Test`, `Digits`, `Codec.Easy`, the same names:
`mono` in cost, `widen` in gate arity, `more` inputs, `const`, `congr`, `after`
(postcompose a derivation). -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Map
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Port maps

Basic API for the diagonal argument. A port map `G : Map V` is a multigraph on
`V`, with each vertex carrying four ports. Ports (`Port`) are numbered in cyclic
order 0–3 at each vertex. The datum of vertex plus port is a dart (`Dart V`).
The darts are paired by an involution `G.flip`, with the convention that a fixed
point denotes an unpaired port (stub).

All definitions here are combinatorial. Cf. the `PortGraph` API in
`OAI.LinearAlgebra.SpectralBooks`; we use fixed slots and no independent edge
type. Connectivity does not take into account the cyclic order.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {I V W α β : Type}

namespace Map

variable (G : Map V)

variable {G} {x y z : V}

theorem Adj.symm (h : G.Adj x y) : G.Adj y x := by
  rcases h with ⟨i, rfl⟩
  simpa using G.adj_flip (G.flip (x, i))

theorem Reach.symm (h : G.Reach x y) : G.Reach y x :=
  h.induct (P := (G.Reach · x)) (.refl _) fun v i hv => (G.adj_flip (v, i)).symm.reach.trans hv

end Map
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskBasic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Elementary disk calculus and joining port maps
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Signed area -/

section Area

variable (x y z : Plane)

variable (a b : List Plane)


theorem area_append_closed (h : a.sum + b.sum = 0) :
    area (a ++ b) = area a + area b := by
  rw [area_append]
  simp [eq_neg_of_add_eq_zero_left h]

end Area

/-! ## Flow identities -/

section Flow

variable {V A : Type} [AddCommGroup A] {G : Map V} {b : List (Dart V)} {u : Dart V → A}

variable [IsAddTorsionFree A]

theorem Flow.zero (h : G.Flow b u) (d : Dart V) (hd : d ∉ b) (hs : G.flip d = d) :
    u d = 0 :=
  neg_eq_self.mp (by simpa [hs] using (h.neg d hd).symm)

end Flow

/-! ## Change of names -/

/-! ## Join

Given a family of maps with marked stubs, and a wiring of those stubs (an
involution of the combined stub set, again with fixed points allowed), join
the maps to a single map by connecting as indicated. -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarSpec
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Disk compression for the crossing obstruction

This part adapts the framed-map compression and diagonal theorem in
*Exponential approximate stabilizer rank and Pauli tests for product states*.
Compare the earlier planar-map architecture under
`OAI/LinearAlgebra/SpectralBooks`. Two changes:
* The patch rule is modular here (numerics adapted from
  *Robust Euclidean tensor costs and coefficient lower bounds for arithmetic circuits*).
* We use a grammar generating open disk maps via balanced multisets of finite local
  records. This gives a particularly simple interface on the computation side,
  without isomorphism classes or multiplicity factors.

This file states the compression theorem. It is a pointwise statement, for any tuple
of small disk maps ("slabs") and any setting of all their terminal bits, and for *one*
external dyadic factor on the whole tuple. It applies even if the tuple is assembled
from terms in some larger sum. The compressed data works for all such evaluations
(only a bound on the total number of terminals is fixed).
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Grammar

end Grammar

/-- Assembly node. -/
def PatchImpliesCompression : Prop := PatchRule → HasCompression

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DSLGrid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open scoped Classical

namespace LoomGrid

variable {n m b : ℕ}

/-- Horizontal and vertical edges. -/
def turn : Dart (V n m) → Dart (V n m)
  | ((i,j),0) => Fin.cases ((0,j),0) (fun i => ((i.castSucc,j),2)) i
  | ((i,j),1) => Fin.lastCases ((i,Fin.last m),1) (fun j => ((i,j.succ),3)) j
  | ((i,j),2) => Fin.lastCases ((Fin.last n,j),2) (fun i => ((i.succ,j),0)) i
  | ((i,j),3) => Fin.cases ((i,0),3) (fun j => ((i,j.castSucc),1)) j

@[simp] theorem turn_up_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((0,j),0) = ((0,j),0) := by simp [turn]

@[simp] theorem turn_up (i : Fin n) (j : Fin (m+1)) :
    turn ((i.succ,j),0) = ((i.castSucc,j),2) := by simp [turn]

@[simp] theorem turn_right_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,Fin.last m),1) = ((i,Fin.last m),1) := by simp [turn]

@[simp] theorem turn_right (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.castSucc),1) = ((i,j.succ),3) := by simp [turn]

@[simp] theorem turn_down_end (j : Fin (m+1)) :
    turn (n:=n) (m:=m) ((Fin.last n,j),2) = ((Fin.last n,j),2) := by simp [turn]

@[simp] theorem turn_down (i : Fin n) (j : Fin (m+1)) :
    turn ((i.castSucc,j),2) = ((i.succ,j),0) := by simp [turn]

@[simp] theorem turn_left_end (i : Fin (n+1)) :
    turn (n:=n) (m:=m) ((i,0),3) = ((i,0),3) := by simp [turn]

@[simp] theorem turn_left (j : Fin m) (i : Fin (n+1)) :
    turn ((i,j.succ),3) = ((i,j.castSucc),1) := by simp [turn]

def grid (n m : ℕ) : Map (V n m) where
  flip := turn
  involutive := by
    rintro ⟨⟨i,j⟩,p⟩
    fin_cases p
    · cases i using Fin.cases <;> simp
    · cases j using Fin.lastCases <;> simp
    · cases i using Fin.lastCases <;> simp
    · cases j using Fin.cases <;> simp

@[simp] theorem flip : (grid n m).flip = turn := rfl

theorem connected : (grid n m).Preconn := by
  have h (i j) : (grid n m).Reach (0,0) (i,j) := by
    induction i using Fin.induction with
    | zero =>
      induction j using Fin.induction with
      | zero => rfl
      | succ j ih =>
        apply ih.trans
        simpa using (grid n m).reach_flip ((0,j.castSucc),1)
    | succ i ih =>
      apply ih.trans
      simpa using (grid n m).reach_flip ((i.castSucc,j),2)
  exact fun (i,j) (i',j') => (h i j).symm.trans (h i' j')

/-! ### Disk calculation by sweeping rows -/

section

open Map

theorem cell_glue (u r d l : _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (closed : u + r + d + l = 0)
    (X : List _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (h : X.sum = r) :
    (u :: (X ++ [d])).sum + l = 0 ∧
    area [u,r,d,l] + area X = area (u :: (X ++ [d])) := by
  refine ⟨by simpa [h, ← add_assoc], ?_⟩
  change area ([u,r,d] ++ [l]) + _ = _
  rw [area_append_closed _ _ (by simpa [← add_assoc])]
  simp [area_cons, area_append, h, add_comm, add_left_comm]

theorem row_sweep (u r d l : Fin (m+1) → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane)
    (closed : ∀ j, u j + r j + d j + l j = 0)
    (adjacent : ∀ j : Fin m, l j.succ = - r j.castSucc)
    (right : r (Fin.last m) = 0) :
    (List.ofFn u ++ (List.ofFn d).reverse).sum + l 0 = 0 ∧
    ∑ j, area [u j,r j,d j,l j] = area (List.ofFn u ++ (List.ofFn d).reverse) := by
  induction m with
  | zero =>
    simpa [List.ofFn_succ] using cell_glue _ _ _ _ (closed 0) [] right.symm
  | succ m ih =>
    obtain ⟨hs,ha⟩ := ih (u <| Fin.succ ·) (r <| Fin.succ ·) (d <| Fin.succ ·) (l <| Fin.succ ·)
      (fun j => closed _) (fun j => adjacent j.succ) right
    rw [adjacent, Fin.castSucc_zero, ← sub_eq_add_neg, sub_eq_zero] at hs
    rw [List.ofFn_succ, List.ofFn_succ (f:=d), List.reverse_cons, List.cons_append,
      ← List.append_assoc, Fin.sum_univ_succ, ha]
    exact cell_glue _ _ _ _ (closed 0) _ hs

theorem area_prefix {t : ℕ} (f : Fin t → _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Plane) (hb : b ≤ t)
    (h : ∀ j, b ≤ j.val → f j = 0) :
    area (List.ofFn f) = area (List.ofFn (fun j => f (Fin.castLE hb j))) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hb
  have he : List.ofFn (fun j => f (Fin.natAdd b j)) = List.replicate k 0 := by
    refine List.eq_replicate_iff.mpr ⟨by simp, ?_⟩
    rintro x hx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
    exact h _ (Nat.le_add_right ..)
  rw [List.ofFn_add, he, area_append]
  simp

def start (hb : b ≤ m+1) (k : Fin b) : V n m :=
  (0, Fin.castLE hb k)

theorem disk (hb : b ≤ m+1) :
    (grid n m).Disk (List.ofFn fun k : Fin b => (start hb k,0)) := by
  intro u hu
  let A (i) (p) := area (List.ofFn fun j => u ((i,j),p))
  have off (i j) {p : Port} (hp : p ≠ 0) :
      ((i,j),p) ∉ List.ofFn (fun k => (start (n:=n) hb k,0)) := by
    simp [Ne.symm hp]
  have hrow (i) : ∑ j, vertexArea u (i,j) = A i 0 - A i 2 := by
    have left := hu.zero ((i,0),3) (off _ _ (by decide)) (by simp)
    have right := hu.zero ((i,Fin.last m),1) (off _ _ (by decide)) (by simp)
    obtain ⟨hs,ha⟩ := row_sweep
      (fun j => u ((i,j),0)) (fun j => u ((i,j),1))
      (fun j => u ((i,j),2)) (fun j => u ((i,j),3))
      (fun j => by simpa [Fin.sum_univ_four] using hu.sum (i,j))
      (fun j => by simpa using hu.neg ((i,j.castSucc),1) (off _ _ (by decide))) right
    rw [left, add_zero, List.sum_append] at hs
    rw [area_append_closed _ _ hs, area_reverse] at ha
    rw [sub_eq_add_neg]
    exact ha
  have hstep (i : Fin n) : A i.succ 0 = A i.castSucc 2 := by
    unfold A
    rw [← area_map_neg (List.ofFn fun j => u ((i.castSucc,j),2)), List.map_ofFn]
    exact congrArg (area ∘ List.ofFn) (funext (fun j => by
      simpa using hu.neg ((i.castSucc,j),2) (off _ _ (by decide))))
  have hlast : A (Fin.last n) 2 = 0 := by
    unfold A
    rw [area_prefix _ (Nat.zero_le _) (fun j _ =>
      hu.zero _ (off _ _ (by decide)) (by simp))]
    simp
  rw [totalArea_eq, Fintype.sum_prod_type, List.map_ofFn]
  simp_rw [hrow]
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ,
    Fin.sum_univ_castSucc (fun i => A i 2), hlast, add_zero]
  simp_rw [hstep]
  rw [add_sub_cancel_right]
  apply area_prefix _ hb
  intro j hj
  apply hu.zero _ _ (by simp)
  intro he
  obtain ⟨k,he⟩ := List.mem_ofFn.mp he
  have hj' : Fin.castLE hb k = j := congrArg (fun x => x.1.2) he
  subst j
  exact Nat.not_lt_of_ge hj k.isLt

end

def terminal (b : ℕ) (v : V n m) : Option (Fin b) :=
  if h : v.1 = 0 ∧ v.2.val < b then some ⟨v.2,h.2⟩ else none

theorem terminal_iff (hb : b ≤ m+1) (v : V n m) (k : Fin b) :
    terminal b v = some k ↔ v = start hb k := by
  constructor
  · unfold terminal
    split
    · rintro h
      obtain rfl := Option.some.inj h
      exact Prod.ext (by rename_i h'; exact h'.1) rfl
    · simp
  · rintro rfl
    simp [terminal, start]

theorem panel (hb : b ≤ m+1) : (grid n m).Panel (terminal b) where
  preconn := connected
  each k := by simp [terminal_iff hb]
  stub := by
    rintro ⟨i,j⟩ h
    simp [terminal] at h
    simp [h.1]
  disk_of r hr := by
    rw [show r = start hb from funext (fun k => (terminal_iff hb _ _).mp (hr k))]
    exact disk hb

/-! ### Installing a loom -/

variable {α : Type} {lab : α → Fin b → Bool} {wt : α → ℤ}
  (L : RealizationLoom lab wt n m)

abbrev State (v : V n m) :=
  {q : Bool × L.Word // L.ok v.1 v.2 q.1 q.2}

/-- Carry column word on vertical edges, row bit on horizontal edges. -/
def label {v : V n m} (s : State L v) (p : Port) : ℕ :=
  if p = 0 ∨ p = 2 then name s.val.2 else name s.val.1

def rule (v : V n m) : LocalRule where
  state := State L v
  msg := fun s p => (label L s p, label L s p)
  wt := fun s => if v = (0,0) then L.score s.val.2 else 1

def slab : Slab b where
  V := V n m
  G := grid n m
  terminal := terminal b
  panel := panel L.le
  rule := rule L
  bit := fun _ s => L.bit s.val.2

def run (a : α) : ∀ v, State L v :=
  fun v => ⟨(L.row a v.1, L.col a v.2), L.valid a _ _⟩

def valid (u : ∀ v, State L v) : Prop :=
  (grid n m).Match (LocalRule.messages (rule L) u)

end LoomGrid

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskEuler
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

section Prefix

variable {n : ℕ}

theorem area_aux (x y c : Fin (n+1) → ℚ)
    (hc : ∀ i : Fin n, c i.succ - c i.castSucc = x i.castSucc) :
    area (List.ofFn fun i => (x i, y i)) +
      (2*c 0 + ∑ i, x i) * ∑ i, y i =
      ∑ i, (2*c i + x i) * y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have ht := ih (x ∘ Fin.succ) (y ∘ Fin.succ) (c ∘ Fin.succ)
      (fun i => hc i.succ)
    have hs : c (Fin.succ 0) - c 0 = x 0 := hc 0
    simp only [comp_apply] at ht
    rw [List.ofFn_succ, area_cons, List.sum_ofFn,
      Fin.sum_univ_succ x, Fin.sum_univ_succ y,
      Fin.sum_univ_succ (fun i => (2*c i + x i)*y i)]
    simp only [wedge, Prod.fst_sum, Prod.snd_sum]
    linear_combination ht - 2 * (∑ i, y (Fin.succ i)) * hs

theorem area_formula [NeZero n] (x y c : Fin n → ℚ)
    (hc : ∀ i, c (i+1) - c i = x i) (hy : ∑ i, y i = 0) :
    area (List.ofFn fun i => (x i, y i)) = ∑ i, (2*c i + x i) * y i := by
  obtain _|n := n
  · exact (NeZero.ne 0 rfl).elim
  have := area_aux x y c (fun i => by simpa [Fin.coeSucc_eq_succ] using hc i.castSucc)
  simpa [hy] using this

end Prefix

variable {V : Type}

namespace Net

variable {b : ℕ} (n : Net V b)

section Area

variable [Fintype V]

theorem totalFormula (x y c : Dart V → ℚ) (hc : deriv c = x)
    (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = ∑ d, (2*c d + x d)*y d := by
  rw [totalArea_eq, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun v _ => ?_
  have := area_formula (fun p => x (v,p)) _ (fun p => c (v,p))
    (fun p => congrFun hc (v,p)) (hy.sum v)
  simpa [vertexArea, Port, List.ofFn_succ] using this

theorem boundarySum {y : Dart V → ℚ} (hy : n.g.Flow n.boundary y) :
    ∑ i, y (n.t i) = 0 := by
  simpa [boundary, List.map_ofFn, List.sum_ofFn] using hy.boundary_sum n.nodup n.fixed_of_mem

theorem outerFormula [NeZero b] (x y : Dart V → ℚ) (z : Fin b → ℚ)
    (hz : ∀ i, z (i+1) - z i = x (n.t i))
    (hy : n.g.Flow n.boundary y) :
    area (n.boundary.map fun d => (x d,y d)) = ∑ i, (2*z i + x (n.t i))*y (n.t i) := by
  rw [boundary, List.map_ofFn]
  exact area_formula _ _ _ hz (n.boundarySum hy)

variable [NeZero b]

theorem integrate (h : n.g.Disk n.boundary) (x : Dart V → ℚ)
    (hx : n.g.Flow n.boundary x) (r : ℚ) :
    ∃ c : n.C, deriv c.val = x ∧ c.val (n.t 0) = r ∧ n.Follows c.val := by
  obtain ⟨c, hc⟩ : ∃ c, deriv c = x := by
    choose p hp using fun v => potential_exists _ (hx.sum v)
    exact ⟨fun d => p d.1 d.2, funext (fun d => hp _ _)⟩
  have hc' (d : Dart V) : c (rot d) - c d = x d := congrFun hc d
  obtain ⟨z,hz⟩ := potential_exists (fun i => x (n.t i)) (n.boundarySum hx)
  let a (d : Dart V) := 2*c d + x d
  let w (i : Fin b) := 2*z i + x (n.t i)
  have hd (y : n.A) (hy' : n.B y = 0) : n.discrepancy a w y = 0 := by
    have hy := (n.flow_iff y).mpr hy'
    let u (d : Dart V) := (x d, y.val d)
    have hu : n.g.Flow n.boundary u := by
      constructor
      · intro v
        ext <;> simp [u,Prod.fst_sum,Prod.snd_sum,hx.sum,hy.sum]
      · intro d dmem; exact Prod.ext (hx.neg d dmem) (hy.neg d dmem)
    exact sub_eq_zero.mpr <| (n.totalFormula _ _ _ hc hy).symm.trans <|
      (h u hu).trans (n.outerFormula _ _ _ hz hy)
  obtain ⟨s, hs, he⟩ := n.exact_discrepancy a w hd
  dsimp [a,w] at hs he
  let c' (d : Dart V) := c d - s d.1/2 + (r-z 0)
  have mem : c' ∈ n.C := by
    intro d hnot
    rw [face_apply]
    have hr (d : Dart V) : (rot d).1 = d.1 := rfl
    simp only [c', hr]
    linear_combination hc' (n.g.flip d) - he d / 2 + hx.neg d hnot / 2
  have trace (i : Fin b) : c' (n.t i) = z i + (r-z 0) := by
    dsimp [c']; linear_combination hs i / 2
  have gradient (d : Dart V) : c' (rot d) - c' d = x d := by
    simpa [c', rot_apply] using hc' d
  refine ⟨⟨c',mem⟩, funext gradient, ?_, ?_⟩
  · change c' (n.t 0) = r
    rw [trace]; ring
  · intro i
    rw [face_apply, n.fixed]
    change c' (rot (n.t i)) = c' (n.t (i+1))
    linear_combination gradient (n.t i) + trace i - trace (i+1) - hz i

theorem integrated_area (c : n.C) (hf : n.Follows c.val)
    (x y : Dart V → ℚ) (hx : deriv c.val = x) (hy : n.g.Flow n.boundary y) :
    totalArea (fun d => (x d,y d)) = area (n.boundary.map fun d => (x d,y d)) := by
  subst x
  let z (i : Fin b) := c.val (n.t i)
  have hz (i : Fin b) : z (i+1) - z i = deriv c.val (n.t i) := by
    simp [z, ← hf i, face_apply, n.fixed, deriv]
  rw [n.totalFormula _ _ _ rfl hy, n.outerFormula _ _ _ hz hy]
  let f d := (2*c.val d + deriv c.val d)*y d
  have hn (d : Dart V) (hd : d ∉ n.boundary) : f (n.g.flip d) = - f d := by
    have h : c.val (rot (n.g.flip d)) = c.val d := c.property d hd
    simp only [f, hy.neg d hd, deriv, h, n.cross c hd]
    ring
  have hs := sum_boundary_eq n.nodup n.fixed_of_mem hn
  rw [← Fintype.sum_prod_type, boundary, List.map_ofFn, List.sum_ofFn] at hs
  exact hs.symm

theorem disk_iff :
    n.g.Disk n.boundary ↔ Surjective n.D ∧ ∀ c : n.C, n.Follows c.val := by
  constructor
  · intro h
    have g (p : LinearMap.ker n.B × ℚ) : ∃ c, n.D c = p ∧ n.Follows c.val := by
      obtain ⟨c,h₁,h₂,h₃⟩ := n.integrate h _ ((n.flow_iff p.1.val).mpr p.1.property) p.2
      exact ⟨c, Prod.ext (Subtype.ext <| Subtype.ext h₁) h₂, h₃⟩
    refine ⟨fun p => ?_, fun c => ?_⟩
    · obtain ⟨c,hc,_⟩ := g p; exact ⟨c,hc⟩
    · obtain ⟨c',hc',hf⟩ := g (n.D c)
      rwa [← n.D_injective hc']
  · rintro ⟨hs,hf⟩ u hu
    have hx : n.g.Flow n.boundary (fun d => (u d).1) :=
      ⟨fun v => by rw [← Prod.fst_sum,hu.sum]; rfl, fun d hd => congrArg Prod.fst (hu.neg d hd)⟩
    have hy : n.g.Flow n.boundary (fun d => (u d).2) :=
      ⟨fun v => by rw [← Prod.snd_sum,hu.sum]; rfl, fun d hd => congrArg Prod.snd (hu.neg d hd)⟩
    obtain ⟨c,hc⟩ := hs (n.toFlow hx,0)
    exact n.integrated_area c (hf c) _ _ (congrArg (fun p => p.1.val.val) hc) hy

end Area

theorem criterion [NeZero b] [Fintype V] :
    n.g.Disk n.boundary ↔
      (finrank ℚ n.C + Nat.card V = finrank ℚ n.A + 1) ∧
      (∀ c : n.C, n.Follows c.val) := by
  rw [disk_iff]
  apply and_congr_left'
  have hh := surj_iff (U := n.C) (W := LinearMap.ker n.B) n.D n.D_injective
  rw [hh, ← n.B.finrank_range_add_finrank_ker,
    LinearMap.range_eq_top.mpr n.B_surjective, finrank_top, finrank_pi,
    Nat.card_eq_fintype_card]
  omega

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

include perm

variable [NeZero b]

theorem criterion_runs [Fintype V] :
    n.g.Disk n.boundary ↔
      (Nat.card {d // r.root d = d} + Nat.card V =
       Nat.card {d // r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d)} + 1) ∧
      r.Ordered := by
  rw [criterion, n.finrank_C r perm mark, n.follows_iff r perm mark,
    n.finrank_A r.key r.inj (fun d => r.mark d ≠ none ∨ r.key d < r.key (n.g.flip d))]
  simp [n.marked r mark]

end Net

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Euler
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskPanel
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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


section Criterion

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M) (hi : Injective name)
local notation "R" => runs G t name hi

theorem criterion [NeZero b] [Fintype V] (hr : ∃! v, t v = some 0) (conn : G.Preconn) :
    G.Panel t ↔
      (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧
      CountEq G R ∧ (R).Ordered := by
  have aux (each : ∀ i, ∃! v, t v = some i)
      (stub : ∀ v, t v ≠ none → G.flip (v,0) = (v,0))
      (f : Fin b → V) (hf : ∀ i, t (f i) = some i) :
      G.Disk (List.ofFn fun i => (f i,0)) ↔ CountEq G R ∧ (R).Ordered := by
    have inj : Injective f :=
      fun i j e => Option.some.inj (by rw [← hf i, ← hf j, e])
    let n : Net V b := {
      g := G, conn := conn
      t i := (f i,0)
      inj := fun _ _ e => inj (congrArg Prod.fst e)
      fixed i := stub _ (by simp [hf])
    }
    apply n.criterion_runs R rfl
    rintro ⟨v,p⟩ i
    rw [mark_eq]
    change _ ↔ (v,p) = (f i,(0 : Port))
    rw [Prod.mk.injEq]
    exact ⟨fun ⟨h,k⟩ => ⟨(each i).unique k (hf i),h⟩, by rintro ⟨rfl,rfl⟩; exact ⟨rfl,hf i⟩⟩
  constructor
  · intro h
    exact ⟨h.stub, (aux h.each h.stub _ h.terminal_root).mp h.disk⟩
  · rintro ⟨stub,num,ord⟩
    have each (i) : ∃! v, t v = some i :=
      (each_iff G t name hi i).mp (ord.each ((each_iff ..).mpr hr) i)
    exact ⟨conn, each, stub, fun f hf => (aux each stub f hf).mpr ⟨num,ord⟩⟩

end Criterion

section Data

variable (G : Map V) (t : V → Option (Fin b)) (name : V → Fin M)

variable (hi : Injective name)
local notation "R" => runs G t name hi
local notation "E" => view G t name

include hi

theorem verify [Fintype V] [NeZero b] (hr : ∃! v, t v = some 0) (conn : G.Preconn)
    (c : V → Tags M b) (hc : ∀ v, Generate (E c v)) :
    G.Panel t ↔
      (∀ v, Verify (E c v)) ∧
      ∑ v, left (E c v) = ∑ v, right (E c v) + 1 := by
  obtain rfl := (generate_iff G t name hi _).mp hc
  let e := E (fun v p => (R).label (v,p))
  have test :
      (∀ v, Verify (e v)) ↔
        (∀ v, t v ≠ none → G.flip (v,0) = (v,0)) ∧ (R).Ordered := by
    constructor
    · intro h
      exact ⟨fun v hv => (R).inj ((h v).1 hv), fun d => (h d.1).2 d.2⟩
    · rintro ⟨hs,ho⟩ v
      exact ⟨fun hv => congrArg (R).key (hs v hv), fun p => ho (v,p)⟩
  have cnt : (∑ v, left (e v) = ∑ v, right (e v) + 1) ↔ CountEq G R := by
    rw [CountEq, ← sum_count, ← sum_count]
    have L (v) : left (e v) = count (fun p => (R).root (v,p) = (v,p)) + 1 := by
      simp_rw [← (R).at_root]
      rfl
    simp only [L, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      smul_eq_mul,mul_one,Nat.card_eq_fintype_card]
    rfl
  rw [criterion G t name hi hr conn, test, cnt]
  tauto

end Data

variable (N : NameScheme M) (S : SumScheme M 5)

variable [NeZero b]

section Proof

variable [Fintype V] (G : Map V) (t : V → Option (Fin b)) (hr : ∃! v, t v = some 0)

include hr

local notation "L" => loc N S G t

theorem fill_sound (c : V → alphabet N S b) (hc : ∀ v, Fill N S (L c v)) :
    (G.Panel t ↔ ∀ v, Accept N S (L c v)) ∧
    Injective (fun v => N.name (c v).1) ∧ Nat.card V ≤ M := by
  have hu := root_unique t hr
  obtain ⟨conn,hi,hm⟩ := N.sound G _ hu (fun v => (c v).1) (fun v => (hc v).names)
  refine ⟨?_,hi,hm⟩
  let name v := N.name (c v).1
  let p v := (c v).2.1
  let e := view G t name p
  have ha := S.sound G _ hu (left ∘ e) (fun v => (c v).2.2.1) (fun v => (hc v).lhs)
  have hb := S.sound G _ hu (right ∘ e) (fun v => (c v).2.2.2) (fun v => (hc v).rhs)
  rw [verify G t name hi hr conn p (fun v => (hc v).tags)]
  change _ ↔ ∀ v, Verify (e v) ∧ S.total (c v).2.2.1 = S.total (c v).2.2.2 + 1
  have : Nonempty V := ⟨hr.exists.choose⟩
  simp only [ha,hb,comp_apply,forall_and,forall_const]
  rfl

end Proof

def cert : PanelCert M b where
  alphabet := alphabet N S b
  finite := inferInstance
  card := card N S
  name x := N.name x.1
  test e := Fill N S e ∧ Accept N S e
  valid := by
    intro V _ G t hm h
    let := Fintype.ofFinite V
    obtain ⟨c,hc,u⟩ := fill_unique N S G t (h.each 0) hm h.preconn
    have k := (fill_sound N S G t (h.each 0) c hc).1.mp h
    exact ⟨c, fun v => ⟨hc v,k v⟩, fun q hq => u q (fun v => (hq v).1)⟩
  sound := by
    intro V _ G t hr c hc
    let := Fintype.ofFinite V
    obtain ⟨h,k⟩ := fill_sound N S G t hr c (fun v => (hc v).1)
    exact ⟨h.mpr (fun v => (hc v).2), k⟩
  rooted := by
    intro V _ G t c hc v
    have := N.rooted G (root ∘ t) (fun w => (c w).1) (fun w => (hc w).1.names) v
    simpa [root] using this

end PanelChecker

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_DiskRouting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

/-- Bundle two scalar flows. -/
abbrev pair {α : Type} (x y : α → ℚ) (a : α) : Plane := (x a,y a)

structure Routing (G : Map V) (l : List (Dart V)) where
  route : (Dart V → ℚ) →ₗ[ℚ] (Dart V → ℚ)
  agree (x : Dart V → ℚ) (d : Dart V) (hd : d ∈ l) : route x d = x d

  flow (x : Dart V → ℚ) (hb : (l.map x).sum = 0) : G.Flow l (route x)
  area_eq (x y : Dart V → ℚ) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    totalArea (pair (route x) (route y)) = area (l.map (pair x y))


namespace Route

/-- A partial merger of vertices on `s`. The boundary list `l` still
includes both darts of any internal edges not used for merging. -/
structure Partial (G : Map V) (s : Finset V) (l : List (Dart V)) (R : Endo V) : Prop where
  nodup : l.Nodup
  inside (d) : d ∈ l → d.1 ∈ s
  used (d : Dart V) : d.1 ∈ s → d ∉ l → (G.flip d).1 ∈ s ∧ G.flip d ≠ d
  agree (x) (d : Dart V) : d.1 ∉ s ∨ d ∈ l → R x d = x d
  neg (x) (d) : x (G.flip d) = - x d → R x (G.flip d) = - R x d
  sum (x) : (l.map x).sum = 0 → ∀ v ∈ s, ∑ p, R x (v,p) = 0
  areas (x y) (hx : (l.map x).sum = 0) (hy : (l.map y).sum = 0) :
    ∑ v ∈ s, vertexArea (pair (R x) (R y)) v = area (l.map (pair x y))


end Route

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map

/-! ## Contraction lemma

For the sparse-minor bound we need a linear version of patch replacement,
where each patch is collapsed to a single high-valence vertex. A low rank
bound (`Limited`) passes to the contracted graph with an appropriate choice
of cyclic words. -/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

variable {V I : Type}

def LowRank [Fintype I] (l : I → List I) (k : ℕ) : Prop :=
  ∃ r : (I → I → ℚ) →ₗ[ℚ] (Fin k → ℚ), ∀ (x y : I → I → ℚ),
    Skew x → Skew y → Balanced l x → Balanced l y → r x = 0 →
    ∑ i, area ((l i).map (pair (x i) (y i))) = 0

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Minor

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
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarProject
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Projections of soup languages

A projection is a map forgetting some of the information on a record. It
maps balanced configurations upstairs to balanced configurations downstairs.
Fibers can therefore be studied over one fixed panel. An equivalence criterion
is unique liftability, which simplifies annotation by deterministic certificates.
We apply this in particular to "decks": knits with an extra layer of
numerical states.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

variable {b : ℕ} {D : Type}

/-! ## Economical coding of sockets -/

namespace Kit

/-- Trim the alphabet to keys used on some record. -/
def trim (U : Kit b D) : Kit b D := by
  let key (z : U.R × Port × Bool) :=
    if z.2.2 then (U.sock z.1 z.2.1).1 else (U.sock z.1 z.2.1).2
  let snd (p : Socket (Set.range key)) : Socket U.K := (p.1,p.2)
  refine { U with
    K := Set.range key
    sock := fun r i => (⟨_,⟨(r,i,true), rfl⟩⟩, ⟨_,⟨(r,i,false), rfl⟩⟩)
    sound := ?_
  }
  intro V _ hne G f hm hr
  have hm' : G.Match (onPorts U.sock f) := fun d => congrArg snd (hm d)
  obtain ⟨hi,hp⟩ := U.sound hne G f hm' hr
  exact ⟨fun _ _ h => hi (congrArg snd h), hp⟩

instance instFiniteKTrim (U : Kit b D) : Finite U.trim.K := Set.finite_range _

theorem same_trim (U : Kit b D) : SameMatches U.sock U.trim.sock := by
  intro _ _ _ _
  simp [trim, Prod.ext_iff, Subtype.ext_iff]

def trimRefines (U : Kit b D) : U.trim.Refines U where
  forget := id
  terminal _ := rfl
  bit _ := rfl
  charge _ := rfl
  heat _ := rfl
  compatible := fun h => U.same_trim.mpr h
  wt _ := rfl
  bijective _ := by
    apply Knit.Proj.bijective_cfg
    intro W _ G f _ hm
    refine ⟨f, ⟨(fun _ => rfl), (SameMatches.match_iff U.same_trim).mp hm⟩, fun g hg => ?_⟩
    exact funext hg.1

end Kit
/-! ## Numerical layers -/

/-! ## Disintegration over projected configurations -/

open Classical

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_GrammarZipper
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Programming assemblies of windows

We have a collection of connected windows with sockets on their boundaries.
We want to assemble windows (allowing repeated copies) subject to boundary
balance. This can itself be done in a soup language. Turn each window into
many records (one per vertex); we program the sockets so that every window
necessarily appears as a unit.

We prove:

* Pack the records of given window types, with multiplicity; if boundary balance
  holds, choose a wiring on boundaries, glue, and match all sockets.
* Conversely every balanced multiset is of this form.
* If moreover one doesn't repeat a window type, and boundary sockets are
  injective, then so are all sockets.

We also factor a configuration's numerical weight over a glued family.

These are abstract formulations of the "zipper" for diagonal compression.
See `Replace` for application to windows substituting for others in a disk.
-/

section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Function

variable {K X V W I : Type} {b : ℕ}

/-! ### Factorization of numerical values -/

namespace Window

variable {k : I → ℕ} (w : ∀ i, Window b (k i))

namespace Boundary

variable {φ : Stubs k → Stubs k} {l : ℕ}

def get (y : Boundary φ l) (i : I) (s : Fin (k i)) := y.msg ⟨i,s⟩

def code (φ : Stubs k → Stubs k) (l : ℕ) :
    Boundary φ l ↪ (Stubs k → Socket (Fin (2^l))) where
  toFun y s := (⟨_,(y.small s).1⟩,⟨_,(y.small s).2⟩)
  inj' := by
    intro y z h
    exact Boundary.ext <| funext fun s => congrArg
      (fun p : Socket (Fin (2^l)) => (p.1.val,p.2.val)) (congrFun h s)

instance instFintypeOfFinite [Finite I] : Fintype (Boundary φ l) := by
  letI : Finite (Boundary φ l) := Finite.of_injective _ (code φ l).injective
  exact Fintype.ofFinite _

end Boundary

open Classical

end Window

/-! ### Terminal and cost statistics on assemblies -/

/-! ### Counting soups and tuples of soups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Soup
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The two description formats for scalar expressions in the diagonal

* `Host`: contraction with a uniform tensor at each processor of
  a hypercube, thick cable on each edge, with a weighted sum over "pins".
* `Soup`: weighted enumeration of multisets of rows subject to
  additive global constraints, called "charges". (For instance,
  balancing message sends/receives.)

Both compute a scalar given the same external `Input`. This file
defines the formats and their semantics; complexity constraints on
formats are given separately.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Soup

variable {s : Scale} (S : Soup s)

/-- `pinCounts x i` collects coefficients (net signed counts) at exponent `-i`. -/
def pinCounts (x : s.Input) (i : ℕ) : ℤ :=
  ∑ᶠ m : S.Config x, if S.exponent m.val = -(i : ℤ) then S.weights m.val else 0

end Soup

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_Host
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The diagonal host (specification)

Ultimately any simple host would be compressible by a soup (given the
contradiction hypothesis of the tensor lower bound). Here we specify the
converse half of the diagonal: a single host universal enough to simulate
any such soup, and add one. More precisely given a soup there are input
bits (encoding local challenge tables for this soup) such that the host
has the same value plus one — where the soup is run on **the very same input**.

Construction outline:

* The host checks assignments of packed slots to processors.
* Additive charges check not only the simulated soup conditions but also
  permission for slot data according to the input bits. All these conditions
  are checked by distributed sorting.
* Permission tables will suffice: we can translate each simulated soup
  into a suitable table, using the local bit budget to keep the table index short.

This is a variant of the linked-processor universal simulation in the
stabilizer-rank reference. We go directly by local checking of trace
data (no general machine model).
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

/-- Diagonalizing host specification. -/
def HostDiagonal : Prop :=
  ∀ s : Scale, ∃ F : Host s, F.Fast ∧
    ∀ S : Soup s, S.SmallB → S.FastB → ∃ x, F.val x = 1 + S.val x

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_HostCargo
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Distributed cargo check

Each site fields a block of letters: signed amounts addressed to named
addresses. A global condition ("fit") asks, for each address, that the
total addressed to it is at most its threshold (0 or 1).

Certificate: traces. Sort all letters by address. For each segment of
equal-address letters, take the running sum (the certificate includes
these accumulator values). Shift a copy of this array by one to enable
local checking of

* correspondence with the sorted array;
* accumulator recurrence, including resets;
* bound at each segment end.

We prove this works with unique witnesses, a small enough certificate,
and a cheap local predicate. Later this will check global additive conditions
in the signed count computed by our host.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec
variable (s : Scale)

variable {s}

instance instFiniteLetter (s : Scale) : Finite (Letter s) := (letterCodec s).finite_dom


/-! ## Complexity -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_HostPacket
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packets and plans

We define a universal signed count for the diagonalizing host.

* A packet will, in a simulation, stand for a row of the simulated soup,
  or blank, or an exterior contribution (the use of an input bit in the soup).
  Accordingly it can carry a label, a weight, three special amounts and an
  array of contributions to the charges.
* A plan is one site's block of ordinary packets, with one additional exterior
  packet. In the count we sum over assignments of plans to sites. We ask
  that the distributed array of ordinary packets be sorted (thus summing
  effectively over multisets) and that the special and charge totals satisfy
  the constraints at their addresses.
* Additionally we require that each packet be **permitted**, according
  to the input bits (which will describe the soup). By the pair lifting
  identity this looks like:
   - The packet consists of the data listed above (the payload), and a script.
   - There is a list of requests depending on this packet and (if exterior)
     the actual site's input data. The requests ask that specific input bits
     be true. The packet is permitted if all its requests are honored.
   - For a given soup we will choose input bits such that the permitted
     packets are in bijection with the options in the simulation.
* Here we also show that all these checks on plans except the sorting amount
  to **one cargo check** on blocks of letters computed cheaply by the sites.
  To incorporate requests, use additive scores on input bits.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host

set_option exponentiation.threshold 6000

open Codec

variable (s : Scale)

instance instFinitePacket : Finite (Packet s) := (packetCodec s).finite_dom

set_option maxRecDepth 4000000 in
theorem fast_packet (w : ℕ) : (packetCodec s).Fast w (s.B (10^710)) :=
  let hs := fast_pi_fin (testBudget s) (fast_word_fin w (arityGate s))
  (((fast_payload s w).prod hs).equiv (packetEquiv s)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))
    (nat_lit 1) (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 615) (instOfNatNat (nat_lit 615))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.testBudget s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid)))
    (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 700) (instOfNatNat (nat_lit 700))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.arityGate s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@OfNat.ofNat Nat (nat_lit 30000) (instOfNatNat (nat_lit 30000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 30000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk
    (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 30000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s
    (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030000)
    (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 710) (instOfNatNat (nat_lit 710))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
    (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

abbrev planCodec : Codec (Plan s) :=
  pi fun _ => packetCodec s

variable {s}

def weight (u : Plan s) : ℤ :=
  ∏ a, (u a).body.wt.val

def weights (v : Plans s) : ℤ :=
  ∏ p, weight (v p)

/-! ## Casting admissibility (except sorting) as cargo -/

/-! ## Complexity -/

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

set_option maxRecDepth 4000000 in
def pin (i : s.Pin) : Amt s := ⟨i.val, by
  rw [Int.natAbs_natCast]
  exact i.isLt.le.trans (by 
                              exact (@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (Nat.pow (nat_lit 2) (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.D s) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.N s) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_N s)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_hi s (nat_lit 1) (nat_lit 0) (@Eq.refl Bool Bool.true)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 0)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_two Bool.true (Nat.add (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2))) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (Nat.le_refl (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 2)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))))) (@Nat.le_trans (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s)) (@Nat.le_of_lt (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)))) (Nat.pow (nat_lit 2) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)))) (@OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.two_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_pow s Bool.false (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.span s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.L_lit_lo s (nat_lit 2) (nat_lit 1) (@Eq.refl Bool Bool.true)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 610) (instOfNatNat (nat_lit 610))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))))))⟩

/-! ## Complexity -/

/-! ## Input and packet correspondence -/

namespace Session

variable {S}

abbrev Tape (A : Soup s) := Block (s.L + qh s) (Option A.Row)

open Recut

/-! ## Checking the count -/

/-! ## Matching counts -/

end Session
end Sim

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchNetwork
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Network

variable {V W : Type}

abbrev msg (A : Network V) : A.States → Dart V → Signal := LocalRule.messages A.rule

structure Legal (A : Network V) (l : List (Dart V)) (s : A.States)
    (x : List Signal) : Prop where
  flip (d) (hd : d ∉ l) : A.msg s (A.graph.flip d) = (A.msg s d).swap
  boundary : l.map (A.msg s) = x

open Classical in
def eval (A : Network V) (l : List (Dart V)) (x : List Signal) : ℤ :=
  ∑ᶠ s, if A.Legal l s x then A.weight s else 0

/-! ## Grafting -/

/-! ## Becoming a piece -/

variable (A : Network V)

def rename (e : V ≃ W) : Network W :=
  ⟨A.graph.rename e, A.rule ∘ e.symm⟩

end Network
end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchDecoder
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {d : ℕ}

/-- A table with output index of bit width `d`, realized on a list of inputs. -/
def Decoder (l : List (Fin s)) (M : Bdy w s → Label d → ℤ) : Prop :=
  ∃ (V : Type) (_ : Finite V) (A : Network V) (p : Dart V) (t : List (Dart V)),
    A.Good (p::t) ∧
    (∀ v, (A.rule v).Small (3*d + 2*w)) ∧
    (∀ a, A.msg a p ∈ Set.range (@diag d)) ∧
    t.length = l.length ∧
    Nat.card V + 1 ≤ 2*l.length ∧
    ∀ x i, A.eval (p::t) (diag i :: l.map (encode x)) = M x i

/-! ## Cut compression -/

def Thin (τ : Bdy w s → ℤ) (d : ℕ) (l : List (Fin s)) : Prop :=
  ∃ (rep : Label d → Bdy w s) (M : Bdy w s → Label d → ℤ),
    Decoder l M ∧ ∀ x z, τ (splice l x z) = ∑ i, τ (splice l (rep i) z) * M x i

variable {τ : Bdy w s → ℤ}

def Piece.small (t : Piece s) (b : ℕ) : Prop := ∀ v, (t.rule v).Small b

def Piece.term (t : Piece s) (x : Bdy w s) : ℝ := (2:ℝ)^t.e * (t.eval (encode x) : ℝ)

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PatchStraighten
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Straightening

Induct on energy / strand chunk size. Each uncrossing step
calls the crossing rule at a prescribed precision, then applies the
induction at higher precision chosen to absorb both term count and
height. This yields the pre-clipping approximation by narrow pieces,
without exponent bounds.
-/

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch

/-! ## Precision calculus -/

open Filter

namespace Polygon

open Crossing

variable {N w s k C B : ℕ}

def Approx (P : Polygon N w s) (n d : ℕ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (t : I → Piece s),
    Fintype.card I ≤ 2^d ∧
    (∀ i, (t i).small (1000*w)) ∧
    ∀ x, Almost n (P.eval x) (∑ i, (t i).term x)

end Polygon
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

def Piece.masked (t : Piece s) : Piece s :=
  { t with rule := mask w t.rule t.leg }

end mask

end Patch

open Patch Filter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SocketCharge
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.mem_arcs _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

theorem sum_pulse [DecidableEq K] (s : Multiset (Socket K)) (k : Socket K) :
    (s.map pulse).sum k = (s.count k : ℤ) - s.count k.swap := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih,
      Multiset.count_cons, Multiset.count_cons]
    have h : k = j.swap ↔ k.swap = j := by
      rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
    simp only [pulse, Pi.add_apply, postAt_apply, h]
    split_ifs <;> omega

theorem sum_socketCharge (sock : X → Port → Socket K) (m : Multiset X) :
    (m.map (socketCharge sock)).sum = ((sockets sock m).map pulse).sum := by
  simp only [socketCharge, sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind,
    Multiset.sum_tab]
  rfl

theorem socketCharge_le_iff (sock : X → Port → Socket K) (m : Multiset X) :
    (∀ k, (m.map (socketCharge sock)).sum k ≤ 0) ↔ Bal sock m := by
  simp_rw [sum_socketCharge, sum_pulse, sub_nonpos, Int.ofNat_le]
  rw [Bal, inBal_count]
  exact ⟨fun h k => le_antisymm (by simpa using h k.swap) (h k), fun h k => (h k).ge⟩

/-! ## Sparsity across groups -/

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseALoom
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Knit.exposes_tab _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_cable _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.ask_early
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

abbrev Config (x : s.Input) := {m // L.Valid x m}

def val (x : s.Input) : ℝ := ∑ᶠ m : L.Config x, L.term m.val

def Regular : Prop :=
  ∀ x m, L.Valid x m →
    ∃ (V : Type) (_ : Finite V) (f : V → L.R) (G : Map V),
      Multiset.tab f = m ∧ L.Neat G f

/-! ## The corresponding soup

This soup is parameterized by the specific separator scheme and
the encoding of vertex labels as bounded names. -/

structure CutParams where
  sep : MesoScheme s
  name : L.R ↪ Fin s.mesoNames

namespace CutParams

variable {L} (P : CutParams L)

abbrev Alphabet := P.sep.alphabet

abbrev Color := L.R × P.Alphabet

def good (e : Env P.Color) : Prop :=
  L.test (e.map Prod.fst) ∧
    P.sep.test (e.map fun a => (P.name a.1, a.2))

abbrev Row := {e : Env P.Color // P.good e}

def base (r : P.Row) : L.R := r.val.self.1

def key (r : P.Row) : Fin s.mesoNames :=
  P.sep.key r.val.self.2

def sock (r : P.Row) := r.val.sock

end CutParams

namespace CutParams

variable {L} (P : CutParams L)

abbrev soup : Soup s where
  Row := P.Row
  Coord := Receipt s ⊕ (L.D ⊕ Socket (Dart P.Color))
  Key := Fin s.mesoNames
  charge r := Sum.elim (L.money (P.base r)) (Sum.elim (L.charge (P.base r)) (socketCharge P.sock r))
  extCharge p b := Sum.elim (ticket (-1) (p,b)) 0
  threshold _ := false
  exp := L.exp ∘ P.base
  weight := L.weight ∘ P.base
  weight_bound _ := L.weight_bound _
  cap := s.loomCap
  key := P.key

end CutParams

/-! ## Charges -/

theorem money_le_iff (x : s.Input) (m : Multiset L.R) :
    (∀ r, (m.map L.money).sum r + ∑ p, ticket (-1) (p,x p) r ≤ 0) ↔ L.Inputs x m := by
  have ext (r : Receipt s) :
      ∑ p, ticket (-1) (p,x p) r =
        ((Multiset.tab fun p => (p,x p)).map (ticket (-1))).sum r := by
    rw [Multiset.map_tab, Multiset.sum_tab, Finset.sum_apply]
  simp only [sum_money, ext, Receipt, Prod.forall, sum_ticket, Inputs]
  constructor
  · intro h
    exact Multiset.ext.mpr fun a => by
      have h₁ := h true a.1 a.2
      have h₂ := h false a.1 a.2
      simp at h₁ h₂
      omega
  · rintro h (_|_) a <;> rw [h] <;> simp

namespace CutParams

variable {L} (P : CutParams L)

theorem soup_charges (m : Multiset P.Row) :
    P.soup.charges m =
      Sum.elim ((m.map P.base).map L.money).sum
        (Sum.elim ((m.map P.base).map L.charge).sum (m.map (socketCharge P.sock)).sum) := by
  rw [Soup.charges, Multiset.map_map, Multiset.map_map]
  induction m using Multiset.induction_on with
  | empty => funext c; rcases c with _ | _ | _ <;> rfl
  | cons r m ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, ih]
    funext c; rcases c with _ | _ | _ <;> rfl

theorem soup_exponent (m : Multiset P.Row) :
    P.soup.exponent m = ((m.map P.base).map L.exp).sum := by
  rw [Multiset.map_map]
  rfl

theorem soup_valid_iff (x : s.Input) (m : Multiset P.Row) :
    P.soup.Valid x m ↔ L.Checks x (m.map P.base) ∧ Bal P.sock m := by
  have c :
      (∀ a, P.soup.charges m a + ∑ p, P.soup.extCharge p (x p) a ≤
        (P.soup.threshold a).toNat) ↔
      L.Inputs x (m.map P.base) ∧
        (∀ d, ((m.map P.base).map L.charge).sum d ≤ 0) ∧ Bal P.sock m := by
    rw [P.soup_charges]
    simp only [soup, Sum.forall, Sum.elim_inl, Sum.elim_inr, Bool.toNat_false,
      Nat.cast_zero, Pi.zero_apply, Finset.sum_const_zero, add_zero, money_le_iff,
      socketCharge_le_iff]
  constructor
  · rintro ⟨size, lo, hi, charge⟩
    rw [P.soup_exponent] at lo hi
    obtain ⟨i,u,b⟩ := c.mp charge
    exact ⟨⟨i, u, by rw [Multiset.card_map]; exact size, lo, hi⟩, b⟩
  · rintro ⟨⟨i,u,size,lo,hi⟩,b⟩
    rw [Multiset.card_map] at size
    rw [← P.soup_exponent] at lo hi
    exact ⟨size, lo, hi, c.mpr ⟨i,u,b⟩⟩

/-! ## Correspondence of configurations -/

def label (r : P.Row) : P.Alphabet := r.val.self.2

def Certified (G : Map V) (f : V → L.R) (c : V → P.Alphabet) : Prop :=
  ∀ v, P.sep.test (G.env (fun u => (P.name (f u), c u)) v)

variable {P} {r : V → P.Row} {G : Map V} {f : V → L.R}

theorem of_match (hg : G.Match (onPorts P.sock r))
    (hf : ∀ v, P.base (r v) = f v) :
    (∀ v, (r v).val = G.env (fun u => (f u, P.label (r u))) v) ∧
      L.Woven G f ∧ P.Certified G f (P.label ∘ r) := by
  have he (v : V) : (r v).val = G.env (fun u => (f u, P.label (r u))) v := by
    simpa only [← hf] using! (Map.match_env (e := fun u => (r u).val)).mp hg v
  have hb (v : V) : P.good (G.env (fun u => (f u, P.label (r u))) v) := by
    rw [← he]
    exact (r v).property
  exact ⟨he, fun v => (hb v).1, fun v => (hb v).2⟩

variable {x : s.Input}

theorem flatten_valid {m : Multiset P.Row} (h : P.soup.Valid x m) :
    L.Valid x (m.map P.base) := by
  obtain ⟨W,_,g,rfl⟩ := Multiset.exists_tab m
  obtain ⟨checks,bal⟩ := (P.soup_valid_iff ..).mp h
  obtain ⟨H,hH⟩ := bal_tab.mp bal
  exact ⟨checks, W, _, _, H, (Multiset.map_tab ..).symm, (of_match hH (fun _ => rfl)).2.1⟩

def flatten (P : CutParams L) (m : P.soup.Config x) : L.Config x :=
  ⟨m.val.map P.base, flatten_valid m.property⟩

end CutParams

/-! ## Sparsity -/

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseASpeed
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

namespace Loom

variable {s : Scale}

local notation "w" => s.mesoWidth
local notation "k" => s.loomBudget

structure Fast (L : Loom s) (row : Codec L.R) : Prop where
  dim : Nat.card L.D ≤ s.B 1
  row_fast : row.Fast w k
  test : Test w row.env.src k L.test
  mark : Bit w row.src k L.mark
  label : (Soup.inputCodec s).Easy w row.src k L.label
  weight : Digits w row.src k L.weight
  exp : Digits w row.src k L.exp
  exp_small (r) : (L.exp r).natAbs ≤ 2^k
  charge (d) : Digits w row.src k (fun r => L.charge r d)
  charge_small (r d) : (L.charge r d).natAbs ≤ 2^k

end Loom

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseA
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# First compression on the host

Combine the constructions of this folder to compress the local host
tensors, wire the kits at the specified inputs/cables/pins, and produce
a soup with mesoscopic grouping sparsity.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace PhaseA

open Classical

variable {s : Scale}

set_option exponentiation.threshold 6000

abbrev Comp (slab : Slab s.arity) :=
  Grammar.Compression s z 100 (fun _ : Unit => slab)

variable {slab : Slab s.arity} (c : Comp slab)

abbrev bus : Bus s where
  D := c.D
  kit := c.kit ()
  gate := c.costGate

def Works (slab : Slab s.arity) (F : Host s) : Prop :=
  ∀ u, slab.value (s.ask u) = F.run u

end PhaseA

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseBProfile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable [LinearOrder C]

namespace Sorted

variable {f : Fin n → C × Signed b}

theorem read (hf : Sorted f) (i : Fin n) :
    summary f (f i).1 = (f i).2.val := by
  have h := hf.2.injective
  simp only [summary, Finset.sum_apply, postAt_apply]
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [ite_eq_left rfl]
  · exact fun j _ hji => ite_eq_right fun e => hji (h e.symm)

end Sorted

end Sparse

/-! ## Public summary coordinates -/

variable (s : Scale)

structure Starter extends Soup s where
  small : toSoup.SmallA
  data : toSoup.FastData (width s) (fuel s)

namespace Starter

variable {s} (A : Starter s)

abbrev Public := A.Coord ⊕ Extra

def publicRow (r : A.Row) : A.Public → ℤ :=
  Sum.elim (A.charge r) (extra 1 (A.exp r) (- A.exp r))

def offsets : Extra → ℤ :=
  extra (- A.cap) 0 (- s.D)

def publicExt (p : s.pid) (b : Bool) : A.Public → ℤ :=
  Sum.elim (A.extCharge p b) (once s A.offsets p)

def publicThreshold : A.Public → Bool :=
  Sum.elim A.threshold (fun _ => false)

def hot : A.Public := .inr (some true)

/-- Test a public summary against the exterior data. -/
def Admits (x : s.Input) (q : A.Public → ℤ) : Prop :=
  ∀ a, q a + ∑ p, A.publicExt p (x p) a ≤ (A.publicThreshold a).toNat

abbrev publicSum := Jobs.total A.publicRow

/-! ## Profiles -/

abbrev Packet := A.Public × Signed (amountFuel s)
abbrev Job := Capsule A.Key A.Packet (packetLimit s)
abbrev Profile := Finset A.Job

def summary (j : A.Job) : A.Public → ℤ := Sparse.summary j.packets
def net (p : A.Profile) : A.Public → ℤ := ∑ j : p, A.summary j.val
def temperature (p : A.Profile) := A.net p A.hot

structure Allowed (x : s.Input) (p : A.Profile) : Prop where
  distinct : Jobs.Distinct Capsule.key p
  volume : Capsule.volume p ≤ quota s
  admits : A.Admits x (A.net p)

abbrev publicCodec : Codec A.Public :=
  A.data.coord.sum Codec.bool.option

abbrev packetCodec : Codec A.Packet :=
  A.publicCodec.prod (Codec.signed _)

/-! ## Executions

At each job, a sorted vector of rows with this key, presenting
exactly this job's summary. The job packets themselves must be canonically
sorted (and have nonzero amounts). These checks are private to one job.
-/

abbrev Vec := Fin (block s) → Option A.Row

def Sorted (j : A.Job) : Prop :=
  letI := A.publicCodec.order
  Sparse.Sorted j.packets

def Ordered (v : A.Vec) : Prop :=
  letI := A.data.row.option.order
  Monotone v

def Pure (k : A.Key) (v : A.Vec) : Prop :=
  ∀ r ∈ contents v, A.key r = k

def Pass (j : A.Job) (v : A.Vec) : Prop :=
  A.Sorted j ∧ A.Ordered v ∧ A.Pure j.key v ∧
    A.publicSum (contents v) = A.summary j

abbrev State (j : A.Job) := {v // A.Pass j v}

def emit (j : A.Job) (v : A.State j) := contents v.val

/-! ## Factorization of the starting value -/

def factor (j : A.Job) : ℤ :=
  ∑ᶠ v : A.State j, A.weights (A.emit j v)

end Starter

/-! ## Encoding budget and profile entropy -/

variable {s}

namespace Starter

variable (A : Starter s)

set_option maxRecDepth 4000000 in
theorem public_fast : A.publicCodec.Fast (width s) (s.B (10^210)) :=
  (A.data.coord_fast.sum Codec.fast_bool.option).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))))) (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 6)) (nat_lit 6) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (nat_lit 3) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1)))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 5) (instOfNatNat (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 5))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 5)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem packet_fast : A.packetCodec.Fast (width s) (s.B (10^225)) :=
  (A.public_fast.prod (Codec.fast_signed _)).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 9)) (nat_lit 9) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 8) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 210) (instOfNatNat (nat_lit 210))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s)) (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 7)) (nat_lit 7) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_mul s Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.amountFuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 7) (instOfNatNat (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 7))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 220) (instOfNatNat (nat_lit 220))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 37) (instOfNatNat (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 37))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 37)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 10)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

set_option maxRecDepth 4000000 in
theorem pair_fast : (A.data.key.prod A.packetCodec).Fast (width s) (tape s) :=
  (A.data.key_fast.prod A.packet_fast).mono ((@Nat.le_trans (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (@HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225)))))) (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 2)) (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_add s Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (nat_lit 1) (nat_lit 1) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.fuel s) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 200) (instOfNatNat (nat_lit 200))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 225) (instOfNatNat (nat_lit 225))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_trans Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 1))) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 1)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut.tape s) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 3)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (@OfNat.ofNat Nat (nat_lit 10) (instOfNatNat (nat_lit 10))) (@OfNat.ofNat Nat (nat_lit 230) (instOfNatNat (nat_lit 230))))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000))))))

/-- Serialize the key again for each packet, padding with zeros. -/
def word (k : A.Key) (p : A.Packet) : Fin (tape s) → Bool :=
  let c := A.data.key.prod A.packetCodec
  c.patch (c.intoFin A.pair_fast.len_le) (k, p)

def bits (j : A.Job) (t : Terminals j.index) : Bool :=
  let sb := (terminal _).symm t
  A.word j.key (j.packets sb.1) sb.2

end Starter

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseBSlabs
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

namespace Starter

variable (A : Starter s)

/-! ## Slab inputs -/

abbrev Field (n : Index s) := A.Key × (Slots n → A.Packet)
abbrev Guess (n : Index s) := A.Field n × A.Vec

variable (n : Index s)

abbrev codec : Codec (A.Guess n) :=
  (A.data.key.prod (.pi fun _ => A.packetCodec)).prod (.pi fun _ => A.data.row.option)

def job (g : A.Guess n) : A.Job := ⟨g.1.1, n, g.1.2⟩

def lab (g : A.Guess n) : Terminals n → Bool :=
  A.bits (A.job n g)

def wt (g : A.Guess n) : ℤ :=
  if A.Pass (A.job n g) g.2 then A.weights (contents g.2) else 0

/-! ## Canonical formatting -/

/-! ## Summary check

A zero test on one big collection of sparse emissions:
those from all rows minus those from all packets.
-/

/-! ## Grid compilation -/

end Starter

/-! ## The compressed stage -/

structure Stage (A : Starter s) where
  S : (n : Index s) → Slab (terminals n)
  spec (j : A.Job) : (S j.index).value (A.bits j) = A.factor j
  C : Grammar.Compression s recutIndex 10000 S

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev kit (n : Index s) := E.C.kit n
abbrev gate := E.C.costGate

def bundle (p : A.Profile) : ℝ :=
  bundleValue (fun j : p => E.kit j.val.index) E.gate
    (fun j => A.bits j.val) (A.temperature p)

def value (x : s.Input) : ℝ :=
  ∑ᶠ p : {p // A.Allowed x p}, E.bundle p.val

/-! ## Exposing the grammar executions inward of bundle value -/

abbrev State (j : A.Job) := (E.kit j.index).Cfg (A.bits j)

def cost (p : A.Profile) (v : Jobs.Choices E.State p) :=
  ∑ j : p, (E.kit j.val.index).cost (v j).rows

def Accept (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.Accept (A.temperature p) (E.cost p v)

def exponent (p : A.Profile) (v : Jobs.Choices E.State p) :=
  E.gate.exponent (A.temperature p) (E.cost p v)

def term (p : A.Profile) (v : Jobs.Choices E.State p) : ℝ :=
  (2:ℝ) ^ E.exponent p v *
    ((∏ j : p, (E.kit j.val.index).weight (v j).rows : ℤ) : ℝ)

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseBRows
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Encoding a compressed job execution by a multiset of rows

At a worker (given by the key and capsule length), we have a kit.
Rows are kit records, with one extra packet field. On a successful
kit execution, packets decorate designated terminal records, one
per slot (all other packet fields are blank). Each of these terminals
also acts as an **anchor**, enforcing consistency of *all* exposed
bits in its slot with the encoding of its key and packet.

Here we give additive charges for verifying an individual worker,
and prove faithful encoding and decoding (`Stage.emit`,
`Stage.faithful`, `Stage.decode`).

We keep the row structure flat so that the eventual variable-length
libraries, with a huge number of workers, will still have fast
*per-row* descriptions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

variable {s : Scale}

/-- Anchor position in every slot. -/
def first (s : Scale) : Fin (tape s) := ⟨0, s.B_pos _⟩

namespace Starter

variable (A : Starter s)

abbrev Worker := A.Key × Index s
def worker (j : A.Job) : A.Worker := (j.key, j.index)

def blank : A.Packet := (A.hot, ⟨0, Nat.zero_le _⟩)

end Starter

namespace Stage

variable {A : Starter s} (E : Stage A)

abbrev Tile := Σ n, (E.kit n).R
abbrev Color := Σ n, (E.kit n).K

def tileBit (t : E.Tile) := (E.kit t.1).bit t.2

def label (t : E.Tile) :=
  ((E.kit t.1).terminal t.2).map (terminal _).symm

def slot (t : E.Tile) : Slots t.1 := (E.label t).elim 0 Prod.fst

def position (t : E.Tile) := (E.label t).map Prod.snd

def Anchor (t : E.Tile) := E.position t = some (first s)

/-- Flattened row codec domain, before checking decoration off anchor. -/
abbrev Raw := (A.Key × E.Tile) × A.Packet
def Allowed (r : E.Raw) := ¬ E.Anchor r.1.2 → r.2 = A.blank

abbrev Row := {r // E.Allowed r}

def key (r : E.Row) := r.val.1.1
def tile (r : E.Row) := r.val.1.2
def packet (r : E.Row) := r.val.2
def tag (r : E.Row) : A.Worker := (E.key r, (E.tile r).1)

def decorate (j : A.Job) (r : (E.kit j.index).R) : E.Row :=
  let t : E.Tile := ⟨j.index, r⟩
  ⟨((j.key, t), if E.Anchor t then j.packets (E.slot t) else A.blank), fun h => ite_eq_right h⟩

def emit (j : A.Job) (v : E.State j) : Multiset E.Row :=
  v.rows.map (E.decorate j)

/-! ## Reading fields off terminal records -/

variable {n : Index s}

/-! ## Token check

A token coordinate asks for a slot, position and bit value.
Charge +1 at the terminal for that position if exposing that bit;
subtract 1 at the slot's anchor if that is the expected bit.
After knitting, this enforces equality of all exposed and expected bits.
-/

abbrev Query (s : Scale) := Fin (tape s) × Bool
abbrev Token (s : Scale) := Index s × Query s

def addressEmb (n : Index s) : Slots n ↪ Index s := Fin.castLEEmb n.isLt

def address (t : E.Tile) := addressEmb _ (E.slot t)

def ballot (r : E.Row) (q : Query s) : ℤ :=
  (if E.position (E.tile r) = some q.1 then vote q.2 (E.tileBit (E.tile r)) else 0) -
  (if E.Anchor (E.tile r) then vote q.2 (A.word (E.key r) (E.packet r) q.1) else 0)

def token (r : E.Row) (q : Token s) : ℤ :=
  if q.1 = E.address (E.tile r) then E.ballot r q.2 else 0

def TokensPass (m : Multiset E.Row) :=
  ∀ q, Jobs.total (fun r => E.token r q) m ≤ 0

/-! ## Checking the knitting, on padded colors -/

def tint (n : Index s) (o : Socket (E.kit n).K) : Socket E.Color :=
  (⟨n, o.1⟩, ⟨n, o.2⟩)

def socket (t : E.Tile) (p : Port) :=
  E.tint _ ((E.kit t.1).sock t.2 p)

def root (t : E.Tile) : ℤ :=
  if (E.kit t.1).terminal t.2 = some ⟨0, (E.kit t.1).pos⟩ then 1 else 0

abbrev roots := Jobs.total (fun r => E.root (E.tile r))

abbrev Balanced := Bal (E.socket ∘ E.tile)

variable {V : Type} [Fintype V]

/-! ## Combining local checks -/

abbrev Local := Socket E.Color ⊕ Token s

def check (r : E.Row) : E.Local → ℤ :=
  Sum.elim (socketCharge (E.socket ∘ E.tile) r) (E.token r)

def Good (m : Multiset E.Row) :=
  ∀ c : E.Local, Jobs.total (fun r => E.check r c) m ≤ 0

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_PhaseBOutput
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Kit.instFiniteKTrim _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Second cut of the tensor diagonal: assembling the smaller soup

The public coordinates, gate dimensions and volume check are
global. The root count check is local to a key. All remaining checks
are local to a worker, i.e. key and packet count.

This file constructs the output soup `Stage.output`, and proves
its value is exactly the sum of compressed bundle values. The
re-indexing lemma is `Jobs.Faithful.tally`: the heart here is the
iff for validity at each aggregate (`aggregate_valid`) and the
ability to read out a kit execution in each valid worker fiber
(`localize`, using `Rows`).

The second half checks fast local description of this smaller soup;
we finally deduce phase B.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut

open Classical

set_option exponentiation.threshold 6000

/-! ### Row statistics -/

namespace Stage

variable {s : Scale} {A : Starter s} (E : Stage A)

def post (r : E.Row) : A.Public → ℤ :=
  if E.Anchor (E.tile r) then postAt (E.packet r).1 (E.packet r).2.val else 0

def unitCharge (r : E.Row) : ℤ :=
  if E.Anchor (E.tile r) then 1 else 0

def fee (t : E.Tile) := (E.kit t.1).charge t.2

def score (t : E.Tile) := (E.kit t.1).wt t.2

def mix (r : E.Row) (d : E.C.D) (a : ℤ) :=
  E.fee (E.tile r) d + a * E.post r A.hot

abbrev aggregate := Jobs.aggregate E.emit

variable (p : A.Profile) (v : Jobs.Choices E.State p)

/-! ### The soup -/

local instance colorFinite : Finite E.Color := by
  let aux (n) : Finite (E.kit n).K := (E.C.tiny n).finiteKey
  exact inferInstance

abbrev Small := Option E.C.D
abbrev Coord := A.Public ⊕ E.Small ⊕ A.Key ⊕ (A.Worker × E.Local)

def tax (r : E.Row) (d : E.Small) : ℤ :=
  d.elim (E.unitCharge r) (fun a => E.mix r a (E.gate.slope a))

def offset (d : E.Small) : ℤ :=
  - d.elim (quota s : ℤ) E.gate.limit

def perKey (r : E.Row) := postAt (E.key r) (E.root (E.tile r))

def perWorker (r : E.Row) (u : A.Worker × E.Local) :=
  if u.1 = E.tag r then E.check r u.2 else 0

/-- The output rows are the decorated kit records.

Charge components:
* packets posted into the original public coordinates;
* grammar acceptance plus one volume coordinate, with constant offsets supplied
  at the exterior;
* key uniqueness via root count (threshold 1);
* per-worker check charges from `Rows` (threshold zero).

The output exponent adds the packet contribution to the kit fee exponent. -/
abbrev output : Soup s where
  Row := E.Row
  Coord := E.Coord
  Key := A.Key
  key := E.key
  cap := volume s * s.B 1
  charge r := Sum.elim (E.post r)
    (Sum.elim (E.tax r) (Sum.elim (E.perKey r) (E.perWorker r)))
  extCharge a b := Sum.elim (A.publicExt a b) (Sum.elim (once s E.offset a) 0)
  threshold := Sum.elim A.publicThreshold (Sum.elim (fun _ => false)
    (Sum.elim (fun _ => true) (fun _ => false)))
  exp r := E.mix r E.gate.τ 1
  weight r := E.score (E.tile r)
  weight_bound r := (E.kit _).cheap (E.tile r).2

def ChargesOK (x : s.Input) (m : Multiset E.Row) :=
  ∀ c, E.output.charges m c + ∑ a, E.output.extCharge a (x a) c ≤
    (E.output.threshold c).toNat

/-! ### Validity of an aggregate -/

/-! ## Output complexity

Index is *very numerous*, but has very-short encoding; the same
for tiles, colors and local token queries. The key and packet, on
the other hand, may use bit strings much longer than the fan-in
budget, but they interact simply with the local fields.
-/

open Codec

abbrev w (s : Scale) := s.B 30000
abbrev budget (s : Scale) := s.B (10^600)

abbrev rawCodec : Codec E.Raw :=
  (A.data.key.prod (tiny E.Tile)).prod A.packetCodec

abbrev rowCodec : Codec E.Row := E.rawCodec.subtype E.Allowed

abbrev workerCodec (A : Starter s) := A.data.key.prod (tiny (Index s))

abbrev localCodec : Codec E.Local :=
  ((tiny E.Color).prod (tiny E.Color)).sum
    ((tiny (Index s)).prod (tiny (Query s)))

abbrev coordCodec : Codec E.Coord :=
  A.publicCodec.sum ((tiny E.Small).sum
    (A.data.key.sum ((workerCodec A).prod E.localCodec)))

/-! ### Gate fees -/

/-! ### Local checks -/

/-! ### Exterior charges -/

end Stage

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Recut
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorProgress
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Parent.instDecidableChild _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem flood {G : Map V} {s t : V → Prop}
    (hs : (G.induce s).Preconn) (h : ∀ v, s v → t v)
    {x y : Subtype t} (hx : s x) (hy : s y) : (G.induce t).Reach x y := by
  let f : Subtype s → Subtype t := fun v => ⟨v, h _ v.property⟩
  refine (hs ⟨x, hx⟩ ⟨y, hy⟩).map f ?_
  intro d
  by_cases ha : s (G.flip (d.1.val, d.2)).1
  · rw [G.induce_flip_of_pos s d ha]
    have hr := (G.induce t).reach_flip (f d.1, d.2)
    rw [G.induce_flip_of_pos t (f d.1, d.2) (h _ ha)] at hr
    exact hr
  · rw [G.induce_flip_of_neg s d ha]

variable [DecidableEq I] [Fintype V]

variable {G : Map V} {n p : V → I}

variable [Fintype I]

variable {f : I → I} {Q : ℕ}

theorem Step.led (h : Step G p Q f) (hp : Led G n p) :
    Led G n (fun v => f (p v)) := by
  constructor
  · intro i
    let t (v) := f (p v) = i
    have toCenter (x : Subtype t) : ∃ y : Subtype t,
        (G.induce t).Reach x y ∧ p y = i := by
      by_cases hx : f (p x) = p x
      · exact ⟨x, .refl _, hx.symm.trans x.property⟩
      obtain ⟨d, hd, _, hd'⟩ := h.dart hx
      let z : Subtype t := ⟨d.1, (congrArg f hd).trans x.property⟩
      have rz : (G.induce t).Reach x z :=
        flood (hp.part (p x)) (fun _ e => (congrArg f e).trans x.property) rfl hd
      have rz' := (G.induce t).reach_flip (z, d.2)
      rw [G.induce_flip_of_pos t (z, d.2)
        (((congrArg f hd').trans (h.idem _)).trans x.property)] at rz'
      exact ⟨_, rz.trans rz', hd'.trans x.property⟩
    intro x y
    obtain ⟨x', r, he⟩ := toCenter x
    obtain ⟨y', r', he'⟩ := toCenter y

    have hsub : ∀ v, p v = i → t v := fun _ e =>
      (congrArg f (e.trans he.symm)).trans x'.property
    exact r.trans ((flood (hp.part i) hsub he he').trans r'.symm)
  · intro v
    obtain ⟨x, hx⟩ : ∃ x, p x = f (p v) := by
      by_cases he : f (p v) = p v
      · exact ⟨_, he.symm⟩
      · obtain ⟨d, _, _, e⟩ := h.dart he
        exact ⟨_, e⟩
    obtain ⟨w, hw, hw'⟩ := hp.leader x
    exact ⟨w, (congrArg f (hw.trans hx)).trans (h.idem _), hw'.trans hx⟩

/-! ## Iterating -/

theorem iterates (G : Map V) (n : V → I) (hn : Function.Injective n)
    (p : ℕ → V → I) (p0 : p 0 = n) {b Q}
    (hs : ∀ t < 4096*b, ∃ f, Step G (p t) Q f ∧ p (t+1) = fun v => f (p t v))
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    Cut G n (p (4096*b)) a K := by
  have good (t) (ht : t ≤ 4096*b) :
      Led G n (p t) ∧ ∀ i, load G (p t) Q i ≤ 1025^t * (Q*4+1) := by
    induction t with
    | zero =>
      rw [p0, pow_zero, one_mul]
      exact ⟨.base _ _ hn, load_singleton _ _ hn _⟩
    | succ t ih =>
      obtain ⟨ihg, ih⟩ := ih (by omega)
      obtain ⟨f, hf, e⟩ := hs t (by omega)
      rw [e, pow_succ', mul_assoc]
      exact ⟨hf.led ihg, fun i => le_trans (hf.load_le i) (Nat.mul_le_mul_left _ (ih i))⟩
  have reach (t) (ht : t ≤ 4096*b) (i) : load G (p t) Q i ≤ K :=
    ((good t ht).2 i).trans ((Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by decide) ht)).trans hK)
  have led := (good _ le_rfl).1
  refine ⟨led.part, led.leader, fun i => ?_, ?_⟩
  · rw [←vol_card]
    exact le_trans (Nat.le_add_left ..) (reach _ le_rfl i)

  · intro k hk
    have raw (t) (ht : t < 4096*b) :
        Q * G.cross (p t) + 4096 * (Q * G.cross (p (t+1))) ≤
          4096 * (Q * G.cross (p t)) + (Nat.card V + K * k) := by
      obtain ⟨f, hf, e⟩ := hs t ht
      rw [e, ←add_assoc (4096 * (Q * G.cross (p t)))]
      exact hf.progress (good t ht.le).1.part (reach t ht.le) hk
    have bound : Q * G.cross (p (4096*b)) - (Nat.card V + K * k) ≤ Nat.card V := by
      apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos b)
      exact (decay (fun t => Q * G.cross (p t)) _ b raw).trans (calc
        Q * G.cross (p 0) ≤ Q * Nat.card (Dart V) :=
          Nat.mul_le_mul_left _ (Nat.card_le_card_of_injective _ Subtype.val_injective)
        _ = 4*Q * Nat.card V := by
          rw [Nat.card_prod, Nat.card_fin, mul_comm _ 4, ← mul_assoc, mul_comm Q 4]
        _ ≤ 2^b * Nat.card V := Nat.mul_le_mul_right _ hb)
    have := Nat.mul_le_mul_right (G.cross (p (4096*b))) ha
    rw [mul_assoc] at this
    omega

end Separator
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorTree
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_env _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Codec.len_port _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.flip _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_down_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_left_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_right_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.LoomGrid.turn_up_end _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Map.Panel.flip_root _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Patch.Node.mem_legs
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

namespace Parent

variable {M : ℕ}

variable {G : Map V} {root : V → Bool} {p : V → Label M}

theorem Valid.path (h : Valid G root p) (v : V) : Path G root v (depth (p v)) := by
  induction v using (measure (fun v => depth (p v))).wf.induction with
  | h v ih =>
    cases e : root v
    · have step : depth (p v) = depth (p (G.flip (v, (p v).2)).1) + 1 := ((h v).2.2 e).1
      rw [step]
      exact .step (G.adj_flip (v, (p v).2)) (ih _ (Nat.lt_of_succ_le step.symm.le))
    · rw [(h.root_iff v).mp e]
      exact .nil _ e

theorem Path.reached {v : V} {n : ℕ} (hp : Path G root v n) :
    ∃ x, root x = true ∧ G.Reach v x := by
  induction hp with
  | nil x e => exact ⟨x, e, .refl _⟩
  | step a _ ih =>
    obtain ⟨x, e, hx⟩ := ih
    exact ⟨x, e, a.reach.trans hx⟩

theorem Valid.preconn (h : Valid G root p) (hr : ∃! x, root x = true) : G.Preconn := by
  intro x y
  obtain ⟨_, e, hx⟩ := (h.path x).reached
  obtain ⟨_, e', hy⟩ := (h.path y).reached
  obtain rfl := hr.unique e e'
  exact hx.trans hy.symm

theorem Valid.le (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p ≤ q := by
  have d (x) := h.depth_le (hq.path x)
  intro v
  refine ⟨d v, ?_⟩
  cases e : root v
  · apply ((h v).2.2 e).2
    simp only [Map.env_self, Map.env_nbr]
    rw [le_antisymm (d _) (hq.depth_le (h.path _)), le_antisymm (d _) (hq.depth_le (h.path _))]
    exact ((hq v).2.2 e).1
  · exact le_of_eq (((h v).2.1 e).2.trans ((hq v).2.1 e).2.symm)

theorem Valid.unique (h : Valid G root p) {q : V → Label M} (hq : Valid G root q) :
    p = q := le_antisymm (h.le hq) (hq.le h)

theorem exists_valid [Finite V] (hm : Nat.card V ≤ M) (hg : G.Preconn)
    (hr : ∃! x, root x = true) : ∃ p : V → Label M, Valid G root p := by
  classical
  obtain ⟨r, er, _⟩ := hr
  have hex (v) : ∃ n, Path G root v n := by
    refine (hg r v).induct (P := fun v => ∃ n, Path G root v n) ⟨_, .nil _ er⟩ ?_
    rintro x i ⟨n, h⟩
    exact ⟨_, .step (G.adj_flip (x, i)).symm h⟩
  let d (v) := Nat.find (hex v)
  have path (v) : Path G root v (d v) := Nat.find_spec (hex v)
  have zero (v) (e : root v = true) : d v = 0 := Nat.eq_zero_of_le_zero (Nat.find_min' _ (.nil _ e))

  have lip (v) (i) : d v ≤ d (G.flip (v, i)).1 + 1 :=
    Nat.find_min' _ (.step (G.adj_flip (v, i)) (path _))
  have down (v) (e : root v = false) : ∃ i, d v = d (G.flip (v, i)).1 + 1 := by
    have h := path v
    generalize hv : d v = n at h ⊢
    cases h with
    | nil _ ee => simp [e] at ee
    | step a h =>
      obtain ⟨i, rfl⟩ := a
      exact ⟨i, le_antisymm (hv ▸ lip v i) (Nat.succ_le_succ (Nat.find_min' _ h))⟩
  have bound (v) : d v < M := by
    have surj (k) (z) (hk : k ≤ d z) : ∃ x, d x = k := by
      induction z using (measure d).wf.induction with
      | h z ih =>
        rcases hk.eq_or_lt with he | h
        · exact ⟨z, he.symm⟩
        have e : root z = false := Bool.eq_false_iff.mpr fun t => by have := zero z t; omega
        obtain ⟨i, hi⟩ := down z e
        exact ih _ (Nat.lt_of_succ_le hi.symm.le) (by omega)
    choose f hf using fun k : Fin (d v + 1) => surj k v (Nat.le_of_lt_succ k.isLt)
    have h := Nat.card_le_card_of_injective f
      (fun i j e => Fin.ext ((hf i).symm.trans ((congrArg d e).trans (hf j))))
    rw [Nat.card_fin] at h
    exact lt_of_lt_of_le h hm
  have slot (v) : ∃ i : Port,
      (root v = true → i = 0) ∧
      (root v = false → d v = d (G.flip (v, i)).1 + 1 ∧
        ∀ j, d v = d (G.flip (v, j)).1 + 1 → i ≤ j) := by
    cases e : root v
    · let s := Finset.univ.filter fun i => d v = d (G.flip (v, i)).1 + 1
      have h : s.Nonempty := by simpa [s, Finset.Nonempty] using down v e
      refine ⟨s.min' h, by simp, fun _ => ⟨?_, fun j hj => ?_⟩⟩
      · exact (Finset.mem_filter.mp (s.min'_mem h)).2
      · exact s.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
    · exact ⟨0, by simp⟩
  choose slot hs using slot
  exact ⟨fun v => (⟨d v, bound v⟩, slot v), fun v =>
    ⟨lip v, fun e => ⟨zero v e, (hs v).1 e⟩, (hs v).2⟩⟩

variable {s wt : V → ℕ}

/-! ## Names by intervals -/

variable {n : V → ℕ}

/-! ## Packaging the local certificates -/

variable {t u : ℕ}

theorem count [Fintype V] (c : V → Row M t u)
    (hr : ∃! x, root x = true)
    (h : ∀ v, CountCheck (G.env c v) (root v) (wt v)) (v : V) :
    (c v).2.2.val = ∑ u, wt u := by
  obtain ⟨hp, ht⟩ := checked (wt := wt) c fun v => (h v).1
  obtain ⟨r, er, _⟩ := id hr
  have const := (hp.preconn hr v r).const (fun x => (c x).2.2)
    (fun d => (h d.1).2.2 d.2)

  exact (congrArg Fin.val const).trans (((h r).2.1 er).trans (ht.root_val hp hr r er))

/-- Local certificate for sums. -/
def sumScheme (M B : ℕ) : SumScheme M B where
  alphabet := Row M (M*B) (M*B+1)
  finite := inferInstance
  card := by
    have ht : M*B + 1 ≤ (M+B+2)^2 := by rw [pow_two, mul_add, mul_add, add_mul, add_mul, add_mul, add_mul]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht ht
  test := CountCheck
  total r := r.2.2.val
  valid {V} _ G root hm hr hg wt hw := by
    let := Fintype.ofFinite V
    have hb : ∑ u, wt u ≤ M*B := calc
      _ ≤ ∑ _u : V, B := Finset.sum_le_sum fun u _ => hw u
      _ ≤ _ := by simpa [Nat.card_eq_fintype_card] using Nat.mul_le_mul_right B hm
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp wt
    let c (v : V) : Row M (M*B) (M*B+1) :=
      (p v, ⟨s v, Nat.lt_succ_of_le ((ht.bound hp hr v).trans hb)⟩, ⟨_, Nat.lt_succ_of_le hb⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, fun e => (ht.root_val hp hr v e).symm, fun _ => rfl⟩, ?_⟩
    intro b hb'
    obtain ⟨hp', ht'⟩ := checked (wt := wt) b fun v => (hb' v).1
    have p_eq := hp'.unique hp

    rw [p_eq] at ht'
    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun (uniq _ ht') v)) (Fin.ext (count b hr hb' v)))
  sound _ _ hr _ b hb' v := count b hr hb' v

/-- Number-and-connect certificate. -/
def nameScheme (M : ℕ) : NameScheme M where
  alphabet := Row M M M
  finite := inferInstance
  card := by
    have ht : M+1 ≤ (M+2)^2 := by rw [pow_two, mul_add]; omega
    exact row_card _ _ _ _ (by omega) (by omega) ht (by omega)
  test := NameCheck
  name r := r.2.2
  valid {V} _ G root hm hr hg := by
    let := Fintype.ofFinite V
    obtain ⟨p, hp⟩ := exists_valid hm hg hr
    obtain ⟨s, ht, uniq⟩ := totals hp (fun _ => 1)
    obtain ⟨n, hn⟩ := prefix_exists hp s
    have rangeS (v) : s v < M+1 := by
      have hs := ht.bound hp hr v
      simpa [Nat.card_eq_fintype_card] using Nat.lt_succ_of_le
        ((show s v ≤ Nat.card V by simpa [Nat.card_eq_fintype_card] using hs).trans hm)
    let c (v) : Row M M M := (p v, ⟨s v, rangeS v⟩,
      ⟨n v, lt_of_lt_of_le ((hn.numbering hp ht hr).2 v) hm⟩)
    refine ⟨c, fun v => ⟨⟨hp v, ht v⟩, hn v⟩, ?_⟩
    intro b hb
    obtain ⟨hp', ht'⟩ := checked (wt := fun _ => 1) b fun v => (hb v).1
    have p_eq := hp'.unique hp
    rw [p_eq] at ht'
    have s_eq := uniq _ ht'
    have hn' := checkedPrefix b hb
    rw [p_eq, s_eq] at hn'

    exact funext fun v => Prod.ext (congrFun p_eq v)
      (Prod.ext (Fin.ext (congrFun s_eq v)) (Fin.ext (congrFun (hn'.unique hp hn) v)))
  sound {V} _ G root hr c hc := by
    let := Fintype.ofFinite V
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    have hn := checkedPrefix c hc
    have inj : Injective (fun v => (c v).2.2) :=
      fun _ _ e => (hn.numbering hp ht hr).1 (congrArg Fin.val e)
    exact ⟨hp.preconn hr, inj, by simpa using Nat.card_le_card_of_injective _ inj⟩
  rooted G root c hc v := by
    obtain ⟨hp, ht⟩ := checked (wt := fun _ => 1) c fun v => (hc v).1
    obtain ⟨r, er, _⟩ := (hp.path v).reached
    exact ⟨r, er⟩

end Parent
end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorRound
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {V : Type} [Fintype V] (G : Map V) (p : V → Fin M) (Q : ℕ)
  (h : Fin M → Header M)

/-! ## Local certificate -/

abbrev sums (M : ℕ) := Parent.sumScheme M 4
abbrev Label (M : ℕ) := Block.Label (sums M) (Header M) Stat

def merge (r : Label M) : Fin M := r.1.1

def Test : Env (Fin M × Fin M × Label M) → Prop := Block.Test (sums M) (system M Q)

variable {G p}

def Valid (G : Map V) (n p : V → Fin M) (Q : ℕ) (c : V → Label M) :=
  ∀ v, Test Q (G.env (fun u => (n u, p u, c u)) v)

variable {n : V → Fin M}

theorem valid (hn : Injective n) (hp : Led G n p) :
    ∃! c, Valid G n p Q c :=
  Block.compile (sums M) hn hp (solved G p Q hn)

theorem step (hn : Injective n) (hp : Led G n p) {c} (hc : Valid G n p Q c) :
    ∃ f, Step G p Q f ∧ ∀ v, merge (c v) = f (p v) := by
  obtain ⟨h, ok, eq⟩ := Block.Valid.solution (S := sums M) hc hn hp (solved G p Q hn).exists
  exact ⟨_, ((solution_iff ..).mp ok).2.2.2.step, fun v => congrArg Prod.fst (congrFun eq v)⟩

end Separator.Round
end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorConstruction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

namespace Separator
open Function

abbrev Label (M t : ℕ) := (Fin (t+1) → Fin M) × (Fin t → Round.Label M)

variable {M t : ℕ}

def Test (Q : ℕ) (e : Env (Fin M × Label M t)) : Prop :=
  e.self.2.1 0 = e.self.1 ∧
  ∀ i : Fin t,
    Round.Test Q (e.map fun r => (r.1, r.2.1 i.castSucc, r.2.2 i)) ∧
    e.self.2.1 i.succ = Round.merge (e.self.2.2 i)

def key (r : Label M t) := r.1 (Fin.last t)

variable {V : Type} [Fintype V]

def Valid (G : Map V) (n : V → Fin M) (Q : ℕ) (s : V → Label M t) :=
  ∀ v, Test Q (G.env (fun v => (n v, s v)) v)

variable (G : Map V) (n : V → Fin M)

theorem certificate (hn : Injective n) (Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) :
    (∃! s : V → Label M (4096*b), Valid G n Q s) ∧
    ∀ s : V → Label M (4096*b), Valid G n Q s → Cut G n (key ∘ s) a K := by
  let P := {p // Led G n p}
  choose c ok uniq using fun p : P => Round.valid Q hn p.property
  choose f step eq using fun p : P => Round.step Q hn p.property (ok p)
  let init : P := ⟨n, .base _ _ hn⟩
  let go (p : P) : P := ⟨fun v => f p (p.val v), (step p).led p.property⟩
  let p : ℕ → P := Nat.rec init (fun _ => go)
  have peq (i) (v) : (p (i+1)).val v = Round.merge (c (p i) v) :=
    (eq (p i) v).symm
  let t := 4096*b
  let s (v) : Label M t := (fun i => (p i.val).val v, fun i => c (p i.val) v)
  have hs : Valid G n Q s := fun v => ⟨rfl, fun i => ⟨ok (p i.val) v, peq i.val v⟩⟩
  have only (w : V → Label M t) (hw : Valid G n Q w) : w = s := by

    let correct (i : Fin (t+1)) := (fun v => (w v).1 i) = (p i.val).val
    have rd (i : Fin t) (hi : correct i.castSucc) :
        (fun v => (w v).2 i) = c (p i.val) := by
      apply uniq (p i.val)
      have hi : (fun v => (w v).1 i.castSucc) = (p i.val).val := hi
      rw [←hi]
      exact fun v => ((hw v).2 i).1
    have all (i : Fin (t+1)) : correct i := by
      induction i using Fin.induction with
      | zero => exact funext fun v => (hw v).1
      | succ i ih =>
          refine funext fun v => (((hw v).2 i).2.trans ?_).trans (peq i.val v).symm
          exact congrArg Round.merge (congrFun (rd i ih) v)
    funext v
    exact Prod.ext (funext fun i => congrFun (all i) v)
      (funext fun i => congrFun (rd i (all _)) v)
  refine ⟨⟨s, hs, only⟩, fun w hw => ?_⟩
  rw [only w hw]
  exact iterates G n hn (fun i => (p i).val) rfl
    (fun i _ => ⟨_, step (p i), rfl⟩) ha hb hK

def scheme (M Q b : ℕ)
    {a K : ℕ} (ha : 2*a ≤ Q) (hb : 4 * Q ≤ 2^b)
    (hK : 1025^(4096*b) * (Q*4+1) ≤ K) : SepScheme M a K where
  alphabet := Label M (4096*b)
  finite := inferInstance
  test := Test Q
  key := key
  valid {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).1
  cut {V} _ G n hn := by
    let := Fintype.ofFinite V
    exact (certificate G n hn Q b ha hb hK).2

end Separator

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Diagonal_SeparatorFast
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

variable {M Q t : ℕ} {σ : Type} {S : Source σ}

structure Info (S : Source σ) (n : ℕ) {α : Type} (c : Codec α) (e : σ → Env α) : Prop where
  self : Access S n c (fun s => (e s).self)
  nbr i : Access S n c (fun s => ((e s).nbr i).1)
  side i : Access S n port (fun s => ((e s).nbr i).2)

abbrev sumRow (M : ℕ) : Codec (Round.sums M).alphabet :=
  let total := Codec.fin (M*4+1)
  (label M).prod (total.prod total)

abbrev round (M : ℕ) : Codec (Round.Label M) :=
  (header M).prod (Codec.pi fun _ : Round.Stat => sumRow M)

abbrev roundInput (M : ℕ) :=
  (Codec.fin M).prod ((Codec.fin M).prod (round M))

abbrev alphabet (M t : ℕ) : Codec (Label M t) :=
  (Codec.pi fun _ : Fin (t+1) => Codec.fin M).prod
    (Codec.pi fun _ : Fin t => round M)

abbrev input (M t : ℕ) := (Codec.fin M).prod (alphabet M t)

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
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.Letter.instLinearOrder _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFiniteLetter _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instFinitePacket _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.instLinearOrderPacket _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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
variable [Numeric]

variable (s : Scale)

set_option maxRecDepth 4000000 in
def budget : Budget where
  w := s.mesoWidth
  fuel n := s.B (base * 32^n)
  big n := by
    have : base ≤ base * 32^n :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    exact (show 4096 ≤ s.B base by exact (by rename_i ec_h0; exact (@Nat.le_trans (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.true (@OfNat.ofNat Nat (nat_lit 4096) (instOfNatNat (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_lit s (nat_lit 4096))) (@Nat.le_trans (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (@Nat.le_of_lt (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.lt_of_dom s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 0) (nat_lit 0) (nat_lit 4096)) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1)) (@Eq.refl Bool Bool.true))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.R_of_eq Bool.false (OAI.NumberTheory.Transcendence.Tensor.Diagonal.Scale.B s OAI.NumberTheory.Transcendence.Tensor.Diagonal.Separator.Fast.base) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v s (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.G.mk (nat_lit 0) (nat_lit 1000000000000000000000000) (nat_lit 0) (nat_lit 1))) (OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore.v_B s (nat_lit 1000000000000000000000000))))))).trans (s.B_mono this)
  pow n := by rw [pow_succ (32:ℕ), ←s.B_mul, mul_assoc]

end Separator.Fast

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Flat_Profile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

/-! ### Dropping labels -/

section

variable {K : Type} [CommSemiring K] {s t : Finset Plane} {I : Type} [Fintype I]
  {a b : Plane}

namespace Push

variable {X Y : Type} [Fintype X] [Fintype Y] {L : Layout Plane X} {M : Layout Plane Y}
  {T : X → K} {U : Y → K}

lemma wire_sh (a b : Plane) :
    Push (Layout.wire a b I) (wire I K) (sh {a, b} I) (shared _ _ K) := by
  refine ⟨fun x i => if i.val = a then x.1 else x.2, ?_, fun g => ?_⟩
  · intro z x y r i e
    have h : i.val = a ∨ i.val = b := by simpa only [Finset.mem_insert, Finset.mem_singleton] using i.property
    dsimp only
    split

    · exact r.1 (e.trans ‹_›)
    · exact r.2 (e.trans (h.resolve_left ‹_›))
  · have : Nonempty (↥({a, b} : Finset Plane)) := ⟨⟨a, by simp⟩⟩
    rw [wire_mul (fun x => g (fun i => if i.val = a then x.1 else x.2)), Layout.sum_shared_mul]
    simp

end Push
end

end OAI.NumberTheory.Transcendence.Tensor.Flat
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Robust_AmplifierSpec
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.instNonemptyLeg _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometric amplifier: interface

We will amplify a fixed discount, including its two error exponents,
by packing many small copies of a target in the plane and extracting
macroscopic wires with negligible relative losses.

This file is the exact interface between geometry and the two-error
bookkeeping algebra. The geometry can operate solely with zero-one
relations and diagonal-support conditions.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open Classical

variable {X Z : Type}

/-- A routing kernel (zero-one relation) with controlled price.

The target supports are `P` (input) and `Q` (output); `r` means
confusability. The kernel sends ideal supports exactly and, at each
output, does not accept two distinct confusable inputs.
-/
structure IsRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ)
    (ok : X × Z → Prop) : Prop where
  tp : TP (L.prod M) (fun p => ind (ok p)) c
  support (z) : Q z ↔ ∃ x, P x ∧ ok (x, z)
  sep (z) {x x'} : ok (x, z) → ok (x', z) → r x x' → x = x'

/-- Existence of a routing kernel. -/
def CanRoute (L : Layout Plane X) (P : X → Prop) (r : X → X → Prop)
    (M : Layout Plane Z) (Q : Z → Prop) (c : ℝ) : Prop :=
  ∃ ok, IsRoute L P r M Q c ok

/-- Geometric amplifier with ratio `R`.

`U` is the set of input tiles and `H` the set of output copies.
We have `R` times as many tiles as output copies, each at spatial
scale `1 / R`. Thus in the price bound for the route we subtract
`w` per output copy; `ε` is our tolerance for losses. -/
structure Amplifier (L : Layout Plane X) (Y : X → ℂ)
    (r : X → X → Prop) (w : ℝ) (W : Wires Plane) (ε : ℝ) (R : ℕ) where
  U : Type
  H : Type
  [finU : Fintype U]
  [finH : Fintype H]
  [nonemptyH : Nonempty H]
  card : Fintype.card U = R * Fintype.card H
  place : U → Plane → Plane
  scale : ∀ u x y, dist (place u x) (place u y) = (R : ℝ)⁻¹ * dist x y
  route : CanRoute
    (Layout.pi fun u => L.map (place u))
    (fun x => ∀ u, Y (x u) ≠ 0)
    (fun x y => ∀ u, r (x u) (y u))
    (Layout.pi fun _ : H => W.layout)
    (fun x => ∀ h, W.tensor ℂ (x h) ≠ 0)
    ((W.cost - w + ε) * Fintype.card H)

attribute [instance] Amplifier.finU Amplifier.finH Amplifier.nonemptyH

/-- The geometric input. Output wires fixed as the
amplification ratio tends to infinity. -/
def Amplifies (L : Layout Plane X) (Y : X → ℂ) (r : X → X → Prop) (w : ℝ) : Prop :=
  ∀ {ε : ℝ}, 0 < ε → ∃ W, ∀ᶠ R in Filter.atTop, Nonempty (Amplifier L Y r w W ε R)

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Robust_Routes
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building routes

We price zero-one relations under conjunction, unique quantification
and local pullback. We also provide product and reindexing rules
for routes. Finally, we have a general way of proving the routing
uniqueness conditions by working with differences.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Z X' Z' : Type}
variable {L : Layout Plane X} {L' : Layout Plane X'}
  {M : Layout Plane Z} {M' : Layout Plane Z'}
variable {P : X → Prop} {P' : X' → Prop} {r : X → X → Prop} {r' : X' → X' → Prop}
variable {Q : Z → Prop} {Q' : Z' → Prop} {c c' : ℝ}

/-- The indicator has price at most `c`. -/
def Pays (L : Layout Plane X) (P : X → Prop) (c : ℝ) : Prop :=
  TP L (fun x => ind (P x)) c

theorem tpi_ne_zero {I : Type} [Fintype I] {X : I → Type} {T : ∀ i, X i → ℂ}
    {x : ∀ i, X i} : tpi T x ≠ 0 ↔ ∀ i, T i (x i) ≠ 0 := by
  simp [Finset.prod_eq_zero_iff]

end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Robust_Labels
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Books of labels

To build amplifiers we reduce to a convenient normal form of targets.
We want our input to consist purely of a number of triangle labels,
each with an additive alphabet. Wire inputs are handled by repeating
a leg.

We only care about the supports. The key relation is local embedding
bijective on supports, which lets us pull an amplifier back.

Then we do the packing of amplifiers for many labels together,
reducing the problem to a single grid routing statement.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

variable {X Y Z : Type}
  {L : Layout Plane X} {M : Layout Plane Y} {N : Layout Plane Z}
  {T : X → ℂ} {U : Y → ℂ} {V : Z → ℂ}

/-- A local embedding, bijective on supports and sending bad indices
to bad indices. -/
structure Embedding (L : Layout Plane X) (T : X → ℂ)
    (M : Layout Plane Y) (U : Y → ℂ) where
  f : X → Y
  inj : Function.Injective f
  loc : L.Local M f
  good : ∀ x, T x ≠ 0 ↔ U (f x) ≠ 0
  covers : ∀ y, U y ≠ 0 → y ∈ Set.range f

def Embedding.trans (e : Embedding L T M U) (d : Embedding M U N V) :
    Embedding L T N V where
  f := d.f ∘ e.f
  inj := d.inj.comp e.inj
  loc := d.loc.comp e.loc
  good _ := (e.good _).trans (d.good _)
  covers z hz := by
    obtain ⟨y, rfl⟩ := d.covers z hz
    obtain ⟨x, rfl⟩ := e.covers y ((d.good y).mpr hz)
    exact ⟨x, rfl⟩

/-- A single triangle label. -/
structure Label where
  A : Type
  [fin : Fintype A]
  [add : AddCommGroup A]
  x : Plane
  y : Plane
  z : Plane

attribute [instance] Label.fin Label.add

namespace Label
variable (t : Label)

abbrev Index := t.A × t.A × t.A

def tensor : t.Index → ℂ := triple t.A ℂ

def cost : ℝ := perim3 t.x t.y t.z * bits t.A

end Label

/-- Book of triangle labels. -/
structure Book where
  I : Type
  [fin : Fintype I]
  lab : I → Label

attribute [instance] Book.fin

namespace Book
variable (b : Book)

abbrev Index := ∀ i, (b.lab i).Index

def tensor : b.Index → ℂ := tpi fun i => (b.lab i).tensor

def cost : ℝ := ∑ i, (b.lab i).cost

theorem tensor_ne_zero (x : b.Index) :
    b.tensor x ≠ 0 ↔ ∀ i, (b.lab i).tensor (x i) ≠ 0 :=
  tpi_ne_zero

/-- Support subgroup of a book. -/
def diag : AddSubgroup b.Index := AddSubgroup.ofSub {x | b.tensor x ≠ 0}
  ⟨0, by
    simp [tensor_ne_zero, Label.tensor, triple]⟩
  (by
    simp [tensor_ne_zero, Label.tensor, triple]
    intro x hx y hy i
    simp [← (hx i).1, ← (hy i).1, ← (hx i).2, ← (hy i).2])

/-- Same syndrome (same coset modulo the support). -/
def Similar (x y : b.Index) : Prop := x - y ∈ b.diag

end Book

/-! ## Packing grids

We will have a single-label amplifier using an R-by-R grid of inputs,
and producing R copies of fixed wires. Input placements have offsets
running through a grid adapted to the label triangle. We arrange a
product grid over all labels: along each slice we can run the amplifier
for that label, by taking the offsets from the other grids into account
as a translation.
-/

namespace Label

variable (t : Label)

def u : Plane := t.y - t.x
def v : Plane := t.z - t.y

/-- Lattice offset. -/
def offset (R : ℕ) (i j : ℕ) : Plane :=
  (R : ℝ)⁻¹ • ((i : ℝ) • t.u + (j : ℝ) • t.v)

/-- Placement in a grid. -/
def place {R : ℕ} (o : Plane) (c : Cell R) (z : Plane) : Plane :=
  t.offset R c.1 c.2 + o + (R : ℝ)⁻¹ • z

end Label

namespace Book

variable (b : Book)

abbrev Copies (R : ℕ) := b.I → Cell R

abbrev Tiles (R : ℕ) := Fin R × b.Copies R

def place {R : ℕ} (u : b.Tiles R) (z : Plane) : Plane :=
  (∑ i, (b.lab i).offset R (u.2 i).1 (u.2 i).2) + (R : ℝ)⁻¹ • z

open Filter

/-- All the output wires. -/
def bundle (W : b.I → Wires Plane) : Wires Plane where
  E := Σ i, (W i).E
  src p := (W p.1).src p.2
  dst p := (W p.1).dst p.2
  alphabet p := (W p.1).alphabet p.2

end Book
end OAI.NumberTheory.Transcendence.Tensor.Robust
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Robust_Final
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Robust label pricing

We finish the proof by pricing the triangular grid protocol.

## Roadmap

* `Spec`: theorem interface `RobustPrice`, for targets built from
  wire and triangle labels.
* `BlockSpec`: the upstream wire obstruction we use. This rules
  out modular approximation at unbounded precision (with arbitrarily
  small entropy) and with a saving in price.
* `AmplifierSpec`: the geometric interface. We use R times as
  many tiles as output copies; each tile is scaled down by R. We want
  to pass any price saving on tiles to the outputs, and meanwhile
  amplify both error exponents.
* `Table`, `TablePush`, `AmplifyPrice`: the error and price analysis.
  The row/column estimates let us use linear charges for the two
  exponents. This reduces the problem entirely to the geometric interface.
* `Labels`: packs single-label grid constructions into full amplifiers.
* `Grid`: triangular grid routing by discrete integration (and
  reference for the inspiration).
* Here: an R-by-R grid transmits along R wires in each of four families.
  The grid lies in a bounded patch; the output wires are much longer,
  extending out far in both directions. We pay for connector wires
  between grid and outside endpoints, and for the protocol's auxiliary
  triangles. Per output copy, the connectors save twice the triangle
  cost and the auxiliaries cost once the triangle cost, up to errors.
  Hence the output wire price allows paying for everything including
  the tile (up to an arbitrarily small error).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor
namespace Robust.Label

open _root_.OAI.NumberTheory.Transcendence.Tensor.Robust.Grid

/-! ## Lattice geometry -/

variable (t : Label) {R : ℕ}

variable (o : Plane)

/-! ## Pricing the protocol -/

abbrev Board (t : Label) (R : ℕ) := (Input R t.A × Output R t.A) × Aux R t.A

variable (f : Side → Plane)

/-- Auxiliary triangle budget, including halo. -/
def auxCost (R : ℕ) : ℝ := ((R : ℝ) + 1)^2 * ((R : ℝ)⁻¹ * t.cost)

/-! ## The wire length estimate -/

/-! ## Finishing -/

open Filter

end Robust.Label

open Robust

end OAI.NumberTheory.Transcendence.Tensor
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Object
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

variable {S S' S'' I X Y : Type}

variable {r s t : Raw S}

namespace Raw

def Iso (r s : Raw S) : Prop :=
  ∃ e : r.X ≃ s.X, r.lay.Local s.lay e ∧ ∀ x, r.val x = s.val (e x)

lemma Iso.refl (r : Raw S) : Iso r r := ⟨Equiv.refl _, r.lay.local_id, fun _ => rfl⟩

lemma Iso.symm (h : Iso r s) : Iso s r :=
  let ⟨e, he, hv⟩ := h
  ⟨e.symm, he.symm, fun x => by rw [hv, e.apply_symm_apply]⟩

lemma Iso.trans (h : Iso r s) (g : Iso s t) : Iso r t :=
  let ⟨e, he, hv⟩ := h
  let ⟨f, hf, hw⟩ := g
  ⟨e.trans f, hf.comp he, fun x => (hv x).trans (hw _)⟩

def isoSetoid (S : Type) : Setoid (Raw S) :=
  ⟨Iso, Iso.refl, Iso.symm, Iso.trans⟩

end Raw

/-- Object (tensor up to layout isomorphism). -/
def Obj (S : Type) := Quotient (Raw.isoSetoid S)

def Raw.obj (r : Raw S) : Obj S := Quotient.mk _ r

lemma Raw.obj_eq : r.obj = s.obj ↔ Raw.Iso r s :=
  ⟨Quotient.exact, @Quotient.sound _ (Raw.isoSetoid S) r s⟩

@[elab_as_elim]
lemma Obj.induct {motive : Obj S → Prop} (o : Obj S) (mk : ∀ r, motive (Raw.obj r)) :
    motive o :=
  Quotient.inductionOn o mk

lemma Obj.exists_rep (o : Obj S) : ∃ r : Raw S, r.obj = o :=
  Quotient.mk_surjective o

/-! ### Commutative monoid -/

abbrev Raw.one (S : Type) : Raw S :=
  .of (.subsingle S Unit) (fun _ => 1) fun h => one_ne_zero (congrFun h ())

abbrev Raw.prod (r s : Raw S) : Raw S :=
  .of (r.lay.prod s.lay) (tmul r.val s.val) fun h => by
    obtain ⟨x, hx⟩ := r.exists_ne
    obtain ⟨y, hy⟩ := s.exists_ne
    exact mul_ne_zero hx hy (congrFun h (x, y))

instance instOneObj : One (Obj S) := ⟨(Raw.one S).obj⟩

instance instMulObj : Mul (Obj S) where
  mul := Quotient.lift₂ (fun r s : Raw S => (r.prod s).obj) (by
    rintro r s r' s' ⟨e, he, hv⟩ ⟨f, hf, hw⟩
    exact Raw.obj_eq.mpr ⟨e.prodCongr f,
      fun i _ _ h => ⟨he i h.1, hf i h.2⟩,
      fun x => congrArg₂ (· * ·) (hv x.1) (hw x.2)⟩)

@[simp] lemma Raw.one_obj : (Raw.one S).obj = 1 := rfl

@[simp] lemma Raw.prod_obj (r s : Raw S) : (r.prod s).obj = r.obj * s.obj := rfl

instance instCommMonoidObj : CommMonoid (Obj S) where
  one_mul x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.uniqueProd r.X Unit, fun _ _ _ h => h.2, fun x => one_mul (r.val x.2)⟩
  mul_one x := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    rw [← Raw.one_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodUnique r.X Unit, fun _ _ _ h => h.1, fun x => mul_one (r.val x.1)⟩
  mul_comm x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    rw [← Raw.prod_obj, ← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodComm r.X s.X, fun _ _ _ h => ⟨h.2, h.1⟩,
      fun x => mul_comm (r.val x.1) (s.val x.2)⟩
  mul_assoc x y z := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    obtain ⟨t, rfl⟩ := z.exists_rep
    simp only [← Raw.prod_obj, Raw.obj_eq]
    exact ⟨Equiv.prodAssoc r.X s.X t.X, fun _ _ _ h => ⟨h.1.1, h.1.2, h.2⟩,
      fun x => mul_assoc (r.val x.1.1) (s.val x.1.2) (t.val x.2)⟩

namespace Raw

abbrev pi [Fintype I] (R : I → Raw S) : Raw S :=
  .of (.pi fun i => (R i).lay) (tpi fun i => (R i).val) fun h => by
    choose x hx using fun i => (R i).exists_ne
    have g : ∏ i, (R i).val (x i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hx i)
    exact g (congrFun h x)

@[simp] lemma pi_obj [Fintype I] (R : I → Raw S) :
    (pi R).obj = ∏ i, (R i).obj := by
  classical
  induction hn : Fintype.card I using Nat.strong_induction_on generalizing I with
  | h n ih =>
    rcases isEmpty_or_nonempty I with he | ⟨⟨i⟩⟩
    · rw [Fintype.prod_empty, ← one_obj, obj_eq]
      exact ⟨Equiv.ofUnique _ _, fun _ _ _ _ => trivial,
        fun x => Fintype.prod_empty (f := fun i => (R i).val (x i))⟩
    · let T (j : {j // j ≠ i}) := R j
      have ht : (pi T).obj = ∏ j : {j // j ≠ i}, (R j).obj :=
        ih _ (hn ▸ Fintype.card_subtype_lt (p := (· ≠ i)) (x := i) (not_not.mpr rfl)) T rfl
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ i, ← ht, ← prod_obj, obj_eq]
      exact ⟨Equiv.piSplitAt i (fun j => (R j).X), fun _ _ _ h => ⟨h i, fun _ => h _⟩,
        fun x => Fintype.prod_eq_mul_prod_subtype_ne (fun j => (R j).val (x j)) i⟩

abbrev power (r : Raw S) (n : ℕ) := pi (fun _ : Fin n => r)

@[simp] lemma power_obj (r : Raw S) (n : ℕ) : (r.power n).obj = r.obj ^ n := by
  simp only [power, pi_obj, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### Mapping sites -/

abbrev map (f : S → S') (r : Raw S) : Raw S' :=
  .of (r.lay.map f) r.val r.ne_zero

lemma map_prod (f : S → S') (r s : Raw S) :
    map f (r.prod s) = (r.map f).prod (s.map f) :=
  congrArg (fun L => of L _ (r.prod s).ne_zero) (Layout.map_prod ..)

lemma map_one (f : S → S') : map f (one S) = one S' := by
  refine congrArg (fun L => of L _ (one S).ne_zero)
    (show (Layout.subsingle S Unit).map f = .subsingle S' Unit from ?_)
  ext
  simp

lemma map_map (f : S → S') (g : S' → S'') (r : Raw S) :
    (r.map f).map g = r.map (g ∘ f) :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_comp ..).symm

lemma map_id (r : Raw S) : r.map id = r :=
  congrArg (fun L => of L _ r.ne_zero) (Layout.map_id _)

lemma Iso.map (h : Iso r s) (f : S → S') : Iso (r.map f) (s.map f) :=
  let ⟨e, he, hv⟩ := h
  ⟨e, he.map f, hv⟩

end Raw

def Obj.map (f : S → S') : Obj S →* Obj S' where
  toFun := Quotient.lift (fun r => (r.map f).obj)
    (fun _ _ h => Raw.obj_eq.mpr (Raw.Iso.map h f))
  map_one' := congrArg Raw.obj (Raw.map_one f)
  map_mul' x y := by
    obtain ⟨r, rfl⟩ := x.exists_rep
    obtain ⟨s, rfl⟩ := y.exists_rep
    exact congrArg Raw.obj (Raw.map_prod f r s)

@[simp] lemma Raw.map_obj (f : S → S') (r : Raw S) :
    (r.map f).obj = Obj.map f r.obj := rfl

lemma Obj.map_map (f : S → S') (g : S' → S'') (x : Obj S) :
    map g (map f x) = map (g ∘ f) x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_map f g r)

lemma Obj.map_id (x : Obj S) : map id x = x := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact congrArg Raw.obj (Raw.map_id r)

/-! ### Bounds -/

@[simp] lemma B_zero : B 0 = 1 := pow_zero _
lemma B_pos (k : ℕ) : 0 < B k := pow_pos (by norm_num) _
lemma B_nn (k : ℕ) : 0 ≤ B k := (B_pos k).le
lemma B_mono : Monotone B := fun _ _ h => pow_le_pow_right₀ (by norm_num) h
lemma one_le_B (k : ℕ) : 1 ≤ B k := B_zero ▸ B_mono (Nat.zero_le k)
lemma B_add (k l : ℕ) : B (k + l) = B k * B l := pow_add ..
lemma B_mul (k l : ℕ) : B (k * l) = B k ^ l := pow_mul ..
lemma B_inv_mono {k l} (h : k ≤ l) : (B l)⁻¹ ≤ (B k)⁻¹ :=
  inv_anti₀ (B_pos k) (B_mono h)

lemma exists_le_B (x : ℝ) : ∃ k, x ≤ B k :=
  (pow_unbounded_of_one_lt x (by norm_num : (1:ℝ) < 2)).imp (fun _ => le_of_lt)

lemma exists_forall_le_B {J : Type*} [Finite J] (f : J → ℝ) : ∃ k, ∀ j, f j ≤ B k := by
  obtain ⟨x, hx⟩ := (Set.finite_range f).bddAbove
  obtain ⟨k, hk⟩ := exists_le_B x
  exact ⟨k, fun j => le_trans (hx (Set.mem_range_self j)) hk⟩

structure Raw.Bounded (r : Raw S) (k : ℕ) : Prop where
  card : Nat.card r.X ≤ 2 ^ k
  norm_le (x) : ‖r.val x‖ ≤ B k
  lower : ∃ x, (B k)⁻¹ ≤ ‖r.val x‖

variable {k l : ℕ}

namespace Raw

lemma Bounded.mono (h : r.Bounded k) (hkl : k ≤ l) : r.Bounded l where
  card := h.card.trans (Nat.pow_le_pow_right (by decide) hkl)
  norm_le x := (h.norm_le x).trans (B_mono hkl)
  lower := h.lower.imp fun _ hx => (B_inv_mono hkl).trans hx

lemma Bounded.iso (h : r.Bounded k) (e : r.Iso s) : s.Bounded k := by
  obtain ⟨f, _, hv⟩ := e
  refine ⟨by rw [← Nat.card_congr f]; exact h.card, fun y => ?_, ?_⟩
  · obtain ⟨x, rfl⟩ := f.surjective y
    rw [← hv]
    exact h.norm_le _
  · obtain ⟨x, hx⟩ := h.lower
    exact ⟨f x, by rw [← hv]; exact hx⟩

lemma exists_bounded (r : Raw S) : ∃ k, r.Bounded k := by
  obtain ⟨x, hx⟩ := r.exists_ne
  obtain ⟨m, hm⟩ := exists_le_B ‖r.val x‖⁻¹
  obtain ⟨n, hn⟩ := exists_forall_le_B (fun y => ‖r.val y‖)
  exact ⟨Nat.card r.X + m + n,
    Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    fun y => (hn y).trans (B_mono (by omega)),
    x, (B_inv_mono (show m ≤ _ by omega)).trans (by
      simpa using inv_anti₀ (inv_pos.mpr (norm_pos_iff.mpr hx)) hm)⟩

lemma bounded_one : (one S).Bounded 0 :=
  ⟨by change Nat.card Unit ≤ _; simp,
   fun _ => (norm_one.trans B_zero.symm).le,
   (), by change _ ≤ ‖(1:ℂ)‖; simp⟩

lemma Bounded.prod (h : r.Bounded k) (g : s.Bounded l) :
    (r.prod s).Bounded (k + l) where
  card := by
    change Nat.card (r.X × s.X) ≤ _
    rw [Nat.card_prod, pow_add]
    exact Nat.mul_le_mul h.card g.card
  norm_le x := by
    change ‖r.val x.1 * s.val x.2‖ ≤ _
    rw [norm_mul, B_add]
    exact mul_le_mul (h.norm_le _) (g.norm_le _) (norm_nonneg _) (B_nn _)
  lower := by
    obtain ⟨x, hx⟩ := h.lower
    obtain ⟨y, hy⟩ := g.lower
    refine ⟨(x, y), ?_⟩
    change _ ≤ ‖r.val x * s.val y‖
    rw [norm_mul, B_add, mul_inv]
    exact mul_le_mul hx hy (inv_nonneg.mpr (B_nn _)) (norm_nonneg _)

lemma Bounded.map (h : r.Bounded k) (f : S → S') : (r.map f).Bounded k :=
  ⟨h.card, h.norm_le, h.lower⟩

lemma lower_factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    ∃ y, (B (k + l))⁻¹ ≤ ‖s.val y‖ := by
  obtain ⟨⟨x, y⟩, hg⟩ := g.lower
  change _ ≤ ‖r.val x * s.val y‖ at hg
  rw [norm_mul] at hg
  refine ⟨y, ?_⟩
  rw [B_add, mul_inv, inv_mul_le_iff₀ (B_pos _)]
  exact hg.trans (mul_le_mul_of_nonneg_right (h.norm_le _) (norm_nonneg _))

end Raw

variable {x y : Obj S}

namespace Obj

def Bounded (x : Obj S) (k : ℕ) : Prop :=
  Quotient.lift (fun r : Raw S => r.Bounded k) (fun _ _ e => propext
    ⟨fun h => h.iso e, fun h => h.iso (Raw.Iso.symm e)⟩) x

@[simp] lemma bounded_obj : r.obj.Bounded k ↔ r.Bounded k := Iff.rfl

lemma Bounded.mono (h : x.Bounded k) (hkl : k ≤ l) : x.Bounded l := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).mono hkl

lemma exists_bounded (x : Obj S) : ∃ k, x.Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact r.exists_bounded

lemma bounded_one : (1 : Obj S).Bounded 0 := Raw.bounded_one

lemma Bounded.mul (h : x.Bounded k) (g : y.Bounded l) : (x * y).Bounded (k + l) := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact (bounded_obj.mp h).prod (bounded_obj.mp g)

lemma Bounded.pow (h : x.Bounded k) (n : ℕ) : (x ^ n).Bounded (k * n) := by
  induction n with
  | zero => rw [pow_zero, mul_zero]; exact bounded_one
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul h

lemma bounded_prod {a : I → Obj S} {b : I → ℕ} (s : Finset I)
    (h : ∀ i, (a i).Bounded (b i)) :
    (∏ i ∈ s, a i).Bounded (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact bounded_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact (h i).mul ih

lemma Bounded.map (h : x.Bounded k) (f : S → S') : (map f x).Bounded k := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact (bounded_obj.mp h).map f

end Obj

/-! ### Allowed objects -/

variable {m : Mode}

namespace Obj

def Allowed (x : Obj S) (m : Mode) : Prop :=
  Quotient.lift (fun r : Raw S => m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) (by
    rintro r s ⟨e, _, he⟩
    simp_rw [he]
    exact congrArg (fun P => m = .mod → P)
      (propext (e.surjective.forall (p := fun i => s.val i = 0 ∨ s.val i = 1)).symm)) x

lemma allowed_obj : r.obj.Allowed m ↔ (m = .mod → ∀ i, r.val i = 0 ∨ r.val i = 1) := Iff.rfl

@[simp] lemma allowed_strict (x : Obj S) : x.Allowed .strict := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  simp [allowed_obj]

lemma allowed_one : (1 : Obj S).Allowed m := by
  rw [← Raw.one_obj, allowed_obj]
  exact fun _ _ => .inr rfl

lemma Allowed.mul (h : x.Allowed m) (g : y.Allowed m) : (x * y).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨s, rfl⟩ := y.exists_rep
  rw [← Raw.prod_obj, allowed_obj]
  rintro hm ⟨i, j⟩
  change r.val i * s.val j = _ ∨ r.val i * s.val j = _
  rcases allowed_obj.mp h hm i with h|h <;>
    rcases allowed_obj.mp g hm j with g|g <;> simp [h, g]

lemma Allowed.pow (h : x.Allowed m) (n : ℕ) : (x ^ n).Allowed m := by
  induction n with
  | zero => rw [pow_zero]; exact allowed_one
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma allowed_prod {a : I → Obj S} (s : Finset I)
    (h : ∀ i, (a i).Allowed m) : (∏ i ∈ s, a i).Allowed m := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact allowed_one
  | insert i s hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

lemma Allowed.map (h : x.Allowed m) (f : S → S') : (map f x).Allowed m := by
  obtain ⟨r, rfl⟩ := x.exists_rep
  rw [allowed_obj] at h; rw [← Raw.map_obj, allowed_obj]
  exact h

end Obj

/-! ### Wires -/

open Classical

namespace Raw

abbrev edge (a b : S) (X : Type) [Finite X] [Nonempty X] : Raw S :=
  .of (.wire a b X) (wire X ℂ) (by
    intro h
    have := congrFun h (Classical.arbitrary X, Classical.arbitrary X)
    simp [wire] at this)

variable (a b : S) [Finite X] [Nonempty X]

lemma edge_allowed : (edge a b X).obj.Allowed m := by
  rw [Obj.allowed_obj]
  intro _ x
  change wire X ℂ x = _ ∨ wire X ℂ x = _
  unfold wire
  split
  · exact .inr rfl
  · exact .inl rfl

lemma map_edge (f : S → S') : (edge a b X).map f = edge (f a) (f b) X := by
  refine congrArg (fun L => of L _ (edge a b X).ne_zero)
    (show (Layout.wire a b X).map f = .wire (f a) (f b) X from ?_)
  simp [Layout.wire]

lemma edge_pow (n : ℕ) :
    (edge a b X).obj ^ n = (edge a b (Fin n → X)).obj := by
  rw [← power_obj, obj_eq]
  refine ⟨Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => X) (fun _ => X),
    fun _ _ _ h => ⟨fun g => funext (fun i => (h i).1 g),
      fun g => funext (fun i => (h i).2 g)⟩, ?_⟩
  intro p
  change ∏ i, wire X ℂ (p i) = wire _ ℂ (fun i => (p i).1, fun i => (p i).2)
  simp [wire, Finset.prod_boole, funext_iff]

variable [Fintype S]

/-- Star of wires sharing one endpoint. -/
abbrev star (a : S) (X : Type) [Finite X] [Nonempty X] :=
  pi (fun b => edge a b X)

lemma star_obj : (star a X).obj = ∏ b, (edge a b X).obj := pi_obj _

lemma star_allowed : (star a X).obj.Allowed m := by
  rw [star_obj]
  exact Obj.allowed_prod _ (fun _ => edge_allowed _ _)

lemma star_pow (n : ℕ) :
    (star a X).obj ^ n = (star a (Fin n → X)).obj := by
  simp_rw [star_obj, ← Finset.prod_pow, edge_pow]

end Raw

/-! ### One bounded restriction -/

/-- `Realizes r L k T`: `T` in layout `L` is realized from `r` by local restriction
with all kernel entries bounded in norm by `2^k`. Cf. `Layout.Res`. -/
def Realizes (r : Raw S) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
    (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ᶠ i, r.val i * F (i, x)

lemma norm_total_le {J : Type*} [Fintype J] {f : J → ℂ} {a : ℝ}
    (hc : Nat.card J ≤ 2 ^ k) (ha : 0 ≤ a) (h : ∀ j, ‖f j‖ ≤ a) :
    ‖∑ j, f j‖ ≤ B k * a := by
  refine (norm_sum_le_of_le _ (fun j _ => h j)).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card, B]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha

namespace Realizes

variable {L : Layout S X} {M : Layout S Y} {T : X → ℂ}

lemma iff_sum [Fintype r.X] : Realizes r L k T ↔
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B k) ∧ ∀ x, T x = ∑ i, r.val i * F (i, x) := by
  simp only [Realizes, finsum_eq_sum_of_fintype]

lemma congr (h : Realizes r L k T) {T'} (e : ∀ x, T x = T' x) :
    Realizes r L k T' := funext e ▸ h

lemma mono (h : Realizes r L k T) (hkl : k ≤ l) : Realizes r L l T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, hp, fun p => (hb p).trans (B_mono hkl), he⟩

lemma map (h : Realizes r L k T) (f : S → S') :
    Realizes (r.map f) (L.map f) k T :=
  let ⟨F, hp, hb, he⟩ := h
  ⟨F, Layout.map_prod .. ▸ hp.map f, hb, he⟩

lemma pull (h : Realizes r L k T) {f : Y → X} (hf : M.Local L f) :
    Realizes r M k (fun y => T (f y)) := by
  obtain ⟨F, hp, hb, he⟩ := h
  have a : (r.lay.prod M).Local (r.lay.prod L) (fun p => (p.1, f p.2)) :=
    fun i _ _ g => ⟨g.1, hf i g.2⟩
  exact ⟨_, hp.pull a, fun _ => hb _, fun _ => he _⟩

lemma source (h : Realizes r L k T) (e : r.obj = s.obj) : Realizes s L k T := by
  obtain ⟨F, hp, hb, he⟩ := h
  obtain ⟨f, hf, hv⟩ := Raw.obj_eq.mp e.symm
  have a : (s.lay.prod L).Local (r.lay.prod L) (fun p => (f p.1, p.2)) :=
    fun i _ _ g => ⟨hf i g.1, g.2⟩
  refine ⟨_, hp.pull a, fun _ => hb _, fun x => ?_⟩
  rw [he]
  exact (finsum_eq_of_bijective f f.bijective (fun i => by rw [hv])).symm

lemma local_mul {f : X → r.X} (hf : L.Local r.lay f)
    {g : X → ℂ} (hg : L.Pure g) (hb : ∀ x, ‖g x‖ ≤ B k) :
    Realizes r L k (fun x => r.val (f x) * g x) := by
  let := Fintype.ofFinite r.X
  let a := r.lay.local_snd L
  refine iff_sum.mpr ⟨_,
    (hg.pull a).mul (Layout.pure_eq (r.lay.local_fst L) (hf.comp a)), ?_, ?_⟩
  · intro p
    split
    · rw [mul_one]; exact hb _
    · rw [mul_zero, norm_zero]; exact B_nn _
  · intro x
    simp

lemma refl (r : Raw S) (k : ℕ) : Realizes r r.lay k r.val := by
  simpa using local_mul (r := r) (k := k) r.lay.local_id
    (r.lay.pure_const (1:ℂ)) (by intro; rw [norm_one]; exact one_le_B _)

lemma factor (h : r.Bounded k) (g : (r.prod s).Bounded l) :
    Realizes (r.prod s) r.lay (k + l) r.val := by
  obtain ⟨y, hy⟩ := Raw.lower_factor h g
  have hn := inv_pos.mpr (B_pos (k + l))
  have hne := norm_pos_iff.mp (hn.trans_le hy)
  have hf : r.lay.Local (r.prod s).lay (fun x => (x, y)) :=
    r.lay.local_id.prod (r.lay.local_const s.lay y)
  refine (local_mul hf (r.lay.pure_const (s.val y)⁻¹) ?_).congr (fun x => ?_)
  · intro x
    rw [norm_inv]
    simpa using inv_anti₀ hn hy
  · exact mul_inv_cancel_right₀ hne _

lemma of_dvd (h : r.Bounded k) (g : s.Bounded l) (d : r.obj ∣ s.obj) :
    Realizes s r.lay (k + l) r.val := by
  obtain ⟨x, e⟩ := d
  obtain ⟨t, rfl⟩ := x.exists_rep
  rw [← Raw.prod_obj] at e
  exact (factor h (g.iso (Raw.obj_eq.mp e))).source e.symm

lemma prod (h : Realizes r L k T) {U} (g : Realizes s M l U) :
    Realizes (r.prod s) (L.prod M) (k + l) (tmul T U) := by
  let := Fintype.ofFinite r.X
  let := Fintype.ofFinite s.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨G, gp, gb, ge⟩ := iff_sum.mp g
  let D := (r.lay.prod s.lay).prod (L.prod M)
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2.1)) :=
    fun _ _ _ h => ⟨h.1.1, h.2.1⟩
  have b : D.Local (s.lay.prod M) (fun p => (p.1.2, p.2.2)) :=
    fun _ _ _ h => ⟨h.1.2, h.2.2⟩
  refine iff_sum.mpr ⟨_, (hp.pull a).mul (gp.pull b), ?_, ?_⟩
  · intro p
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro p
    rw [tmul_apply, he, ge, Finset.sum_mul_sum, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => mul_mul_mul_comm (r.val i) _ (s.val j) _

lemma change_target (h : Realizes r s.lay k s.val) (e : s.obj = t.obj) :
    Realizes r t.lay k t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp e.symm
  (h.pull hf).congr (fun _ => (hv _).symm)

lemma power (h : Realizes r s.lay k s.val) (n : ℕ) :
    Realizes (r.power n) (s.power n).lay (k * n) (s.power n).val := by
  induction n with
  | zero =>
    exact change_target (refl _ _) (by simp)
  | succ n ih =>
    rw [Nat.mul_succ]
    have g : Realizes _ ((s.power n).prod s).lay _ ((s.power n).prod s).val := ih.prod h
    exact change_target (g.source (by simp [pow_succ])) (by simp [pow_succ])

lemma exists_of_res [Finite X] (h : r.lay.Res r.val L T) : ∃ k, Realizes r L k T := by
  obtain ⟨F, hp, he⟩ := h
  obtain ⟨k, hk⟩ := exists_forall_le_B (fun p => ‖F p‖)
  exact ⟨k, F, hp, hk, he⟩

/-- Compose another pure kernel, paying for its size and the intermediate dimension. -/
lemma post [Fintype X] (h : Realizes r L k T) {G : X × Y → ℂ}
    (gp : (L.prod M).Pure G) (gb : ∀ p, ‖G p‖ ≤ B l)
    {d : ℕ} (hc : Nat.card X ≤ 2 ^ d) :
    Realizes r M (d + (k + l)) (fun y => ∑ x, T x * G (x, y)) := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  let D := (r.lay.prod M).prod L
  have a : D.Local (r.lay.prod L) (fun p => (p.1.1, p.2)) :=
    fun _ _ _ h => ⟨h.1.1, h.2⟩
  have b : D.Local (L.prod M) (fun p => (p.2, p.1.2)) :=
    fun _ _ _ h => ⟨h.2, h.1.2⟩
  refine iff_sum.mpr ⟨_, ((hp.pull a).mul (gp.pull b)).contract, ?_, ?_⟩
  · intro p
    rw [B_add]
    refine norm_total_le hc (B_nn _) (fun x => ?_)
    rw [norm_mul, B_add]
    exact mul_le_mul (hb _) (gb _) (norm_nonneg _) (B_nn _)
  · intro y
    simp_rw [he, Finset.sum_mul, Finset.mul_sum, mul_assoc]
    exact Finset.sum_comm

/-- Multiplexing using wires. For each label i, push r forward by an i-dependent
local map and multiply by a scalar. Add these using one restriction, consuming only
one r (and a star of label wires). -/
lemma mux [Fintype S] [Fintype r.X] [Fintype I] [Nonempty I] [DecidableEq X]
    (a : S) (f : I → r.X → X) (hf : ∀ i, r.lay.Local L (f i))
    (c : I → ℂ) (hc : ∀ i, ‖c i‖ ≤ B k) :
    Realizes (r.prod (Raw.star a I)) L k
      (fun x => ∑ i, ∑ u, if f i u = x then r.val u * c i else 0) := by
  let D : Layout S ((r.X × (S → I × I)) × X) := (r.lay.prod (Raw.star a I).lay).prod L
  -- Center reads first endpoints; select only constant labels and apply the scalar.
  let weight (g : S → I) : ℂ := if ∀ b, g b = g a then c (g a) else 0
  let w (l : S → I × I) := weight (fun b => (l b).1)
  have hw : D.At a (fun p => w p.1.2) :=
    fun _ _ h => congrArg weight (funext (fun b => (h.1.2 b).1 rfl))
  -- Each site reads its label at second endpoint and applies the local function.
  let gate (b : S) (p : ((r.X × (S → I × I)) × X)) : ℂ :=
    if L.coord b (f (p.1.2 b).2 p.1.1) = L.coord b p.2 then 1 else 0
  have hg (b : S) : D.At b (gate b) := by
    intro p q h
    dsimp only [gate]
    simp only [(h.1.2 b).2 rfl,
      (L.coord_eq_iff ..).mpr h.2,
      (L.coord_eq_iff ..).mpr (hf (q.1.2 b).2 b h.1.1)]
  let F (p : ((r.X × (S → I × I)) × X)) := w p.1.2 * ∏ b, gate b p
  refine iff_sum.mpr ⟨F, hw.pure.mul (Layout.pure_prod (fun b _ => (hg b).pure)), ?_, ?_⟩
  · intro p
    have hw : ‖w p.1.2‖ ≤ B k := by
      dsimp only [w, weight]
      split
      · exact hc _
      · rw [norm_zero]; exact B_nn _
    simp only [F, gate, Finset.prod_boole]
    split
    · rw [mul_one]; exact hw
    · rw [mul_zero, norm_zero]; exact B_nn _
  intro x
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  let d (i : I) (_ : S) := (i, i)
  refine Fintype.sum_of_injective d
    (fun _ _ h => congrArg Prod.fst (congrFun h a)) _ _ ?_ ?_
  · intro l hl
    change r.val u * (∏ b, wire I ℂ (l b)) * _ = 0
    by_cases he : ∀ b, (l b).1 = (l b).2
    · have hn : ¬ ∀ b, (l b).1 = (l a).1 := fun h =>
        hl ⟨(l a).1, funext fun b => Prod.ext (h b).symm ((h b).symm.trans (he b))⟩
      simp [F, w, weight, hn]
    · simp [wire, Finset.prod_boole, he]
  · intro i
    have eq : (∀ b, L.rel b (f i u) x) ↔ f i u = x :=
      ⟨L.separate, fun h => h ▸ fun _ => L.refl ..⟩
    change _ = r.val u * (∏ b, wire I ℂ (d i b)) * _
    simp [d, wire, F, w, weight, gate, Finset.prod_boole, eq]

lemma from_star [Fintype S] [Finite I] [Nonempty I]
    (a : S) (hc : Nat.card r.X ≤ Nat.card I) (h : ∀ x, ‖r.val x‖ ≤ B k) :
    Realizes (Raw.star a I) r.lay k r.val := by
  let := Fintype.ofFinite I
  let := Fintype.ofFinite r.X
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  obtain ⟨g, hg⟩ := e.injective.hasLeftInverse
  let c (i : I) := if e (g i) = i then r.val (g i) else 0
  have hb (i) : ‖c i‖ ≤ B k := by
    dsimp only [c]
    split
    · exact h _
    · rw [norm_zero]; exact B_nn _
  have hm := mux (L := r.lay) (r := Raw.one S) a
    (fun i _ => g i) (fun _ => Layout.local_const _ _ _) c hb
  refine (hm.source (by simp)).congr ?_
  intro x
  change ∑ i, ∑ _ : Unit, (if g i = x then 1 * c i else 0) = _
  simp only [Fintype.sum_unique, one_mul]
  rw [Finset.sum_eq_single_of_mem (e x) (Finset.mem_univ _)]
  · simp [c, hg x]
  · intro i _ hne
    split
    · rename_i hi; simp [c, hi, Ne.symm hne]
    · rfl

end Realizes

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Simulation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

local notation "gi" => GaussianInt.toComplex

variable {S S' X Y I : Type} {m : Mode}
variable {p q d k l : ℕ}

/-- Approximate agreement in the given mode and precision. -/
def Close : Mode → ℕ → ℂ → ℂ → Prop
  | .strict, _, x, y => x = y
  | .mod, p, x, y => ∃ a, ‖x - y - 2 ^ p * gi a‖ ≤ (B p)⁻¹

lemma inv_B_nn (k : ℕ) : 0 ≤ (B k)⁻¹ := inv_nonneg.mpr (B_nn k)

lemma B_mul_inv (k l : ℕ) : B k * (B (l + k))⁻¹ = (B l)⁻¹ := by
  rw [add_comm, B_add, mul_inv, ← mul_assoc, mul_inv_cancel₀ (B_pos k).ne', one_mul]

lemma half_B (k : ℕ) : (B (k + 1))⁻¹ + (B (k + 1))⁻¹ = (B k)⁻¹ := by
  rw [← two_mul, show (2 : ℝ) = B 1 from (pow_one _).symm, B_mul_inv]

section Close
variable {x y z : ℂ}

lemma Close.of_norm (h : ‖x - y‖ ≤ (B p)⁻¹) : Close .mod p x y :=
  ⟨0, by simpa using h⟩

lemma Close.refl (x : ℂ) : Close m p x x := by
  cases m with
  | strict => rfl
  | mod => exact .of_norm (by rw [sub_self, norm_zero]; exact inv_B_nn _)

lemma Close.mono (h : Close m q x y) (hp : p ≤ q) : Close m p x y := by
  cases m with
  | strict => exact h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hp
    refine ⟨2 ^ k * a, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add]
    exact ha.trans (B_inv_mono hp)

lemma Close.sum [Fintype I] {f g : I → ℂ} (hc : Nat.card I ≤ 2 ^ k)
    (h : ∀ i, Close m (p + k) (f i) (g i)) :
    Close m p (∑ i, f i) (∑ i, g i) := by
  cases m with
  | strict => exact Finset.sum_congr rfl fun i _ => h i
  | mod =>
    simp only [Close] at h
    choose a ha using h
    refine ⟨2 ^ k * ∑ i, a i, ?_⟩
    rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, map_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    exact (norm_total_le hc (inv_B_nn _) ha).trans_eq (B_mul_inv ..)

lemma Close.trans (h : Close m (p + 1) x y) (g : Close m (p + 1) y z) :
    Close m p x z := by
  cases m with
  | strict => exact Eq.trans h g
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨b, hb⟩ := g
    refine ⟨2 * (a + b), ?_⟩
    rw [map_mul, map_ofNat, ← mul_assoc, ← pow_succ, map_add, mul_add,
      ← sub_add_sub_cancel x y z, add_sub_add_comm]
    exact (norm_add_le ..).trans ((add_le_add ha hb).trans_eq (half_B _))

lemma Close.mul (h : Close m (p + k) x y)
    (hz : m = .mod → Dyadic k z ∧ ‖z‖ ≤ B k) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    obtain ⟨a, ha⟩ := h
    obtain ⟨⟨b, hb⟩, hn⟩ := hz rfl
    refine ⟨b * a, ?_⟩
    rw [map_mul, ← hb, mul_right_comm (2 ^ k), ← mul_assoc, ← mul_assoc,
      ← pow_add, ← sub_mul, ← sub_mul, norm_mul, mul_comm]
    exact (mul_le_mul hn ha (norm_nonneg _) (B_nn _)).trans_eq (B_mul_inv ..)

lemma Close.mul_bit (h : Close m p x y) (hz : m = .mod → z = 0 ∨ z = 1) :
    Close m p (x * z) (y * z) := by
  cases m with
  | strict => exact congrArg (· * z) h
  | mod =>
    rcases hz rfl with rfl | rfl
    · rw [mul_zero, mul_zero]
      exact .refl _
    · rwa [mul_one, mul_one]

end Close

/-! ### Rounding pure tensors -/

lemma bounded_factors [Fintype S] [Nonempty S] [Finite X]
    {L : Layout S X} {F : X → ℂ} (hp : L.Pure F) (hb : ∀ x, ‖F x‖ ≤ B k) :
    ∃ f : S → X → ℂ, (∀ s, L.At s (f s)) ∧
      (∀ s x, ‖f s x‖ ≤ B k) ∧ ∀ x, F x = ∏ s, f s x := by
  classical
  by_cases h : ∀ x, F x = 0
  · refine ⟨fun _ _ => 0, fun _ _ _ _ => rfl, ?_, ?_⟩
    · intro _ _; rw [norm_zero]; exact B_nn _
    · intro x; simp [h]
  obtain ⟨y, hy⟩ := not_forall.mp h
  have : Nonempty X := ⟨y⟩
  obtain ⟨g, hg, he⟩ := hp.factor_all
  choose p hmax using fun s => Finite.exists_max (fun x => ‖g s x‖)
  obtain ⟨z, hz⟩ := L.glue y p
  have hm (s x) : ‖g s x‖ ≤ ‖g s z‖ := by
    rw [hg s _ _ (hz s)]
    exact hmax s x
  have hn (s) : 0 < ‖g s z‖ := by
    change F y ≠ 0 at hy
    rw [he, Finset.prod_ne_zero_iff] at hy
    exact (norm_pos_iff.mpr (hy _ (Finset.mem_univ s))).trans_le (hm s y)
  have hz0 : F z ≠ 0 := by
    rw [he, Finset.prod_ne_zero_iff]
    exact fun s _ => norm_pos_iff.mp (hn s)
  let a := Classical.arbitrary S
  let c (s : S) := if s = a then F z else 1
  refine ⟨fun s x => c s * (g s x / g s z), ?_, ?_, ?_⟩
  · exact fun s => (hg s).then_apply (fun w => c s * (w / g s z))
  · intro s x
    rw [norm_mul, norm_div]
    refine (mul_le_of_le_one_right (norm_nonneg _) ((div_le_one (hn s)).mpr (hm s x))).trans ?_
    dsimp only [c]
    split
    · exact hb z
    · rw [norm_one]; exact one_le_B _
  · intro x
    have hc : ∏ s, c s = F z := by simp [c]
    rw [Finset.prod_mul_distrib, hc, Finset.prod_div_distrib, ← he x, ← he z,
      mul_div_cancel₀ _ hz0]

lemma norm_prod_B (s : Finset I) {f : I → ℂ} (hf : ∀ i, ‖f i‖ ≤ B k) :
    ‖∏ i ∈ s, f i‖ ≤ B (k * s.card) := by
  rw [norm_prod, B_mul, ← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hf i)

lemma perturb_prod (s : Finset I) {f g : I → ℂ} {ε : ℝ}
    (hf : ∀ i, ‖f i‖ ≤ B k) (hg : ∀ i, ‖g i‖ ≤ B k)
    (hε : 0 ≤ ε) (he : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ B ((k + 1) * s.card) * ε := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hε
  | insert i s hi ih =>
    let l := (k + 1) * s.card
    have ew : B ((k + 1) * (insert i s).card) * ε =
        B k * (B l * ε) + B (l + k) * ε := by
      rw [Finset.card_insert_of_notMem hi, mul_add, mul_one,
        ← add_assoc, B_add _ 1, show B 1 = 2 from pow_one _]
      change B (l + k) * 2 * ε = _
      rw [mul_two, add_mul, B_add, mul_comm (B l), mul_assoc]
    rw [ew, Finset.prod_insert hi, Finset.prod_insert hi]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (f i * ∏ j ∈ s, g j) _).trans ?_
    rw [← mul_sub, ← sub_mul, norm_mul, norm_mul, mul_comm ‖f i - g i‖]
    refine add_le_add (mul_le_mul (hf i) ih (norm_nonneg _) (B_nn _))
      (mul_le_mul ?_ (he i) (norm_nonneg _) (B_nn _))
    refine (norm_prod_B s hg).trans (B_mono ?_)
    unfold l
    rw [Nat.add_mul]
    omega

lemma exists_dyadic (p : ℕ) (z : ℂ) :
    ∃ w, Dyadic p w ∧ ‖z - w‖ ≤ (B p)⁻¹ := by
  let y := 2 ^ p * z
  let a : GaussianInt := ⟨round y.re, round y.im⟩
  let w := gi a / 2 ^ p
  have e : 2 ^ p * w = gi a := mul_div_cancel₀ _ (by simp)
  refine ⟨w, ⟨a, e⟩, ?_⟩
  rw [← one_div, le_div_iff₀' (B_pos p)]
  rw [show B p = ‖(2:ℂ) ^ p‖ by simp [B], ← norm_mul, mul_sub, e]
  refine (Complex.norm_le_abs_re_add_abs_im (y - gi a)).trans ?_
  rw [Complex.sub_re, Complex.sub_im, GaussianInt.re_toComplex, GaussianInt.im_toComplex]
  exact (add_le_add (abs_sub_round _) (abs_sub_round _)).trans (by norm_num)

section Round
variable [Fintype S] [Nonempty S]
  {r : Raw S} {L : Layout S X} {T : X → ℂ}

lemma Realizes.round_factors [Fintype r.X] [Finite X]
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    ∃ g : S → r.X × X → ℂ,
      (∀ s, (r.lay.prod L).At s (g s)) ∧
      (∀ s p, Dyadic (roundCost S * k) (g s p)) ∧
      (∀ s p, ‖g s p‖ ≤ B (roundCost S * k)) ∧
      ∀ x, Close .mod k (T x) (∑ i, r.val i * ∏ s, g s (i, x)) := by
  obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
  obtain ⟨f, hf, hfb, hfe⟩ := bounded_factors hp hb
  let q := roundCost S * k
  choose d hd de using exists_dyadic q
  let g s p := d (f s p)
  have gb (s p) : ‖g s p‖ ≤ B (k + 1) := by
    refine (norm_le_insert' (g s p) (f s p)).trans ?_
    rw [B_add, show B 1 = 2 from pow_one _, mul_two]
    rw [norm_sub_rev]
    exact add_le_add (hfb s p) ((de _).trans ((inv_le_one_of_one_le₀ (one_le_B _)).trans (one_le_B _)))
  have hq : q = 3 * k + (3 * k) * Fintype.card S := by
    rw [← Nat.card_eq_fintype_card, mul_right_comm, ← add_mul]
    rfl
  refine ⟨g, fun s => (hf s).then_apply d, fun _ _ => hd _,
    fun s p => (gb s p).trans (B_mono (show k + 1 ≤ q by omega)), fun x => ?_⟩
  rw [he]
  refine Close.sum hr.card fun i => Close.of_norm ?_
  rw [← mul_sub, norm_mul, ← B_mul_inv k]
  refine mul_le_mul (hr.norm_le i) ?_ (norm_nonneg _) (B_nn _)
  rw [hfe]
  refine (perturb_prod Finset.univ
    (fun s => (hfb s _).trans (B_mono (Nat.le_succ k)))
    (fun s => gb s _) (inv_B_nn q) (fun _ => de _)).trans ?_
  rw [Finset.card_univ, hq, show k + k + k = 3 * k by omega, ← B_mul_inv (3 * k * Fintype.card S) (3 * k)]
  exact mul_le_mul_of_nonneg_right (B_mono (Nat.mul_le_mul_right _ (by omega))) (inv_B_nn _)

lemma Realizes.round_kernel [Fintype r.X] [Finite X] (m : Mode)
    (hk : 1 ≤ k) (hr : r.Bounded k) (h : Realizes r L k T) :
    let d := roundCost S * k * Fintype.card S
    ∃ F : r.X × X → ℂ, (r.lay.prod L).Pure F ∧
      (∀ p, ‖F p‖ ≤ B d) ∧ (∀ p, m = .mod → Dyadic d (F p)) ∧
      ∀ x, Close m k (T x) (∑ i, r.val i * F (i, x)) := by
  cases m with
  | strict =>
    obtain ⟨F, hp, hb, he⟩ := iff_sum.mp h
    refine ⟨F, hp, fun p => (hb p).trans (B_mono ?_), by simp, he⟩
    exact le_trans (Nat.le_mul_of_pos_left k (by unfold roundCost; omega))
      (Nat.le_mul_of_pos_right _ Fintype.card_pos)
  | mod =>
    obtain ⟨g, hg, hd, hb, he⟩ := h.round_factors hk hr
    refine ⟨_, Layout.pure_prod (fun s _ => (hg s).pure), ?_, ?_, he⟩
    · intro p
      simpa using norm_prod_B Finset.univ (fun s => hb s p)
    · intro p _
      choose a ha using fun s => hd s p
      exact ⟨∏ s, a s, by
        rw [map_prod]
        simp_rw [← ha, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
        rw [pow_mul]⟩

end Round

/-! ### Simulations -/

/-- One piece is available from a supply. -/
def Avail (A : Set (Obj S)) (L : Layout S X) (k : ℕ) (T : X → ℂ) : Prop :=
  ∃ r : Raw S, r.obj ∈ A ∧ Realizes r L k T

/-- Simulate `T` from resources `A`, in mode `m` at precision `p`, with entropy budget `h`
and kernel bound parameter `k`. -/
def Sim (m : Mode) (A : Set (Obj S)) (p h k : ℕ) (L : Layout S X) (T : X → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (G : I → X → ℂ), Nat.card I ≤ 2 ^ h ∧
    (∀ i, Avail A L k (G i)) ∧ ∀ x, Close m p (T x) (∑ i, G i x)

variable {A D : Set (Obj S)} {L : Layout S X} {M : Layout S Y}
variable {T U : X → ℂ} {r s t : Raw S} {h e : ℕ}

lemma Avail.sim (ha : Avail A L k T) : Sim m A p h k L T :=
  ⟨Unit, inferInstance, fun _ => T, by rw [Nat.card_unique]; exact Nat.one_le_pow _ _ (by decide),
    fun _ => ha, fun x => by rw [Fintype.sum_unique]; exact Close.refl _⟩

lemma Realizes.sim (hr : r.obj ∈ A) (hg : Realizes r L k T) : Sim m A p h k L T :=
  Avail.sim ⟨_, hr, hg⟩

namespace Sim

lemma congr (hs : Sim m A p h k L T) (he : ∀ x, T x = U x) :
    Sim m A p h k L U :=
  funext he ▸ hs

lemma mono (hs : Sim m A p h k L T) (hp : q ≤ p) (hh : h ≤ e) (hk : k ≤ l) :
    Sim m A q e l L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc.trans (Nat.pow_le_pow_right (by decide) hh), fun i => ?_,
    fun x => (he x).mono hp⟩
  obtain ⟨r, hr, h⟩ := hg i
  exact ⟨r, hr, h.mono hk⟩

lemma of_strict (hs : Sim .strict A q h k L T) : Sim m A p h k L T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  exact ⟨I, inst, G, hc, hg, fun x => by
    rw [show T x = _ from he x]; exact Close.refl _⟩

lemma of_close (hs : Sim m A (p + 1) h k L T) (hu : ∀ x, Close m (p + 1) (U x) (T x)) :
    Sim m A p h k L U :=
  let ⟨I, inst, G, hc, hg, he⟩ := hs
  ⟨I, inst, G, hc, hg, fun x => (hu x).trans (he x)⟩

lemma pull (hs : Sim m A p h k L T) {f : Y → X} (hf : M.Local L f) :
    Sim m A p h k M (fun y => T (f y)) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => G i (f y), hc, fun i => ?_, fun _ => he _⟩
  obtain ⟨r, hr, g⟩ := hg i
  exact ⟨r, hr, g.pull hf⟩

lemma iso (hs : Sim m A p h k r.lay r.val) (eq : r.obj = t.obj) :
    Sim m A p h k t.lay t.val :=
  let ⟨_, hf, hv⟩ := Raw.obj_eq.mp eq.symm
  (hs.pull hf).congr (fun _ => (hv _).symm)

/-- A site mapping chosen independently on each supplying object. -/
lemma relocate (hs : Sim m A p h k L T) {L' : Layout S' X} {A' : Set (Obj S')}
    (hf : ∀ x ∈ A, ∃ f : S → S', L.map f = L' ∧ Obj.map f x ∈ A') :
    Sim m A' p h k L' T := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, G, hc, fun i => ?_, he⟩
  obtain ⟨r, hr, g⟩ := hg i
  obtain ⟨f, rfl, h⟩ := hf _ hr
  exact ⟨r.map f, h, g.map f⟩

lemma prod (hs : Sim m A p h k L T) (r : Raw S) (hr : r.obj.Allowed m)
    (hD : ∀ x ∈ A, x * r.obj ∈ D) :
    Sim m D p h k (L.prod r.lay) (tmul T r.val) := by
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine ⟨I, inst, fun i => tmul (G i) r.val, hc, fun i => ?_, ?_⟩
  · obtain ⟨s, hs, g⟩ := hg i
    exact ⟨s.prod r, hD _ hs, g.prod (Realizes.refl r 0)⟩
  · intro x
    simp only [tmul_apply, ← Finset.sum_mul]
    exact (he x.1).mul_bit (fun hm => Obj.allowed_obj.mp hr hm _)

lemma sum [Fintype I] {G : I → X → ℂ} (hc : Nat.card I ≤ 2 ^ e)
    (hs : ∀ i, Sim m A (p + e) h k L (G i)) :
    Sim m A p (e + h) k L (fun x => ∑ i, G i x) := by
  unfold Sim at hs
  choose J inst G' hcard hg he using hs
  refine ⟨Sigma J, inferInstance, fun ij => G' ij.1 ij.2, ?_, fun ij => hg _ _, ?_⟩
  · simp only [Nat.card_eq_fintype_card] at *
    rw [Fintype.card_sigma, pow_add]
    exact (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hcard i)).trans (by
      rw [Finset.card_univ, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hc)
  · intro x
    rw [Fintype.sum_sigma]
    exact Close.sum hc fun i => he i x

lemma post [Fintype X] (hs : Sim m A (p + d + l) h k L T)
    (hc : Nat.card X ≤ 2 ^ d) {F : X × Y → ℂ} (hp : (L.prod M).Pure F)
    (hb : ∀ p, ‖F p‖ ≤ B l) (hd : ∀ p, m = .mod → Dyadic l (F p)) :
    Sim m A p h (d + (k + l)) M (fun y => ∑ x, T x * F (x, y)) := by
  obtain ⟨I, inst, G, hcard, hg, he⟩ := hs
  refine ⟨I, inst, fun i y => ∑ x, G i x * F (x, y), hcard, fun i => ?_, ?_⟩
  · obtain ⟨r, hr, g⟩ := hg i
    exact ⟨r, hr, g.post hp hb hc⟩
  · intro y
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul]
    exact Close.sum hc (fun x => (he x).mul (fun hm => ⟨hd _ hm, hb _⟩))

lemma realize [Fintype S] [Nonempty S] [Finite Y] (hq : p + 1 ≤ q)
    (hr : r.Bounded q)
    (hs : Sim m A (q + q + roundCost S * q * Fintype.card S) h k r.lay r.val)
    {G : Y → ℂ} (hg : Realizes r M q G) :
    Sim m A p h (q + (k + roundCost S * q * Fintype.card S)) M G := by
  let := Fintype.ofFinite r.X
  obtain ⟨F, hp, hb, hd, he⟩ := hg.round_kernel m (by omega) hr
  exact ((hs.post hr.card hp hb hd).mono hq le_rfl le_rfl).of_close
    (fun y => (he y).mono hq)

lemma compose [Fintype S] [Nonempty S] [Finite X]
    (hs : Sim m A (p + 1) e q L T) (hq : p + 1 + e + 1 ≤ q)
    (hb : ∀ x ∈ A, x.Bounded q)
    (hi : ∀ r : Raw S, r.obj ∈ A → Sim m D (inner S * q) h k r.lay r.val) :
    Sim m D p (e + h) (inner S * q + k) L T := by
  have eq : inner S * q = q + q + roundCost S * q * Fintype.card S := by
    rw [inner, Nat.card_eq_fintype_card, add_mul, two_mul, mul_right_comm]
  rw [eq] at hi
  obtain ⟨I, inst, G, hc, hg, he⟩ := hs
  refine (sum hc (fun i => ?_)).of_close he
  obtain ⟨r, hr, g⟩ := hg i
  exact ((hi r hr).realize hq (Obj.bounded_obj.mp (hb _ hr)) g).mono le_rfl le_rfl (by omega)

end Sim

/-! ### Comparisons of menus -/

open scoped Pointwise

/-- At one length (precision, entropy and kernel-bound bits are parameters). -/
def Play (m : Mode) (p h k : ℕ) (A D : Set (Obj S)) : Prop :=
  ∀ r : Raw S, r.obj ∈ A → Sim m D p h k r.lay r.val

namespace Play

lemma mk (hs : ∀ x ∈ A, ∃ r : Raw S, r.obj = x ∧ Sim m D p h k r.lay r.val) :
    Play m p h k A D :=
  fun _ hx =>
    let ⟨_, eq, hs⟩ := hs _ hx
    hs.iso eq

lemma singleton (hs : Sim m D p h k r.lay r.val) : Play m p h k {r.obj} D :=
  mk (by rintro _ rfl; exact ⟨_, rfl, hs⟩)

lemma of_subset (hs : A ⊆ D) : Play m p h k A D :=
  fun _ hx => Realizes.sim (hs hx) (Realizes.refl _ _)

lemma of_dvd (ha : ∀ x ∈ A, x.Bounded k) (hd : ∀ y ∈ D, y.Bounded l)
    (g : ∀ x ∈ A, ∃ y ∈ D, x ∣ y) :
    Play m p h (k + l) A D := by
  intro r hr
  obtain ⟨y, hy, d⟩ := g _ hr
  obtain ⟨s, rfl⟩ := y.exists_rep
  exact Realizes.sim hy (.of_dvd (ha _ hr) (hd _ hy) d)

lemma mul (hs : Play m p h k A D)
    (C : Set (Obj S)) (hc : ∀ z ∈ C, z.Allowed m) :
    Play m p h k (A * C) (D * C) := by
  apply mk
  intro _ hw
  obtain ⟨x, hx, z, hz, rfl⟩ := Set.mem_mul.mp hw
  obtain ⟨r, rfl⟩ := x.exists_rep
  obtain ⟨t, rfl⟩ := z.exists_rep
  exact ⟨r.prod t, rfl,
    (hs r hx).prod t (hc _ hz) (fun _ hy => Set.mul_mem_mul hy hz)⟩

lemma map (hs : Play m p h k A D) (f : S → S') :
    Play m p h k (Obj.map f '' A) (Obj.map f '' D) := by
  apply mk
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨r, rfl⟩ := x.exists_rep
  exact ⟨r.map f, rfl, (hs r hx).relocate
    (fun _ hy => ⟨f, rfl, Set.mem_image_of_mem _ hy⟩)⟩

lemma retract (f : S → S') {C : Set (Obj S')} (hs : Play m p h k (Obj.map f '' A) C)
    (move : ∀ z ∈ C, ∃ g, g ∘ f = id ∧ Obj.map g z ∈ D) :
    Play m p h k A D := by
  intro r hr
  refine (hs (r.map f) (Set.mem_image_of_mem _ hr)).relocate ?_
  intro z hz
  obtain ⟨g, he, hm⟩ := move z hz
  exact ⟨g, by change (r.lay.map f).map g = _; rw [← Layout.map_comp, he, Layout.map_id], hm⟩

end Play

open Filter

/-- An asymptotic comparison at precision rate p (bits per length)
and entropy budget 1/d (we will quantify over positive d). -/
def Run (m : Mode) (p d : ℕ) (a b : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, Play m (p * n) (n / d) (k * n) (a n) (b n)

/-- Exponential bound. -/
def ExpBound (a : ℕ → Set (Obj S)) : Prop :=
  ∃ k : ℕ, ∀ᶠ n in atTop, ∀ x ∈ a n, x.Bounded (k * n)

variable {a b c : ℕ → Set (Obj S)}

namespace Run

lemma of_subset (hs : ∀ n, a n ⊆ b n) : Run m p d a b :=
  ⟨0, Eventually.of_forall fun n => Play.of_subset (hs n)⟩

lemma of_strict (hs : Run .strict q d a b) : Run m p d a b :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono (fun _ g _ hx => (g _ hx).of_strict)⟩

lemma union (hs : Run m p d a c) (ht : Run m p d b c) :
    Run m p d (fun n => a n ∪ b n) c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := ht
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' r (hr | hr)
  · exact (g r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_left ..))
  · exact (g' r hr).mono le_rfl le_rfl (Nat.mul_le_mul_right n (le_max_right ..))

lemma mul (hs : Run m p d a b) (c : ℕ → Set (Obj S)) (hc : ∀ n, ∀ z ∈ c n, Obj.Allowed z m) :
    Run m p d (fun n => a n * c n) (fun n => b n * c n) :=
  let ⟨k, hk⟩ := hs
  ⟨k, hk.mono fun n g => g.mul _ (hc n)⟩

lemma of_dvd (ha : ExpBound a) (hb : ExpBound b)
    (g : ∀ᶠ n in atTop, ∀ x ∈ a n, ∃ y ∈ b n, x ∣ y) :
    Run m p d a b := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl, g] with n hk hl hg
  rw [add_mul]
  exact Play.of_dvd hk hl hg

lemma compose [Fintype S] [Nonempty S] (hs : Run m (p + 1) (d * 2) a b)
    (hb : ExpBound b)
    (hi : ∀ q, Run m q (d * 2) b c) : Run m p d a c := by
  obtain ⟨k, hk⟩ := hs
  obtain ⟨l, hl⟩ := hb
  let q := k + l + (p + 3)
  obtain ⟨u, hu⟩ := hi (Sim.inner S * q)
  refine ⟨Sim.inner S * q + u, ?_⟩
  filter_upwards [hk, hl, hu, eventually_ge_atTop 1] with n g hl gu hn
  rw [add_mul, mul_assoc]
  rw [mul_assoc] at gu
  intro r hr
  have g' := (g r hr).mono (q := p * n + 1) (by rw [add_mul]; omega) le_rfl
    (Nat.mul_le_mul_right n (show k ≤ q by dsimp [q]; omega))
  have cost : n / (d * 2) + n / (d * 2) ≤ n / d := by rw [← Nat.div_div_eq_div_mul]; omega
  refine (g'.compose ?_ ?_ gu).mono le_rfl cost le_rfl
  · have := Nat.div_le_self n (d * 2)
    unfold q
    rw [add_mul, add_mul p]
    omega
  · exact fun _ hx => (hl _ hx).mono (Nat.mul_le_mul_right _ (by dsimp [q]; omega))

end Run

lemma ExpBound.sample (ha : ExpBound a) (hk : 0 < k) : ExpBound (fun n => a (n / k)) := by
  obtain ⟨u, hu⟩ := ha
  refine ⟨u, ?_⟩
  filter_upwards [(tendsto_divide hk).eventually hu] with n h
  exact fun _ hx => (h _ hx).mono (Nat.mul_le_mul_left u (Nat.div_le_self ..))

lemma ExpBound.union (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n ∪ b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨max k l, ?_⟩
  filter_upwards [hk, hl]
  rintro n g g' x (hx|hx)
  · exact (g x hx).mono (Nat.mul_le_mul_right _ (le_max_left ..))
  · exact (g' x hx).mono (Nat.mul_le_mul_right _ (le_max_right ..))

lemma ExpBound.mul (ha : ExpBound a) (hb : ExpBound b) :
    ExpBound (fun n => a n * b n) := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨l, hl⟩ := hb
  refine ⟨k + l, ?_⟩
  filter_upwards [hk, hl] with n g g'
  intro _ h
  obtain ⟨x, hx, y, hy, rfl⟩ := Set.mem_mul.mp h
  rw [add_mul]
  exact (g x hx).mul (g' y hy)

lemma expBound_const (x : Obj S) : ExpBound (fun _ => {x}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  refine ⟨k, ?_⟩
  filter_upwards [eventually_gt_atTop 0]
  rintro n hn _ rfl
  exact hk.mono (Nat.le_mul_of_pos_right k hn)

lemma expBound_ray (x : Obj S) : ExpBound (fun n => {x ^ n}) := by
  obtain ⟨k, hk⟩ := x.exists_bounded
  exact ⟨k, Eventually.of_forall (by rintro n _ rfl; exact hk.pow n)⟩

lemma ExpBound.map (ha : ExpBound a) (f : S → S') :
    ExpBound (fun n => Obj.map f '' a n) :=
  let ⟨k, hk⟩ := ha
  ⟨k, hk.mono (by rintro n g _ ⟨x, hx, rfl⟩; exact (g x hx).map f)⟩

lemma Run.power_res (hrs : r.lay.Res r.val s.lay s.val) :
    Run m p d (fun n => {s.obj ^ n}) (fun n => {r.obj ^ n}) := by
  obtain ⟨k, hk⟩ := Realizes.exists_of_res hrs
  refine ⟨k, Eventually.of_forall (fun n => ?_)⟩
  dsimp only
  rw [← Raw.power_obj, ← Raw.power_obj]
  exact Play.singleton ((hk.power n).sim (Set.mem_singleton _))

lemma ExpBound.from_star [Fintype S] (ha : ExpBound a) (s : S) (m : Mode) :
    ∃ k : ℕ, ∀ p d, Run m p d a (fun n => {(Raw.star s (Fin 2)).obj ^ (k * n)}) := by
  obtain ⟨k, hk⟩ := ha
  refine ⟨k, fun p d => ⟨k, hk.mono (fun n g r hr => ?_)⟩⟩
  have hb := Obj.bounded_obj.mp (g _ hr)
  dsimp only
  rw [Raw.star_pow]
  refine Realizes.sim (Set.mem_singleton _) (.from_star s ?_ hb.norm_le)
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin]
  exact hb.card

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Trajectory
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

open scoped Pointwise
open Filter

@[ext]
structure Traj (S : Type) (m : Mode) where
  atN : ℕ → Set (Obj S)
  nonempty (n) : (atN n).Nonempty
  allowed (n) : ∀ x ∈ atN n, x.Allowed m
  bound : ExpBound atN

variable {S S' S'' : Type} {m : Mode}

namespace Traj

@[simp] lemma atN_inj {x y : Traj S m} : x.atN = y.atN ↔ x = y :=
  ⟨Traj.ext, congrArg _⟩

lemma extn {x y : Traj S m} (h : ∀ n, x.atN n = y.atN n) : x = y :=
  Traj.ext (funext h)

instance instPartialOrder : PartialOrder (Traj S m) := PartialOrder.lift atN (fun _ _ => Traj.ext)

instance instSemilatticeSup : SemilatticeSup (Traj S m) where
  sup x y := {
    atN n := x.atN n ∪ y.atN n
    nonempty n := (x.nonempty n).mono Set.subset_union_left
    allowed n z hz := hz.elim (x.allowed n z) (y.allowed n z)
    bound := x.bound.union y.bound
  }
  le_sup_left _ _ _ := Set.subset_union_left
  le_sup_right _ _ _ := Set.subset_union_right
  sup_le _ _ _ h g n := Set.union_subset (h n) (g n)

def konst (x : Obj S) (hx : x.Allowed m) : Traj S m where
  atN _ := {x}
  nonempty _ := Set.singleton_nonempty _
  allowed := by rintro _ _ rfl; exact hx
  bound := expBound_const _

instance instOne : One (Traj S m) := ⟨konst 1 Obj.allowed_one⟩

instance instMul : Mul (Traj S m) where
  mul x y := {
    atN n := x.atN n * y.atN n
    nonempty n := (x.nonempty n).mul (y.nonempty n)
    allowed n := by
      rintro _ h
      obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp h
      exact (x.allowed n a ha).mul (y.allowed n b hb)
    bound := x.bound.mul y.bound
  }

instance instCommMonoid : CommMonoid (Traj S m) where
  one_mul x := extn fun n => one_mul (x.atN n)
  mul_one x := extn fun n => mul_one (x.atN n)
  mul_assoc x y z := extn fun n => mul_assoc (x.atN n) (y.atN n) (z.atN n)
  mul_comm x y := extn fun n => mul_comm (x.atN n) (y.atN n)

instance instSupDistrib : SupDistrib (Traj S m) where
  sup_mul _ _ _ := extn fun _ => Set.union_mul

def eval (n : ℕ) : Traj S m →* Set (Obj S) where
  toFun x := x.atN n
  map_mul' _ _ := rfl
  map_one' := rfl

@[simp] lemma one_atN (n : ℕ) : (1 : Traj S m).atN n = 1 := rfl

@[simp] lemma mul_atN (x y : Traj S m) (n) :
    (x * y).atN n = x.atN n * y.atN n := rfl

@[simp] lemma pow_atN (x : Traj S m) (k n : ℕ) :
    (x ^ k).atN n = x.atN n ^ k := map_pow (eval n) x k

@[simp] lemma sup_atN (x y : Traj S m) (n) :
    (x ⊔ y).atN n = x.atN n ∪ y.atN n := rfl

lemma le_iff {x y : Traj S m} : x ≤ y ↔ ∀ n, x.atN n ⊆ y.atN n := Iff.rfl

def map (f : S → S') : Traj S m →* Traj S' m where
  toFun x := {
    atN n := Obj.map f '' x.atN n
    nonempty n := (x.nonempty n).image _
    allowed := by
      rintro n _ ⟨a, ha, rfl⟩
      exact (x.allowed _ a ha).map _
    bound := x.bound.map _
  }
  map_one' := extn fun _ => show Obj.map f '' {1} = {1} by rw [Set.image_singleton, map_one]
  map_mul' _ _ := extn fun _ => Set.image_mul _

@[simp] lemma map_atN (f : S → S') (x : Traj S m) (n) :
    (map f x).atN n = Obj.map f '' x.atN n := rfl

lemma map_sup (f : S → S') (x y : Traj S m) : map f (x ⊔ y) = map f x ⊔ map f y :=
  extn fun _ => Set.image_union ..

lemma map_map (f : S → S') (g : S' → S'') (x : Traj S m) :
    map g (map f x) = map (g ∘ f) x := by
  refine extn (fun n => ?_)
  rw [map_atN, map_atN, map_atN, Set.image_image, funext (Obj.map_map f g)]

@[simp] lemma map_id (x : Traj S m) : map id x = x := by
  refine extn (fun n => ?_)
  rw [map_atN, show (Obj.map id : Obj S → Obj S) = id from funext Obj.map_id, Set.image_id]

def sample {k : ℕ} (hk : 0 < k) : Traj S m →* Traj S m where
  toFun x := {
    atN n := x.atN (n / k)
    nonempty _ := x.nonempty _
    allowed _ := x.allowed _
    bound := x.bound.sample hk
  }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] lemma sample_atN {k : ℕ} (hk : 0 < k) (x : Traj S m) (n) :
    (sample hk x).atN n = x.atN (n / k) := rfl

/-- Change mode of trajectory from modular to strict (more objects allowed). -/
def lift : Traj S .mod →* Traj S .strict where
  toFun x := {
    atN := x.atN
    nonempty := x.nonempty
    allowed := fun _ _ _ => Obj.allowed_strict _
    bound := x.bound
  }
  map_one' := rfl
  map_mul' _ _ := rfl

end Traj

/-- Transaction (simulation) preorder: arbitrarily high precision rate
and low entropy rate. -/
def Tx (x y : Traj S m) : Prop :=
  ∀ p d, 0 < d → Run m p d x.atN y.atN

variable {x y z : Traj S m}

lemma Tx.of_le (h : x ≤ y) : Tx x y := fun _ _ _ => Run.of_subset h

lemma Tx.of_dvd (h : ∀ᶠ n in atTop, ∀ a ∈ x.atN n, ∃ b ∈ y.atN n, a ∣ b) : Tx x y :=
  fun _ _ _ => Run.of_dvd x.bound y.bound h

lemma Tx.trans [Fintype S] [Nonempty S] (h : Tx x y) (g : Tx y z) : Tx x z :=
  fun p d hd =>
    have hpos : 0 < d * 2 := by omega
    (h (p + 1) _ hpos).compose y.bound (fun q => g q _ hpos)

lemma tx_compatible [Fintype S] [Nonempty S] : Compatible (Tx (S := S) (m := m)) where
  of_le := Tx.of_le
  trans := Tx.trans
  mul_right z h p d hd := (h p d hd).mul _ z.allowed
  sup_le h g p d hd := (h p d hd).union (g p d hd)
  one_le x := by
    refine Tx.of_dvd (Eventually.of_forall (fun n a ha => ?_))
    obtain ⟨b, hb⟩ := x.nonempty n
    exact ⟨b, hb, by rw [Set.mem_one.mp ha]; exact one_dvd _⟩

lemma Tx.map (h : Tx x y) (f : S → S') : Tx (Traj.map f x) (Traj.map f y) :=
  fun p d hd =>
    let ⟨k, hk⟩ := h p d hd
    ⟨k, hk.mono (fun _ g => g.map f)⟩

/-! ### Individual objects and units -/

open Classical in
/-- Powers trajectory. Defaults to one for disallowed objects. -/
def ray (m : Mode) (a : Obj S) : Traj S m :=
  if ha : a.Allowed m then
    ⟨(fun n => {a ^ n}), (fun _ => Set.singleton_nonempty _),
      (by rintro n _ rfl; exact ha.pow n), expBound_ray _⟩
  else 1

variable {a b : Obj S}

lemma ray_atN (ha : a.Allowed m) (n) : (ray m a).atN n = {a ^ n} := by
  rw [ray, dite_eq_left ha]

lemma ray_one : ray m (1 : Obj S) = 1 :=
  Traj.extn fun n => by rw [ray_atN Obj.allowed_one, one_pow]; rfl

lemma ray_mul (ha : a.Allowed m) (hb : b.Allowed m) :
    ray m (a * b) = ray m a * ray m b :=
  Traj.extn fun n => by
    rw [ray_atN (ha.mul hb), Traj.mul_atN, ray_atN ha, ray_atN hb,
      Set.singleton_mul_singleton, mul_pow]

lemma ray_pow (ha : a.Allowed m) (k : ℕ) :
    ray m (a ^ k) = ray m a ^ k :=
  Traj.extn fun n => by
    rw [ray_atN (ha.pow k), Traj.pow_atN, ray_atN ha, Set.singleton_pow,
      ← pow_mul, ← pow_mul, mul_comm]

lemma ray_prod {I : Type} (s : Finset I) {f : I → Obj S} (hf : ∀ i, (f i).Allowed m) :
    ray m (∏ i ∈ s, f i) = ∏ i ∈ s, ray m (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty, ray_one]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, ray_mul (hf i) (Obj.allowed_prod _ hf), ih]

lemma map_ray (ha : a.Allowed m) (f : S → S') :
    Traj.map f (ray m a) = ray m (Obj.map f a) :=
  Traj.extn fun n => by
    rw [Traj.map_atN, ray_atN ha, ray_atN (ha.map f), Set.image_singleton, map_pow]

lemma lift_ray (ha : a.Allowed .mod) :
    Traj.lift (ray .mod a) = ray .strict a :=
  Traj.extn fun n => (ray_atN ha n).trans (ray_atN (Obj.allowed_strict a) n).symm

lemma Tx.ray_res {r s : Raw S} (hr : r.obj.Allowed m) (hs : s.obj.Allowed m)
    (h : r.lay.Res r.val s.lay s.val) :
    Tx (ray m s.obj) (ray m r.obj) := by
  intro p d _
  rw [funext (ray_atN hr), funext (ray_atN hs)]
  exact Run.power_res h

lemma star_unit [Fintype S] (s : S) :
    IsPowerUnit Tx (ray m (Raw.star s (Fin 2)).obj) := by
  intro x
  obtain ⟨k, hk⟩ := x.bound.from_star s m
  refine ⟨k, ?_⟩
  have ha : (Raw.star s (Fin 2)).obj.Allowed m := Raw.star_allowed _
  rw [← ray_pow ha]
  intro p d _
  rw [funext (ray_atN (ha.pow k))]
  simp_rw [← pow_mul]
  exact hk p d

section Finite
variable [Fintype S] [Nonempty S]

/-! ### Root-stable comparison -/

/-- The two directions of stability under sampling at n/k and taking kth power.
We need one direction for each side of the desired comparison. -/
structure Stable (x : Traj S m) : Prop where
  entry {k : ℕ} (hk : 0 < k) : Tx x (Traj.sample hk (x ^ k))
  exit {k : ℕ} (hk : 0 < k) : Tx (Traj.sample hk (x ^ k)) x

/-! ### Price extensions -/

lemma IsPrice.extend_strict {v : Traj S .mod → ℝ} (hv : IsPrice Tx v) :
    ∃ w, IsPrice Tx w ∧ ∀ x, w (Traj.lift x) = v x := by
  let s := Classical.arbitrary S
  refine tx_compatible.extend_image hv Traj.lift (fun _ _ => rfl)
    (fun _ _ h p d hd => (h p d hd).of_strict) (u := ray .mod (Raw.star s (Fin 2)).obj) ?_
  rw [lift_ray (Raw.star_allowed _)]
  exact star_unit s

end Finite

/-- Relocate sites; choice of where they go can depend on the object in the menu. -/
def Moves (f : S → S') (u : Traj S' m) (x : Traj S m) : Prop :=
  ∀ n a, a ∈ u.atN n → ∃ g, g ∘ f = id ∧ Obj.map g a ∈ x.atN n

variable {f : S → S'} {u w : Traj S' m}

lemma Moves.retract {g : S' → S} (hg : g ∘ f = id) (u : Traj S' m) :
    Moves f u (Traj.map g u) :=
  fun _ _ ha => ⟨g, hg, Set.mem_image_of_mem _ ha⟩

lemma Moves.sup (h : Moves f u x) (h' : Moves f w y) : Moves f (u ⊔ w) (x ⊔ y) := by
  rintro n a (ha|ha)
  · obtain ⟨g, e, hg⟩ := h _ _ ha; exact ⟨g, e, .inl hg⟩
  · obtain ⟨g, e, hg⟩ := h' _ _ ha; exact ⟨g, e, .inr hg⟩

lemma Moves.transfer (h : Moves f u y) (g : Tx (Traj.map f x) u) : Tx x y :=
  fun p d hd =>
    let ⟨k, hk⟩ := g p d hd
    ⟨k, hk.mono (fun n hn => Play.retract f hn (h n))⟩

lemma IsPrice.site_extend [Fintype S'] [Nonempty S']
    {v : Traj S m → ℝ} (hv : IsPrice Tx v)
    (f : S → S') (g h : S' → S) (hg : g ∘ f = id) (hh : h ∘ f = id)
    {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ∃ v', IsPrice Tx v' ∧ (∀ x, v' (Traj.map f x) = v x) ∧
      (∀ u, v' u ≤ (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) := by
  refine tx_compatible.extend_move (star_unit (Classical.arbitrary S')) hv (Traj.map f)
    (fun u => (1-t) * v (Traj.map g u) + t * v (Traj.map h u)) ?_ ?_ (Moves f)
    (fun _ _ _ _ => Moves.sup) (fun _ _ _ h hm => hm.transfer h) ?_
  · intro u w
    rw [map_mul, map_mul, hv.mul, hv.mul, mul_add, mul_add, add_add_add_comm]
  · intro x
    rw [Traj.map_map, Traj.map_map, hg, hh, Traj.map_id, ← add_mul, sub_add_cancel, one_mul]
  · intro u
    have e (r : ℝ) : r ≤ (1-t) * r + t * r := by rw [← add_mul, sub_add_cancel, one_mul]
    rcases le_total (v (Traj.map g u)) (v (Traj.map h u)) with le | le
    · exact ⟨_, Moves.retract hg u,
        (e _).trans (add_le_add_right (mul_le_mul_of_nonneg_left le ht.1) _)⟩
    · exact ⟨_, Moves.retract hh u, (e _).trans
        (add_le_add_left (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr ht.2)) _)⟩

lemma IsPrice.comap {v : Traj S' m → ℝ} (hv : IsPrice Tx v) (f : S → S') :
    IsPrice Tx (fun x => v (Traj.map f x)) where
  mono h := hv.mono (h.map f)
  mul x y := by rw [map_mul, hv.mul]
  sup x y := by rw [Traj.map_sup, hv.sup]

/-! ### Baskets -/

structure Basket (S : Type) (m : Mode) (I : Type) where
  letter : I → Obj S
  allowed (i) : (letter i).Allowed m
  weight : I → ℝ
  pos (i) : 0 < weight i

namespace Basket

variable {I : Type} [Fintype I] (b : Basket S m I)

def cost (p : I → ℕ) : ℝ := ∑ i, (p i : ℝ) * b.weight i

def pack (p : I → ℕ) : Obj S := ∏ i, b.letter i ^ p i

lemma pack_zero : b.pack 0 = 1 := by simp [pack]
lemma cost_zero : b.cost 0 = 0 := by simp [cost]

lemma pack_add (p q) : b.pack (p + q) = b.pack p * b.pack q := by
  simp only [pack, Pi.add_apply, pow_add, Finset.prod_mul_distrib]

lemma cost_add (p q) : b.cost (p + q) = b.cost p + b.cost q := by
  simp only [cost, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]

lemma pack_scale (p : I → ℕ) (k : ℕ) :
    b.pack (fun i => p i * k) = b.pack p ^ k := by
  simp only [pack, pow_mul, Finset.prod_pow]

lemma cost_scale (p : I → ℕ) (k : ℕ) :
    b.cost (fun i => p i * k) = b.cost p * k := by
  simp only [cost, Nat.cast_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => mul_right_comm ..

lemma pack_allowed (p) : (b.pack p).Allowed m :=
  Obj.allowed_prod _ fun i => (b.allowed i).pow _

lemma cost_mono : Monotone b.cost :=
  fun _ _ h => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (h i)) (b.pos i).le

lemma le_cost (p : I → ℕ) (i) : p i * b.weight i ≤ b.cost p :=
  Finset.single_le_sum (f := fun i => (p i : ℝ) * b.weight i)
    (fun i _ => mul_nonneg (Nat.cast_nonneg _) (b.pos i).le) (Finset.mem_univ i)

lemma pack_dvd {p q} (h : p ≤ q) : b.pack p ∣ b.pack q :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ => pow_dvd_pow _ (h i)

def menu (c : ℝ) : Set (Obj S) :=
  {x | ∃ p, b.cost p ≤ c ∧ b.pack p = x}

/-- One kind of letter. -/
lemma pow_mem (i) (k : ℕ) {c : ℝ} (h : k * b.weight i ≤ c) :
    b.letter i ^ k ∈ b.menu c := by
  classical
  refine ⟨fun j => if j = i then k else 0, ?_, ?_⟩
  · simpa [cost, apply_ite] using h
  · simp [pack, apply_ite]

lemma one_mem {c : ℝ} (hc : 0 ≤ c) : 1 ∈ b.menu c :=
  ⟨0, by simpa [b.cost_zero], b.pack_zero⟩

lemma menu_mono {c d} (h : c ≤ d) : b.menu c ⊆ b.menu d := by
  rintro _ ⟨p, hp, rfl⟩
  exact ⟨p, hp.trans h, rfl⟩

lemma mul_mem {c d x y} (hx : x ∈ b.menu c) (hy : y ∈ b.menu d) :
    x * y ∈ b.menu (c + d) := by
  obtain ⟨p, hp, rfl⟩ := hx
  obtain ⟨q, hq, rfl⟩ := hy
  exact ⟨p + q, by rw [b.cost_add]; exact add_le_add hp hq, b.pack_add ..⟩

lemma menu_pow (c : ℝ) (k : ℕ) : b.menu c ^ k ⊆ b.menu (k * c) := by
  induction k with
  | zero =>
    rw [pow_zero, Nat.cast_zero, zero_mul]
    exact Set.singleton_subset_iff.mpr (b.one_mem le_rfl)
  | succ k ih =>
    rw [pow_succ, Nat.cast_succ, add_mul, one_mul]
    intro _ h
    obtain ⟨_, hx, _, hy, rfl⟩ := Set.mem_mul.mp h
    exact b.mul_mem (ih hx) hy

lemma word_mem {J : Type} (s : Finset J) (f : J → I) :
    (∏ j ∈ s, b.letter (f j)) ∈ b.menu (∑ j ∈ s, b.weight (f j)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    exact b.one_mem le_rfl
  | insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj]
    refine b.mul_mem ?_ ih
    rw [← pow_one (b.letter (f j))]
    exact b.pow_mem _ _ (by simp)

/-- Each multiplicity is linear in the budget. -/
lemma counts_bounded : ∃ C : I → ℕ, ∀ (n : ℕ) (p : I → ℕ), b.cost p ≤ n →
    ∀ i, p i ≤ C i * n := by
  choose C hC using fun i => exists_nat_gt (b.weight i)⁻¹
  refine ⟨C, ?_⟩
  intro n p hp i
  rw [← Nat.cast_le (α := ℝ), Nat.cast_mul]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC i).le (Nat.cast_nonneg n))
  rw [mul_comm, ← div_eq_mul_inv, le_div_iff₀ (b.pos i)]
  exact (b.le_cost p i).trans hp

lemma finite_cost (c : ℝ) : Set.Finite {p | b.cost p ≤ c} := by
  obtain ⟨C, hC⟩ := b.counts_bounded
  obtain ⟨n, hn⟩ := exists_nat_gt c
  exact (Set.Finite.pi' (fun i => Set.finite_Iic (C i * n))).subset
    (fun p hp => hC n p ((show b.cost p ≤ c from hp).trans hn.le))

def traj : Traj S m where
  atN n := b.menu n
  nonempty n := ⟨_, b.one_mem (Nat.cast_nonneg n)⟩
  allowed := by rintro _ _ ⟨p, _, rfl⟩; exact b.pack_allowed p
  bound := by
    obtain ⟨C, hC⟩ := b.counts_bounded
    choose k hk using fun i => (b.letter i).exists_bounded
    refine ⟨∑ i, k i * C i, Eventually.of_forall ?_⟩
    rintro n _ ⟨p, hp, rfl⟩
    rw [Finset.sum_mul]
    exact Obj.bounded_prod _ fun i => ((hk i).pow _).mono (by
      rw [mul_assoc]
      exact Nat.mul_le_mul_left _ (hC n p hp i))

lemma traj_atN (n) : b.traj.atN n = b.menu n := rfl

def asStrict (b : Basket S .mod I) : Basket S .strict I where
  letter := b.letter
  allowed _ := Obj.allowed_strict _
  weight := b.weight
  pos := b.pos

/-! #### Stability -/

variable [Fintype S] [Nonempty S]

/-! #### Basket prices -/

variable {v : Traj S m → ℝ}

omit [Fintype S] [Nonempty S] in
lemma price_pack_le (hv : IsPrice Tx v) {L : ℝ}
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) (p : I → ℕ) :
    v (ray m (b.pack p)) ≤ b.cost p * L := by
  rw [pack, ray_prod _ (fun i => (b.allowed i).pow (p i)), hv.prod, cost, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i _
  rw [ray_pow (b.allowed i), hv.pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) (Nat.cast_nonneg _)

omit [Fintype S] [Nonempty S] in
lemma rounded_pack (n : ℕ) (hn : 0 < n) (c : ℝ)
    {x} (hx : x ∈ b.menu (c * n)) :
    ∃ q, b.cost q ≤ c + b.cost 1 ∧ x ∣ b.pack q ^ n := by
  obtain ⟨p, hp, rfl⟩ := hx
  let u i := p i / n
  refine ⟨u + 1, ?_, ?_⟩
  · rw [cost_add]
    refine add_le_add_left ?_ _
    rw [← mul_le_mul_iff_left₀ (Nat.cast_pos (α := ℝ) |>.mpr hn), ← b.cost_scale]
    exact (b.cost_mono (fun i => Nat.div_mul_le_self (p i) n)).trans hp
  · rw [← b.pack_scale]
    refine b.pack_dvd (fun i => ?_)
    change p i ≤ (p i / n + 1) * n
    rw [add_mul, one_mul]
    exact (Nat.lt_div_mul_add hn).le

omit [Fintype S] [Nonempty S] in
/-- Basket price is at most a nonnegative bound on the price-to-weight ratio of
each letter.

We compare basket powers with a *finite* join of rays: at length n we round up to
multiplicities that are multiples of n; with k copies of the basket to start with,
the relative cost overhead can be made arbitrarily small. -/
lemma price_le (hv : IsPrice Tx v) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ i, v (ray m (b.letter i)) ≤ b.weight i * L) :
    v b.traj ≤ L := by
  refine le_of_amortized (b.cost 1 * L) (fun k _ => ?_)
  let s := (b.finite_cost (k + b.cost 1)).toFinset
  have hs {q} : q ∈ s ↔ b.cost q ≤ k + b.cost 1 := Set.Finite.mem_toFinset _
  have hne : s.Nonempty :=
    ⟨1, hs.mpr (le_add_of_nonneg_left (Nat.cast_nonneg _))⟩
  let R q := ray m (b.pack q)
  have g : Tx (b.traj ^ k) (s.sup' hne R) := by
    apply Tx.of_dvd
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [Traj.pow_atN, traj_atN]
    intro x hx
    obtain ⟨q, hq, hd⟩ := b.rounded_pack n hn _ (b.menu_pow _ k hx)
    refine ⟨_, Traj.le_iff.mp (Finset.le_sup' R (hs.mpr hq)) n ?_, hd⟩
    change _ ∈ (ray m (b.pack q)).atN n
    rw [ray_atN (b.pack_allowed q)]
    exact Set.mem_singleton _
  rw [← hv.pow, ← add_mul]
  refine (hv.mono g).trans ?_
  rw [Finset.apply_sup'_eq_sup'_comp hne v hv.sup]
  exact Finset.sup'_le _ _ fun q hq =>
    (b.price_pack_le hv h q).trans (mul_le_mul_of_nonneg_right (hs.mp hq) hL)

end Basket

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Laws
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.real_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.val_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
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

/-- The price of a binary wire. -/
def distOf (v : Traj S m → ℝ) : Distance S := fun a b =>
  v (ray m (Raw.edge a b (Fin 2)).obj)

variable {v : Traj S m → ℝ}

lemma distOf_pull (f : S' → S) :
    distOf (fun x => v (Traj.map f x)) = (distOf v : Distance S).pull f := by
  funext a b
  dsimp only [distOf, Distance.pull]
  rw [map_ray (Raw.edge_allowed a b), ← Raw.map_obj, Raw.map_edge]

variable [Fintype S] [Nonempty S]

/-! ### Ordinary sums -/

omit [Nonempty S] in
/-- Sum labels differing by permutations or more generally layout isomorphisms.
The representative index i need not satisfy P; P may even be empty. -/
lemma Realizes.sum_mux (a : S)
    [Finite X] (L : Layout S X) [Fintype I] [Nonempty I]
    (U : I → X → ℂ) (hU : ∀ i, U i ≠ 0)
    (P : I → Prop) [DecidablePred P] (i : I)
    (h : ∀ j, P j →
     (Raw.of L _ (hU i)).obj = (Raw.of L _ (hU j)).obj) :
    Realizes ((Raw.of L _ (hU i)).prod (Raw.star a I)) L 0
      (fun x => ∑ j, if P j then U j x else 0) := by
  classical
  let := Fintype.ofFinite X
  have hex (j) : ∃ e : X ≃ X, L.Local L e ∧ (P j → ∀ x, U i x = U j (e x)) := by
    by_cases hj : P j
    · obtain ⟨e, hl, he⟩ := Raw.obj_eq.mp (h _ hj)
      exact ⟨e, hl, fun _ => he⟩
    exact ⟨Equiv.refl _, L.local_id, fun g => (hj g).elim⟩
  choose e hl he using hex
  refine (mux a _ hl (fun j => if P j then 1 else 0) (by intro; split <;> simp)).congr ?_
  intro x
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : P j
  · rw [Finset.sum_eq_single ((e j).symm x)]
    · simpa only [Equiv.apply_symm_apply, hj, ite_true, if_true, mul_one, eq_self_iff_true] using
        he j hj ((e j).symm x)
    · intro b _ hb
      apply ite_eq_right
      intro hb'
      exact hb ((e j).injective (hb'.trans ((e j).apply_symm_apply x).symm))
    · simp
  · simp [hj]

def summands [Finite X] (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0) :
    Basket S .strict I where
  letter i := (Raw.of L _ (hT i)).obj
  allowed _ := Obj.allowed_strict _
  weight _ := 1
  pos _ := one_pos

omit [Nonempty S] in
lemma Tx.ordinary_sum [Finite X] [Fintype I] [Nonempty I]
    (L : Layout S X) (T : I → X → ℂ) (hT : ∀ i, T i ≠ 0)
    (hs : ∑ i, T i ≠ 0) (a : S) :
    Tx (ray .strict (Raw.of L _ hs).obj)
      ((summands L T hT).traj * ray .strict (Raw.star a I).obj) := by
  classical
  intro p d hd
  refine ⟨0, ?_⟩
  have hpos : 0 < (2 * (d:ℝ))⁻¹ := by positivity
  filter_upwards [eventually_ge_atTop (2 * d), eventually_bits_types I hpos] with n hn hbits
  rw [zero_mul, ray_atN (Obj.allowed_strict _), ← Raw.power_obj]
  apply Play.singleton
  let r i := Raw.of L _ (hT i)
  let R (f : Fin n → I) := Raw.pi (fun j => r (f j))
  let U (f : Fin n → I) : (Fin n → X) → ℂ := (R f).val
  refine ⟨I → Fin (n + 1), inferInstance,
    (fun c x => ∑ f, if wordType f = c then U f x else 0),
    card_small_of_rate d n hd hn _ ((bits_le_iff _ _).mp hbits), fun c => ?_, ?_⟩

  · let f := Classical.epsilon (fun f => wordType f = c)
    refine ⟨(R f).prod (Raw.star a (Fin n → I)), ?_, Realizes.sum_mux a (L.pow n) U
      (fun g => (R g).ne_zero) (fun g => wordType g = c) f ?_⟩
    · rw [Raw.prod_obj, Traj.mul_atN, ray_atN (Obj.allowed_strict _), Raw.star_pow]
      refine Set.mul_mem_mul ?_ (Set.mem_singleton _)
      unfold R
      rw [Raw.pi_obj]
      apply (summands L T hT).menu_mono _ ((summands L T hT).word_mem Finset.univ f)
      simp [summands]
    · intro g hg
      have hf : wordType f = c := Classical.epsilon_spec (p := fun f => wordType f = c) ⟨g, hg⟩
      obtain ⟨e, he⟩ := perm_of_wordType_eq (hf.trans hg.symm)
      change (R f).obj = (R g).obj
      simp only [R, Raw.pi_obj]
      exact Fintype.prod_equiv e _ _ (fun j => by rw [he])
  · intro x
    change ∏ j, (∑ i, T i) (x j) = _
    simp only [Finset.sum_apply]
    rw [Finset.sum_comm]
    simp only [Fintype.sum_ite_eq]
    exact Fintype.prod_sum _

def charge (v : Traj S m → ℝ) : ℝ :=
  ∑ b, distOf v (Classical.arbitrary S) b

lemma IsPrice.charge_nonneg (hv : IsPrice Tx v) : 0 ≤ charge v :=
  Finset.sum_nonneg (fun _ _ => hv.nonneg tx_compatible _)

section Strict

variable {w : Traj S .strict → ℝ}

open Classical in
def valOf (w : Traj S .strict → ℝ) [Finite X] (L : Layout S X) (T : X → ℂ) : ℝ :=
  if h : T ≠ 0 then w (ray .strict (Raw.of L T h).obj) else 0

omit [Fintype S] [Nonempty S] in
lemma valOf_ne [Finite X] (L : Layout S X) {T : X → ℂ} (h : T ≠ 0) :
    valOf w L T = w (ray .strict (Raw.of L T h).obj) :=
  dite_eq_left h

omit [Fintype S] [Nonempty S] in
lemma valOf_raw (r : Raw S) :
    valOf w r.lay r.val = w (ray .strict r.obj) :=
  valOf_ne _ r.ne_zero

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_res [Finite X] [Finite Y]
    {L : Layout S X} {T} {M : Layout S Y} {U}
    (hw : IsPrice Tx w) (hU : U ≠ 0) (h : L.Res T M U) :
    valOf w M U ≤ valOf w L T := by
  have hT : T ≠ 0 := by
    rintro rfl
    obtain ⟨F, _, he⟩ := h
    exact hU (funext (fun y => by simp [he]))
  rw [valOf_ne _ hU, valOf_ne _ hT]
  exact hw.mono (.ray_res (Obj.allowed_strict _) (Obj.allowed_strict _) h)

omit [Fintype S] [Nonempty S] in
lemma IsPrice.val_pow [Finite X] (hw : IsPrice Tx w)
    (L : Layout S X) {T : X → ℂ} (hT : T ≠ 0) (n : ℕ) :
    valOf w (L.pow n) (tpow T n) = n * valOf w L T :=
  (valOf_raw ((Raw.of L T hT).power n)).trans (by
    rw [Raw.power_obj, ray_pow (Obj.allowed_strict _), hw.pow, valOf_ne _ hT])

end Strict

/-! ### The family for metric geometry -/

/-! ### Upper bounds from the synthetic predicate -/

abbrev Raw.wires (W : Wires S') : Raw S' :=
  .pi fun i => .edge (W.src i) (W.dst i) (W.alphabet i)

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Tensor_Tropical_Crossing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A non-tree modular price and conclusion of block obstruction

If all modular prices satisfy the tree four-point condition, basket comparison
gives a modular transaction for resolving a crossing into planar wires on a square.
This contradicts the diagonal obstruction. We check the exact interface here,
including coefficient magnitude and reality.

This completes the implication from the metric and diagonal inputs to
the block obstruction, as an assembly step at the end.

-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Tropical

namespace Square

open WireGeometry Diagonal Crossing Filter

abbrev pair (a b c d : S) (w : ℕ) :=
  (Raw.edge a b (Label w)).prod (Raw.edge c d (Label w))

abbrev cross := pair 0 2 1 3
abbrev horiz := pair 0 1 2 3
abbrev vert := pair 1 2 0 3

lemma pair_allowed {a b c d w} :
    (pair a b c d w).obj.Allowed .mod :=
  (Raw.edge_allowed _ _).mul (Raw.edge_allowed _ _)

def sides : Basket S .mod Bool where
  letter := fun
    | false => (horiz 1).obj
    | true => (vert 1).obj
  allowed := by rintro (_|_) <;> exact pair_allowed
  weight _ := 1
  pos _ := one_pos

abbrev boundary (u v) := (horiz u).prod (vert v)

/-! ### Real tables from a complex dyadic contraction -/

variable {u v w : ℕ}

abbrev diag (i j : Label u) (a b : Label v) : (boundary u v).X :=
  (((i, i), (j, j)), ((a, a), (b, b)))

abbrev same (x : Label w) : (cross w).X := ((x, x), (x, x))

def amount (t : _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.Crossing.Term w) (x : (cross w).X) : ℝ :=
  (2:ℝ) ^ t.e * (t.contract x.1.1 x.2.1 x.1.2 x.2.2 : ℝ)

end Square

open WireGeometry Diagonal

end OAI.NumberTheory.Transcendence.Tensor.Tropical
end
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

abbrev wl {S : Type} := @Layout.wire S

/-! ## The shifted decomposition -/

open OAI.NumberTheory.Transcendence.Shared.SpectralBooks.Fermion

/-! ## A charge calculus (compare TP) -/

end OAI.NumberTheory.Transcendence.Tensor.WireGeometry
end
end


