-- Prove2me | Definitions.hex_bf.hex_90.Def_OAIQ846ER038
-- name    : OAIQ846ER038
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T15:44:06.553556+00:00
-- url     : https://prove2.me/theorems/bf90a250-ef66-572c-a93a-0bda5574b49c
-- title:
--   Definitions bundle OAIQ846ER038 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3025 declarations of OpenAI's Lean: 3020 definitions and 5 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_100`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1002`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1009`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1019`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1020`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1022`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1023`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1024`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1025`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1026`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1027`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1028`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1029`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_103`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1031`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1035`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1038`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1039`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1040`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1041`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1042`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1045`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1046`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1048`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1049`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1051`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1052`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_106`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1061`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1062`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1064`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1065`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1066`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1067`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1069`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1070`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1073`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1074`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1075` and 2980 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ExtendedRiemannHypothesis_Clock_Upgrade_Sizing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean), [`ExtendedRiemannHypothesis_DigitSum_Estimates`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/DigitSum/Estimates.lean), [`ExtendedRiemannHypothesis_Price_HeightProfile`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Price/HeightProfile.lean), [`ExtendedRiemannHypothesis_Reflection_Mirror_MeanWidth`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Reflection/Mirror/MeanWidth.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Low`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Low.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Potential`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Potential.lean), [`ExtendedRiemannHypothesis_Resonance_Seed_Localize`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Seed/Localize.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Locate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Locate.lean), [`Transcendence_Tensor_Diagonal_HostVerify`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Tensor/Diagonal/HostVerify.lean).
--
--   **Imports.** It imports the bundles `OAIQ846ER025`, `OAIQ846ER026`, `OAIQ846ER027`, `OAIQ846ER030`, `OAIQ846ER031`, `OAIQ846ER032` and `OAIQ846ER033` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ846ER042`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1581_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1623_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.digit_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.exists_pf_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.eventually_margin_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.mirrorBound_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.CanRawSeed.toCanSeed_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.ec57982_10032_1_3445_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Tight.action_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.pulse_q846` and `OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host.assemblyStep_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Archimedean.Real.Hom
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Module.PositiveLinearMap
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.IsFormallyReal
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Affine.Convex
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLogExp
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.CategoryTheory.Countable
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.DiracProba
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosedProd
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Distributions.Poisson.Basic
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Independence.BoundedContinuousFunction
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Moments.ComplexMGF
import Mathlib.Probability.ProductMeasure
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.Hermite.Gaussian
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.ContinuousMap.BoundedCompactlySupported
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Ordered
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Constructions
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.Separation.CompletelyRegular
import Mathlib.Topology.UniformSpace.Uniformizable
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_91.hex_c6.Def_OAIQ846ER025
import Definitions.hex_74.hex_16.Def_OAIQ846ER026
import Definitions.hex_86.hex_0c.Def_OAIQ846ER027
import Definitions.hex_9b.hex_67.Def_OAIQ846ER030
import Definitions.hex_cb.hex_f7.Def_OAIQ846ER031
import Definitions.hex_c5.hex_e8.Def_OAIQ846ER032
import Definitions.hex_a9.hex_e4.Def_OAIQ846ER033

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Sizing
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Sizing calculations for upgrading high digits

For fixed exponent `C`, the seeds have some polynomial bounds (with respect to `m`, or
even its log). Also we want a polynomial bound (possibly larger exponent `D`) on
various quantities in the final digit. Here we introduce a parameter `B`, used as the
slack parameter in the jobs. We can take it to be a sufficiently high power of log m.
In particular:

* m^C ≤ exp B, and the jobs can afford a total birth error within the high-precision
  budget.
* q-adic depth `r` * slots (both determined by B and other parameters) fits in j.
* Using a correction small on the scale of a job (`Job.widthGoal`), then scaling,
  yields a log width less than the digit-index scale by a margin of many log B and even of B.

Many growth estimates use the `scl` tactic.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open NumberField Primes Real

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

@[reducible] noncomputable def ec11169_4270_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_58

@[reducible] noncomputable def ec11169_4270_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_58

@[reducible] noncomputable def ec11169_4270_1_75 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_59

@[reducible] noncomputable def ec11169_4270_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_67

@[reducible] noncomputable def ec11169_4270_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_49

@[reducible] noncomputable def ec11169_4270_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_70

@[reducible] noncomputable def ec11169_4270_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_59

@[reducible] noncomputable def ec11169_4270_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_67

@[reducible] noncomputable def ec11169_4270_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_49

@[reducible] noncomputable def ec11169_4270_1_90 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_70

@[reducible] noncomputable def ec11169_4270_1_94 :
    Nat :=
  ec11169_4270_1_75 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_96 :
    Nat :=
  ec11169_4270_1_83 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_97 :
    Nat :=
  ec11169_4270_1_90 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_100 :
    Nat :=
  ec11169_4270_1_89 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_101 :
    Nat :=
  ec11169_4270_1_81 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_103 :
    Nat :=
  ec11169_4270_1_73 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_106 :
    Nat :=
  ec11169_4270_1_85 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_109 :
    Nat :=
  ec11169_4270_1_76 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_114 :
    Nat :=
  ec11169_4270_1_72 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_119

@[reducible] noncomputable def ec11169_4270_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_105

@[reducible] noncomputable def ec11169_4270_1_126 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_115

@[reducible] noncomputable def ec11169_4270_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_98

@[reducible] noncomputable def ec11169_4270_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_112

@[reducible] noncomputable def ec11169_4270_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_105

@[reducible] noncomputable def ec11169_4270_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_110

@[reducible] noncomputable def ec11169_4270_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_104

@[reducible] noncomputable def ec11169_4270_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_112

@[reducible] noncomputable def ec11169_4270_1_139 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_104

@[reducible] noncomputable def ec11169_4270_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_120

@[reducible] noncomputable def ec11169_4270_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_119

@[reducible] noncomputable def ec11169_4270_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_110

@[reducible] noncomputable def ec11169_4270_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_115

@[reducible] noncomputable def ec11169_4270_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_98

@[reducible] noncomputable def ec11169_4270_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_120

@[reducible] noncomputable def ec11169_4270_1_157 :
    Nat :=
  ec11169_4270_1_73 ec11169_4270_1_15

@[reducible] noncomputable def ec11169_4270_1_158 :
    Nat :=
  ec11169_4270_1_132 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_160 :
    Nat :=
  ec11169_4270_1_89 ec11169_4270_1_28

@[reducible] noncomputable def ec11169_4270_1_162 :
    Nat :=
  ec11169_4270_1_145 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_164 :
    Nat :=
  ec11169_4270_1_90 ec11169_4270_1_27

@[reducible] noncomputable def ec11169_4270_1_165 :
    Nat :=
  ec11169_4270_1_85 ec11169_4270_1_26

@[reducible] noncomputable def ec11169_4270_1_166 :
    Nat :=
  Nat.mul (nat_lit 70) ec11169_4270_1_109

@[reducible] noncomputable def ec11169_4270_1_167 :
    Nat :=
  ec11169_4270_1_137 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_169 :
    Nat :=
  Nat.mul (nat_lit 87751) ec11169_4270_1_96

@[reducible] noncomputable def ec11169_4270_1_170 :
    Nat :=
  Nat.mul (nat_lit 34985984) ec11169_4270_1_101

@[reducible] noncomputable def ec11169_4270_1_173 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_103

@[reducible] noncomputable def ec11169_4270_1_176 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_97

@[reducible] noncomputable def ec11169_4270_1_177 :
    Nat :=
  Nat.mul (nat_lit 4) ec11169_4270_1_100

@[reducible] noncomputable def ec11169_4270_1_178 :
    Nat :=
  ec11169_4270_1_80 ec11169_4270_1_28

@[reducible] noncomputable def ec11169_4270_1_182 :
    Nat :=
  ec11169_4270_1_126 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_184 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_94

@[reducible] noncomputable def ec11169_4270_1_185 :
    Nat :=
  ec11169_4270_1_139 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_187 :
    Nat :=
  ec11169_4270_1_151 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_188 :
    Nat :=
  ec11169_4270_1_76 ec11169_4270_1_26

@[reducible] noncomputable def ec11169_4270_1_189 :
    Nat :=
  ec11169_4270_1_150 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_190 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec11169_4270_1_114

@[reducible] noncomputable def ec11169_4270_1_191 :
    Nat :=
  ec11169_4270_1_144 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_193 :
    Nat :=
  ec11169_4270_1_124 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_194 :
    Nat :=
  ec11169_4270_1_153 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_197 :
    Nat :=
  ec11169_4270_1_138 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_198 :
    Nat :=
  ec11169_4270_1_81 ec11169_4270_1_27

@[reducible] noncomputable def ec11169_4270_1_203 :
    Nat :=
  ec11169_4270_1_133 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_204 :
    Nat :=
  ec11169_4270_1_131 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_205 :
    Nat :=
  ec11169_4270_1_148 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_206 :
    Nat :=
  ec11169_4270_1_127 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_209 :
    Nat :=
  ec11169_4270_1_122 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_210 :
    Nat :=
  ec11169_4270_1_75 ec11169_4270_1_22

@[reducible] noncomputable def ec11169_4270_1_211 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_208

@[reducible] noncomputable def ec11169_4270_1_212 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_195

@[reducible] noncomputable def ec11169_4270_1_214 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_195

@[reducible] noncomputable def ec11169_4270_1_215 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_201

@[reducible] noncomputable def ec11169_4270_1_218 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_208

@[reducible] noncomputable def ec11169_4270_1_220 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_181

@[reducible] noncomputable def ec11169_4270_1_221 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_181

@[reducible] noncomputable def ec11169_4270_1_224 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_201

@[reducible] noncomputable def ec11169_4270_1_226 :
    Nat :=
  Nat.mul (nat_lit 17595) ec11169_4270_1_204

@[reducible] noncomputable def ec11169_4270_1_229 :
    Nat :=
  ec11169_4270_1_153 ec11169_4270_1_24

@[reducible] noncomputable def ec11169_4270_1_231 :
    Nat :=
  Nat.mul (nat_lit 34985984) ec11169_4270_1_205

@[reducible] noncomputable def ec11169_4270_1_232 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec11169_4270_1_193

@[reducible] noncomputable def ec11169_4270_1_239 :
    Nat :=
  ec11169_4270_1_131 ec11169_4270_1_31

@[reducible] noncomputable def ec11169_4270_1_240 :
    Nat :=
  ec11169_4270_1_138 ec11169_4270_1_31

@[reducible] noncomputable def ec11169_4270_1_242 :
    Nat :=
  ec11169_4270_1_220 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_244 :
    Nat :=
  ec11169_4270_1_212 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_245 :
    Nat :=
  Nat.mul (nat_lit 160) ec11169_4270_1_210

@[reducible] noncomputable def ec11169_4270_1_246 :
    Nat :=
  ec11169_4270_1_144 ec11169_4270_1_24

@[reducible] noncomputable def ec11169_4270_1_248 :
    Nat :=
  ec11169_4270_1_148 ec11169_4270_1_19

@[reducible] noncomputable def ec11169_4270_1_249 :
    Nat :=
  ec11169_4270_1_218 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_251 :
    Nat :=
  ec11169_4270_1_137 ec11169_4270_1_3

@[reducible] noncomputable def ec11169_4270_1_252 :
    Nat :=
  ec11169_4270_1_124 ec11169_4270_1_23

@[reducible] noncomputable def ec11169_4270_1_258 :
    Nat :=
  ec11169_4270_1_221 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_261 :
    Nat :=
  Nat.mul (nat_lit 20493) ec11169_4270_1_194

@[reducible] noncomputable def ec11169_4270_1_263 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_160

@[reducible] noncomputable def ec11169_4270_1_265 :
    Nat :=
  ec11169_4270_1_150 ec11169_4270_1_21

@[reducible] noncomputable def ec11169_4270_1_269 :
    Nat :=
  ec11169_4270_1_126 ec11169_4270_1_21

@[reducible] noncomputable def ec11169_4270_1_270 :
    Nat :=
  ec11169_4270_1_127 ec11169_4270_1_12

@[reducible] noncomputable def ec11169_4270_1_273 :
    Nat :=
  Nat.mul (nat_lit 17595) ec11169_4270_1_158

@[reducible] noncomputable def ec11169_4270_1_275 :
    Nat :=
  Nat.mul (nat_lit 3519) ec11169_4270_1_167

@[reducible] noncomputable def ec11169_4270_1_276 :
    Nat :=
  ec11169_4270_1_122 ec11169_4270_1_25

@[reducible] noncomputable def ec11169_4270_1_280 :
    Nat :=
  Nat.mul (nat_lit 69) ec11169_4270_1_182

@[reducible] noncomputable def ec11169_4270_1_283 :
    Nat :=
  ec11169_4270_1_139 ec11169_4270_1_3

@[reducible] noncomputable def ec11169_4270_1_284 :
    Nat :=
  ec11169_4270_1_145 ec11169_4270_1_25

@[reducible] noncomputable def ec11169_4270_1_285 :
    Nat :=
  ec11169_4270_1_151 ec11169_4270_1_12

@[reducible] noncomputable def ec11169_4270_1_287 :
    Nat :=
  Nat.mul (nat_lit 69) ec11169_4270_1_206

@[reducible] noncomputable def ec11169_4270_1_289 :
    Nat :=
  ec11169_4270_1_214 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_290 :
    Nat :=
  Nat.mul (nat_lit 100) ec11169_4270_1_165

@[reducible] noncomputable def ec11169_4270_1_291 :
    Nat :=
  Nat.mul (nat_lit 34985984) ec11169_4270_1_203

@[reducible] noncomputable def ec11169_4270_1_292 :
    Nat :=
  ec11169_4270_1_224 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_293 :
    Nat :=
  ec11169_4270_1_211 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_294 :
    Nat :=
  ec11169_4270_1_215 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_298 :
    Nat :=
  Nat.mul (nat_lit 87751) ec11169_4270_1_209

@[reducible] noncomputable def ec11169_4270_1_299 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec11169_4270_1_173

@[reducible] noncomputable def ec11169_4270_1_301 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 34985983)) ec11169_4270_1_176

@[reducible] noncomputable def ec11169_4270_1_306 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 87750)) ec11169_4270_1_184

@[reducible] noncomputable def ec11169_4270_1_313 :
    Nat :=
  ec11169_4270_1_220 ec11169_4270_1_7

@[reducible] noncomputable def ec11169_4270_1_314 :
    Nat :=
  Nat.mul (nat_lit 160) ec11169_4270_1_284

@[reducible] noncomputable def ec11169_4270_1_318 :
    Nat :=
  ec11169_4270_1_215 ec11169_4270_1_33

@[reducible] noncomputable def ec11169_4270_1_319 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec11169_4270_1_249

@[reducible] noncomputable def ec11169_4270_1_320 :
    Nat :=
  ec11169_4270_1_132 ec11169_4270_1_69

@[reducible] noncomputable def ec11169_4270_1_321 :
    Nat :=
  ec11169_4270_1_133 ec11169_4270_1_43

@[reducible] noncomputable def ec11169_4270_1_322 :
    Nat :=
  Nat.mul (nat_lit 7) ec11169_4270_1_242

@[reducible] noncomputable def ec11169_4270_1_324 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_294

@[reducible] noncomputable def ec11169_4270_1_325 :
    Nat :=
  Nat.mul (nat_lit 100) ec11169_4270_1_285

@[reducible] noncomputable def ec11169_4270_1_328 :
    Nat :=
  ec11169_4270_1_137 ec11169_4270_1_45

@[reducible] noncomputable def ec11169_4270_1_329 :
    Nat :=
  ec11169_4270_1_144 ec11169_4270_1_47

@[reducible] noncomputable def ec11169_4270_1_330 :
    Nat :=
  ec11169_4270_1_126 ec11169_4270_1_65

@[reducible] noncomputable def ec11169_4270_1_332 :
    Nat :=
  ec11169_4270_1_218 ec11169_4270_1_16

@[reducible] noncomputable def ec11169_4270_1_333 :
    Nat :=
  ec11169_4270_1_221 ec11169_4270_1_7

@[reducible] noncomputable def ec11169_4270_1_334 :
    Nat :=
  ec11169_4270_1_138 ec11169_4270_1_71

@[reducible] noncomputable def ec11169_4270_1_335 :
    Nat :=
  Nat.mul (nat_lit 594) ec11169_4270_1_270

@[reducible] noncomputable def ec11169_4270_1_336 :
    Nat :=
  Nat.mul (nat_lit 40) ec11169_4270_1_251

@[reducible] noncomputable def ec11169_4270_1_337 :
    Nat :=
  ec11169_4270_1_124 ec11169_4270_1_69

@[reducible] noncomputable def ec11169_4270_1_338 :
    Nat :=
  ec11169_4270_1_145 ec11169_4270_1_44

@[reducible] noncomputable def ec11169_4270_1_340 :
    Nat :=
  ec11169_4270_1_131 ec11169_4270_1_71

@[reducible] noncomputable def ec11169_4270_1_342 :
    Nat :=
  ec11169_4270_1_214 ec11169_4270_1_13

@[reducible] noncomputable def ec11169_4270_1_343 :
    Nat :=
  ec11169_4270_1_212 ec11169_4270_1_13

@[reducible] noncomputable def ec11169_4270_1_344 :
    Nat :=
  ec11169_4270_1_153 ec11169_4270_1_47

@[reducible] noncomputable def ec11169_4270_1_345 :
    Nat :=
  ec11169_4270_1_151 ec11169_4270_1_48

@[reducible] noncomputable def ec11169_4270_1_346 :
    Nat :=
  Nat.mul (nat_lit 69) ec11169_4270_1_289

@[reducible] noncomputable def ec11169_4270_1_347 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_242

@[reducible] noncomputable def ec11169_4270_1_348 :
    Nat :=
  Nat.mul (nat_lit 256) ec11169_4270_1_283

@[reducible] noncomputable def ec11169_4270_1_349 :
    Nat :=
  ec11169_4270_1_224 ec11169_4270_1_33

@[reducible] noncomputable def ec11169_4270_1_350 :
    Nat :=
  Nat.mul (nat_lit 87751) ec11169_4270_1_258

@[reducible] noncomputable def ec11169_4270_1_351 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_293

@[reducible] noncomputable def ec11169_4270_1_352 :
    Nat :=
  ec11169_4270_1_139 ec11169_4270_1_45

@[reducible] noncomputable def ec11169_4270_1_353 :
    Nat :=
  ec11169_4270_1_150 ec11169_4270_1_65

@[reducible] noncomputable def ec11169_4270_1_356 :
    Nat :=
  Nat.mul (nat_lit 61479) ec11169_4270_1_289

@[reducible] noncomputable def ec11169_4270_1_357 :
    Nat :=
  ec11169_4270_1_127 ec11169_4270_1_48

@[reducible] noncomputable def ec11169_4270_1_358 :
    Nat :=
  Nat.mul (nat_lit 17595) ec11169_4270_1_292

@[reducible] noncomputable def ec11169_4270_1_360 :
    Nat :=
  ec11169_4270_1_122 ec11169_4270_1_44

@[reducible] noncomputable def ec11169_4270_1_362 :
    Nat :=
  Nat.mul (nat_lit 7) ec11169_4270_1_294

@[reducible] noncomputable def ec11169_4270_1_363 :
    Nat :=
  ec11169_4270_1_148 ec11169_4270_1_43

@[reducible] noncomputable def ec11169_4270_1_372 :
    Nat :=
  ec11169_4270_1_215 ec11169_4270_1_51

@[reducible] noncomputable def ec11169_4270_1_373 :
    Nat :=
  Nat.mul (nat_lit 32) ec11169_4270_1_337

@[reducible] noncomputable def ec11169_4270_1_376 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4270_1_344

@[reducible] noncomputable def ec11169_4270_1_377 :
    Nat :=
  Nat.add ec11169_4270_1_349 (nat_lit 0)

@[reducible] noncomputable def ec11169_4270_1_378 :
    Nat :=
  ec11169_4270_1_221 ec11169_4270_1_42

@[reducible] noncomputable def ec11169_4270_1_380 :
    Nat :=
  ec11169_4270_1_218 ec11169_4270_1_61

@[reducible] noncomputable def ec11169_4270_1_381 :
    Nat :=
  Nat.mul (nat_lit 12800) ec11169_4270_1_329

@[reducible] noncomputable def ec11169_4270_1_383 :
    Nat :=
  ec11169_4270_1_212 ec11169_4270_1_66

@[reducible] noncomputable def ec11169_4270_1_384 :
    Nat :=
  ec11169_4270_1_220 ec11169_4270_1_42

@[reducible] noncomputable def ec11169_4270_1_385 :
    Nat :=
  ec11169_4270_1_211 ec11169_4270_1_61

@[reducible] noncomputable def ec11169_4270_1_386 :
    Nat :=
  Nat.mul (nat_lit 100) ec11169_4270_1_353

@[reducible] noncomputable def ec11169_4270_1_387 :
    Nat :=
  Nat.mul (nat_lit 32) ec11169_4270_1_334

@[reducible] noncomputable def ec11169_4270_1_389 :
    Nat :=
  Nat.mul (nat_lit 256) ec11169_4270_1_345

@[reducible] noncomputable def ec11169_4270_1_390 :
    Nat :=
  ec11169_4270_1_224 ec11169_4270_1_51

@[reducible] noncomputable def ec11169_4270_1_394 :
    Nat :=
  Nat.add ec11169_4270_1_333 (nat_lit 0)

@[reducible] noncomputable def ec11169_4270_1_395 :
    Nat :=
  Nat.mul (nat_lit 65536) ec11169_4270_1_320

@[reducible] noncomputable def ec11169_4270_1_396 :
    Nat :=
  ec11169_4270_1_214 ec11169_4270_1_66

@[reducible] noncomputable def ec11169_4270_1_401 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 805829)) ec11169_4270_1_347

@[reducible] noncomputable def ec11169_4270_1_402 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 129127208515966861311)) ec11169_4270_1_351

@[reducible] noncomputable def ec11169_4270_1_405 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 161613)) ec11169_4270_1_324

@[reducible] noncomputable def ec11169_4270_1_408 :
    Nat :=
  Nat.mul (nat_lit 10) ec11169_4270_1_390

@[reducible] noncomputable def ec11169_4270_1_409 :
    Nat :=
  ec11169_4270_1_218 ec11169_4270_1_121

@[reducible] noncomputable def ec11169_4270_1_411 :
    Nat :=
  Nat.mul (nat_lit 100) ec11169_4270_1_383

@[reducible] noncomputable def ec11169_4270_1_415 :
    Nat :=
  Nat.mul (nat_lit 64) ec11169_4270_1_372

@[reducible] noncomputable def ec11169_4270_1_416 :
    Nat :=
  Nat.mul (nat_lit 10) ec11169_4270_1_378

@[reducible] noncomputable def ec11169_4270_1_417 :
    Nat :=
  ec11169_4270_1_220 ec11169_4270_1_108

@[reducible] noncomputable def ec11169_4270_1_418 :
    Nat :=
  ec11169_4270_1_212 ec11169_4270_1_116

@[reducible] noncomputable def ec11169_4270_1_419 :
    Nat :=
  Nat.mul (nat_lit 64) ec11169_4270_1_384

@[reducible] noncomputable def ec11169_4270_1_420 :
    Nat :=
  ec11169_4270_1_211 ec11169_4270_1_121

@[reducible] noncomputable def ec11169_4270_1_421 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4270_1_396

@[reducible] noncomputable def ec11169_4270_1_422 :
    Nat :=
  ec11169_4270_1_214 ec11169_4270_1_116

@[reducible] noncomputable def ec11169_4270_1_424 :
    Nat :=
  ec11169_4270_1_215 ec11169_4270_1_107

@[reducible] noncomputable def ec11169_4270_1_428 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1599)) ec11169_4270_1_394

@[reducible] noncomputable def ec11169_4270_1_429 :
    Nat :=
  ec11169_4270_1_1 ec11169_4270_1_377

@[reducible] noncomputable def ec11169_4270_1_431 :
    Nat :=
  Nat.mul (nat_lit 32) ec11169_4270_1_424

@[reducible] noncomputable def ec11169_4270_1_432 :
    Nat :=
  Nat.mul (nat_lit 160) ec11169_4270_1_417

@[reducible] noncomputable def ec11169_4270_1_434 :
    Nat :=
  Nat.add ec11169_4270_1_198 ec11169_4270_1_170

@[reducible] noncomputable def ec11169_4270_1_435 :
    Nat :=
  Nat.mul (nat_lit 100) ec11169_4270_1_420

@[reducible] noncomputable def ec11169_4270_1_439 :
    Nat :=
  Nat.add ec11169_4270_1_178 ec11169_4270_1_177

@[reducible] noncomputable def ec11169_4270_1_440 :
    Nat :=
  Nat.mul (nat_lit 6400) ec11169_4270_1_418

@[reducible] noncomputable def ec11169_4270_1_441 :
    Nat :=
  Nat.add ec11169_4270_1_190 ec11169_4270_1_157

@[reducible] noncomputable def ec11169_4270_1_451 :
    Nat :=
  Nat.add ec11169_4270_1_169 ec11169_4270_1_245

@[reducible] noncomputable def ec11169_4270_1_457 :
    Nat :=
  Nat.add ec11169_4270_1_252 ec11169_4270_1_232

@[reducible] noncomputable def ec11169_4270_1_479 :
    Nat :=
  Nat.add ec11169_4270_1_231 ec11169_4270_1_321

@[reducible] noncomputable def ec11169_4270_1_480 :
    Nat :=
  Nat.add ec11169_4270_1_248 ec11169_4270_1_363

@[reducible] noncomputable def ec11169_4270_1_485 :
    Nat :=
  Nat.add ec11169_4270_1_298 ec11169_4270_1_314

@[reducible] noncomputable def ec11169_4270_1_487 :
    Nat :=
  Nat.add ec11169_4270_1_330 ec11169_4270_1_265

@[reducible] noncomputable def ec11169_4270_1_488 :
    Nat :=
  Nat.add ec11169_4270_1_276 ec11169_4270_1_338

@[reducible] noncomputable def ec11169_4270_1_489 :
    Nat :=
  Nat.add ec11169_4270_1_287 ec11169_4270_1_325

@[reducible] noncomputable def ec11169_4270_1_490 :
    Nat :=
  Nat.add ec11169_4270_1_275 ec11169_4270_1_348

@[reducible] noncomputable def ec11169_4270_1_492 :
    Nat :=
  Nat.add ec11169_4270_1_340 ec11169_4270_1_240

@[reducible] noncomputable def ec11169_4270_1_498 :
    Nat :=
  Nat.add ec11169_4270_1_261 ec11169_4270_1_381

@[reducible] noncomputable def ec11169_4270_1_500 :
    Nat :=
  Nat.add ec11169_4270_1_273 ec11169_4270_1_373

@[reducible] noncomputable def ec11169_4270_1_504 :
    Nat :=
  Nat.add ec11169_4270_1_226 ec11169_4270_1_387

@[reducible] noncomputable def ec11169_4270_1_506 :
    Nat :=
  Nat.add ec11169_4270_1_376 ec11169_4270_1_246

@[reducible] noncomputable def ec11169_4270_1_507 :
    Nat :=
  Nat.add ec11169_4270_1_280 ec11169_4270_1_386

@[reducible] noncomputable def ec11169_4270_1_509 :
    Nat :=
  Nat.add ec11169_4270_1_336 ec11169_4270_1_352

@[reducible] noncomputable def ec11169_4270_1_510 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_502

@[reducible] noncomputable def ec11169_4270_1_512 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 159)) ec11169_4270_1_488

@[reducible] noncomputable def ec11169_4270_1_513 :
    Nat :=
  ec11169_4270_1_4 ec11169_4270_1_487

@[reducible] noncomputable def ec11169_4270_1_515 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec11169_4270_1_489

@[reducible] noncomputable def ec11169_4270_1_516 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_502

@[reducible] noncomputable def ec11169_4270_1_519 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39)) ec11169_4270_1_490

@[reducible] noncomputable def ec11169_4270_1_521 :
    Nat :=
  ec11169_4270_1_32 ec11169_4270_1_492

@[reducible] noncomputable def ec11169_4270_1_522 :
    Nat :=
  Nat.add ec11169_4270_1_332 ec11169_4270_1_385

@[reducible] noncomputable def ec11169_4270_1_526 :
    Nat :=
  ec11169_4270_1_510 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_528 :
    Nat :=
  Nat.add ec11169_4270_1_319 ec11169_4270_1_385

@[reducible] noncomputable def ec11169_4270_1_529 :
    Nat :=
  Nat.add ec11169_4270_1_335 ec11169_4270_1_389

@[reducible] noncomputable def ec11169_4270_1_532 :
    Nat :=
  ec11169_4270_1_516 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_536 :
    Nat :=
  ec11169_4270_1_14 ec11169_4270_1_509

@[reducible] noncomputable def ec11169_4270_1_539 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec11169_4270_1_498

@[reducible] noncomputable def ec11169_4270_1_541 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec11169_4270_1_500

@[reducible] noncomputable def ec11169_4270_1_543 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec11169_4270_1_506

@[reducible] noncomputable def ec11169_4270_1_554 :
    Nat :=
  Nat.add ec11169_4270_1_416 ec11169_4270_1_322

@[reducible] noncomputable def ec11169_4270_1_560 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_8

@[reducible] noncomputable def ec11169_4270_1_563 :
    Nat :=
  Nat.add ec11169_4270_1_346 ec11169_4270_1_411

@[reducible] noncomputable def ec11169_4270_1_566 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_8

@[reducible] noncomputable def ec11169_4270_1_568 :
    Nat :=
  Nat.add ec11169_4270_1_408 ec11169_4270_1_362

@[reducible] noncomputable def ec11169_4270_1_569 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_552

@[reducible] noncomputable def ec11169_4270_1_570 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4270_1_564

@[reducible] noncomputable def ec11169_4270_1_572 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec11169_4270_1_528

@[reducible] noncomputable def ec11169_4270_1_574 :
    Nat :=
  ec11169_4270_1_4 ec11169_4270_1_529

@[reducible] noncomputable def ec11169_4270_1_576 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_552

@[reducible] noncomputable def ec11169_4270_1_580 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4270_1_564

@[reducible] noncomputable def ec11169_4270_1_581 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec11169_4270_1_522

@[reducible] noncomputable def ec11169_4270_1_582 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_62

@[reducible] noncomputable def ec11169_4270_1_583 :
    Nat :=
  Nat.add ec11169_4270_1_350 ec11169_4270_1_432

@[reducible] noncomputable def ec11169_4270_1_584 :
    Nat :=
  Nat.add ec11169_4270_1_356 ec11169_4270_1_440

@[reducible] noncomputable def ec11169_4270_1_587 :
    Nat :=
  Nat.mul (nat_lit 69) ec11169_4270_1_566

@[reducible] noncomputable def ec11169_4270_1_590 :
    Nat :=
  ec11169_4270_1_580 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_591 :
    Nat :=
  ec11169_4270_1_576 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_592 :
    Nat :=
  ec11169_4270_1_570 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_593 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_62

@[reducible] noncomputable def ec11169_4270_1_595 :
    Nat :=
  ec11169_4270_1_569 (nat_lit 1)

@[reducible] noncomputable def ec11169_4270_1_596 :
    Nat :=
  Nat.add ec11169_4270_1_358 ec11169_4270_1_431

@[reducible] noncomputable def ec11169_4270_1_598 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_560

@[reducible] noncomputable def ec11169_4270_1_601 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10239)) ec11169_4270_1_554

@[reducible] noncomputable def ec11169_4270_1_602 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec11169_4270_1_563

@[reducible] noncomputable def ec11169_4270_1_603 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec11169_4270_1_568

@[reducible] noncomputable def ec11169_4270_1_606 :
    Nat :=
  Nat.mul (nat_lit 69) ec11169_4270_1_591

@[reducible] noncomputable def ec11169_4270_1_607 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_592

@[reducible] noncomputable def ec11169_4270_1_609 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_111

@[reducible] noncomputable def ec11169_4270_1_610 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_2

@[reducible] noncomputable def ec11169_4270_1_611 :
    Nat :=
  Nat.add ec11169_4270_1_421 ec11169_4270_1_422

@[reducible] noncomputable def ec11169_4270_1_612 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_111

@[reducible] noncomputable def ec11169_4270_1_613 :
    Nat :=
  Nat.add ec11169_4270_1_380 ec11169_4270_1_435

@[reducible] noncomputable def ec11169_4270_1_614 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4270_1_595

@[reducible] noncomputable def ec11169_4270_1_615 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec11169_4270_1_592

@[reducible] noncomputable def ec11169_4270_1_616 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec11169_4270_1_590

@[reducible] noncomputable def ec11169_4270_1_617 :
    Nat :=
  Nat.mul (nat_lit 40) ec11169_4270_1_582

@[reducible] noncomputable def ec11169_4270_1_618 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_2

@[reducible] noncomputable def ec11169_4270_1_619 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_9

@[reducible] noncomputable def ec11169_4270_1_620 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_9

@[reducible] noncomputable def ec11169_4270_1_623 :
    Nat :=
  ec11169_4270_1_4 ec11169_4270_1_584

@[reducible] noncomputable def ec11169_4270_1_624 :
    Nat :=
  ec11169_4270_1_6 ec11169_4270_1_596

@[reducible] noncomputable def ec11169_4270_1_625 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3391280)) ec11169_4270_1_598

@[reducible] noncomputable def ec11169_4270_1_626 :
    Nat :=
  ec11169_4270_1_6 ec11169_4270_1_583

@[reducible] noncomputable def ec11169_4270_1_628 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_56

@[reducible] noncomputable def ec11169_4270_1_629 :
    Nat :=
  Nat.mul (nat_lit 100) ec11169_4270_1_609

@[reducible] noncomputable def ec11169_4270_1_631 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_161

@[reducible] noncomputable def ec11169_4270_1_632 :
    Nat :=
  Nat.mul (nat_lit 594) ec11169_4270_1_612

@[reducible] noncomputable def ec11169_4270_1_633 :
    Nat :=
  Nat.mul (nat_lit 7) ec11169_4270_1_609

@[reducible] noncomputable def ec11169_4270_1_635 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_52

@[reducible] noncomputable def ec11169_4270_1_638 :
    Nat :=
  Nat.mul (nat_lit 40) ec11169_4270_1_620

@[reducible] noncomputable def ec11169_4270_1_639 :
    Nat :=
  Nat.mul (nat_lit 2) ec11169_4270_1_609

@[reducible] noncomputable def ec11169_4270_1_640 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_56

@[reducible] noncomputable def ec11169_4270_1_642 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_52

@[reducible] noncomputable def ec11169_4270_1_643 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_161

@[reducible] noncomputable def ec11169_4270_1_644 :
    Nat :=
  ec11169_4270_1_32 ec11169_4270_1_613

@[reducible] noncomputable def ec11169_4270_1_645 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24178461052060362362322943)) ec11169_4270_1_607

@[reducible] noncomputable def ec11169_4270_1_646 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3422192)) ec11169_4270_1_614

@[reducible] noncomputable def ec11169_4270_1_648 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_93

@[reducible] noncomputable def ec11169_4270_1_649 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_118

@[reducible] noncomputable def ec11169_4270_1_650 :
    Nat :=
  Nat.add ec11169_4270_1_395 ec11169_4270_1_457

@[reducible] noncomputable def ec11169_4270_1_651 :
    Nat :=
  Nat.mul (nat_lit 40) ec11169_4270_1_642

@[reducible] noncomputable def ec11169_4270_1_652 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_233

@[reducible] noncomputable def ec11169_4270_1_653 :
    Nat :=
  Nat.mul (nat_lit 3) ec11169_4270_1_635

@[reducible] noncomputable def ec11169_4270_1_654 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_118

@[reducible] noncomputable def ec11169_4270_1_655 :
    Nat :=
  Nat.mul (nat_lit 2) ec11169_4270_1_628

@[reducible] noncomputable def ec11169_4270_1_656 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_93

@[reducible] noncomputable def ec11169_4270_1_657 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_233

@[reducible] noncomputable def ec11169_4270_1_658 :
    Nat :=
  Nat.mul (nat_lit 594) ec11169_4270_1_640

@[reducible] noncomputable def ec11169_4270_1_659 :
    Nat :=
  Nat.mul (nat_lit 100) ec11169_4270_1_628

@[reducible] noncomputable def ec11169_4270_1_666 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_186

@[reducible] noncomputable def ec11169_4270_1_667 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_365

@[reducible] noncomputable def ec11169_4270_1_670 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_174

@[reducible] noncomputable def ec11169_4270_1_671 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_186

@[reducible] noncomputable def ec11169_4270_1_672 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_365

@[reducible] noncomputable def ec11169_4270_1_674 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_174

@[reducible] noncomputable def ec11169_4270_1_677 :
    Nat :=
  ec11169_4270_1_32 ec11169_4270_1_650

@[reducible] noncomputable def ec11169_4270_1_679 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_254

@[reducible] noncomputable def ec11169_4270_1_680 :
    Nat :=
  Nat.mul (nat_lit 4) ec11169_4270_1_671

@[reducible] noncomputable def ec11169_4270_1_681 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_259

@[reducible] noncomputable def ec11169_4270_1_682 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_370

@[reducible] noncomputable def ec11169_4270_1_683 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_254

@[reducible] noncomputable def ec11169_4270_1_684 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_259

@[reducible] noncomputable def ec11169_4270_1_686 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_370

@[reducible] noncomputable def ec11169_4270_1_693 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_425

@[reducible] noncomputable def ec11169_4270_1_694 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_425

@[reducible] noncomputable def ec11169_4270_1_695 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_339

@[reducible] noncomputable def ec11169_4270_1_696 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_361

@[reducible] noncomputable def ec11169_4270_1_700 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_339

@[reducible] noncomputable def ec11169_4270_1_701 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_361

@[reducible] noncomputable def ec11169_4270_1_708 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_397

@[reducible] noncomputable def ec11169_4270_1_711 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_436

@[reducible] noncomputable def ec11169_4270_1_713 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_436

@[reducible] noncomputable def ec11169_4270_1_714 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_374

@[reducible] noncomputable def ec11169_4270_1_716 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_397

@[reducible] noncomputable def ec11169_4270_1_717 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_374

@[reducible] noncomputable def ec11169_4270_1_722 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_423

@[reducible] noncomputable def ec11169_4270_1_723 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_423

@[reducible] noncomputable def ec11169_4270_1_724 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_450

@[reducible] noncomputable def ec11169_4270_1_725 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4270_1_711

@[reducible] noncomputable def ec11169_4270_1_726 :
    Nat :=
  Nat.add ec11169_4270_1_611 ec11169_4270_1_343

@[reducible] noncomputable def ec11169_4270_1_728 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_407

@[reducible] noncomputable def ec11169_4270_1_729 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_407

@[reducible] noncomputable def ec11169_4270_1_730 :
    Nat :=
  Nat.add ec11169_4270_1_581 ec11169_4270_1_402

@[reducible] noncomputable def ec11169_4270_1_731 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_450

@[reducible] noncomputable def ec11169_4270_1_735 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_438

@[reducible] noncomputable def ec11169_4270_1_736 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_438

@[reducible] noncomputable def ec11169_4270_1_737 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4270_1_729

@[reducible] noncomputable def ec11169_4270_1_738 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_460

@[reducible] noncomputable def ec11169_4270_1_739 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_460

@[reducible] noncomputable def ec11169_4270_1_740 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_437

@[reducible] noncomputable def ec11169_4270_1_741 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_437

@[reducible] noncomputable def ec11169_4270_1_747 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec11169_4270_1_726

@[reducible] noncomputable def ec11169_4270_1_756 :
    Nat :=
  Nat.add ec11169_4270_1_429 ec11169_4270_1_603

@[reducible] noncomputable def ec11169_4270_1_757 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4270_1_738

@[reducible] noncomputable def ec11169_4270_1_758 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_448

@[reducible] noncomputable def ec11169_4270_1_759 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_449

@[reducible] noncomputable def ec11169_4270_1_760 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_449

@[reducible] noncomputable def ec11169_4270_1_761 :
    Nat :=
  Nat.add ec11169_4270_1_428 ec11169_4270_1_601

@[reducible] noncomputable def ec11169_4270_1_762 :
    Nat :=
  ec11169_4270_1_510 ec11169_4270_1_478

@[reducible] noncomputable def ec11169_4270_1_764 :
    Nat :=
  Nat.mul (nat_lit 65536) ec11169_4270_1_736

@[reducible] noncomputable def ec11169_4270_1_765 :
    Nat :=
  Nat.add ec11169_4270_1_626 ec11169_4270_1_401

@[reducible] noncomputable def ec11169_4270_1_767 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_448

@[reducible] noncomputable def ec11169_4270_1_768 :
    Nat :=
  Nat.add ec11169_4270_1_624 ec11169_4270_1_405

@[reducible] noncomputable def ec11169_4270_1_769 :
    Nat :=
  Nat.mul (nat_lit 256) ec11169_4270_1_739

@[reducible] noncomputable def ec11169_4270_1_771 :
    Nat :=
  ec11169_4270_1_516 ec11169_4270_1_478

@[reducible] noncomputable def ec11169_4270_1_773 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_461

@[reducible] noncomputable def ec11169_4270_1_774 :
    Nat :=
  Nat.mul (nat_lit 256) ec11169_4270_1_767

@[reducible] noncomputable def ec11169_4270_1_776 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_461

@[reducible] noncomputable def ec11169_4270_1_778 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4270_1_758

@[reducible] noncomputable def ec11169_4270_1_782 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_466

@[reducible] noncomputable def ec11169_4270_1_787 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_466

@[reducible] noncomputable def ec11169_4270_1_802 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_481

@[reducible] noncomputable def ec11169_4270_1_812 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_483

@[reducible] noncomputable def ec11169_4270_1_816 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_483

@[reducible] noncomputable def ec11169_4270_1_817 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_481

@[reducible] noncomputable def ec11169_4270_1_827 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_503

@[reducible] noncomputable def ec11169_4270_1_828 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_501

@[reducible] noncomputable def ec11169_4270_1_829 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_503

@[reducible] noncomputable def ec11169_4270_1_831 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_501

@[reducible] noncomputable def ec11169_4270_1_832 :
    Nat :=
  ec11169_4270_1_580 ec11169_4270_1_525

@[reducible] noncomputable def ec11169_4270_1_834 :
    Nat :=
  ec11169_4270_1_569 ec11169_4270_1_523

@[reducible] noncomputable def ec11169_4270_1_835 :
    Nat :=
  ec11169_4270_1_570 ec11169_4270_1_525

@[reducible] noncomputable def ec11169_4270_1_836 :
    Nat :=
  ec11169_4270_1_576 ec11169_4270_1_523

@[reducible] noncomputable def ec11169_4270_1_839 :
    Nat :=
  Nat.add ec11169_4270_1_532 ec11169_4270_1_633

@[reducible] noncomputable def ec11169_4270_1_844 :
    Nat :=
  Nat.add ec11169_4270_1_644 ec11169_4270_1_572

@[reducible] noncomputable def ec11169_4270_1_845 :
    Nat :=
  Nat.add ec11169_4270_1_587 ec11169_4270_1_629

@[reducible] noncomputable def ec11169_4270_1_847 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49148)) ec11169_4270_1_845

@[reducible] noncomputable def ec11169_4270_1_848 :
    Nat :=
  Nat.add ec11169_4270_1_617 ec11169_4270_1_657

@[reducible] noncomputable def ec11169_4270_1_849 :
    Nat :=
  Nat.add ec11169_4270_1_606 ec11169_4270_1_659

@[reducible] noncomputable def ec11169_4270_1_850 :
    Nat :=
  Nat.add ec11169_4270_1_610 ec11169_4270_1_653

@[reducible] noncomputable def ec11169_4270_1_851 :
    Nat :=
  Nat.add ec11169_4270_1_631 ec11169_4270_1_639

@[reducible] noncomputable def ec11169_4270_1_859 :
    Nat :=
  Nat.add ec11169_4270_1_682 ec11169_4270_1_593

@[reducible] noncomputable def ec11169_4270_1_865 :
    Nat :=
  ec11169_4270_1_17 ec11169_4270_1_850

@[reducible] noncomputable def ec11169_4270_1_869 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49596)) ec11169_4270_1_849

@[reducible] noncomputable def ec11169_4270_1_870 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_848

@[reducible] noncomputable def ec11169_4270_1_871 :
    Nat :=
  Nat.add ec11169_4270_1_638 ec11169_4270_1_670

@[reducible] noncomputable def ec11169_4270_1_872 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_859

@[reducible] noncomputable def ec11169_4270_1_873 :
    Nat :=
  Nat.add ec11169_4270_1_701 ec11169_4270_1_619

@[reducible] noncomputable def ec11169_4270_1_874 :
    Nat :=
  Nat.add ec11169_4270_1_666 ec11169_4270_1_656

@[reducible] noncomputable def ec11169_4270_1_875 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_871

@[reducible] noncomputable def ec11169_4270_1_877 :
    Nat :=
  Nat.add ec11169_4270_1_616 ec11169_4270_1_714

@[reducible] noncomputable def ec11169_4270_1_878 :
    Nat :=
  Nat.add ec11169_4270_1_526 ec11169_4270_1_771

@[reducible] noncomputable def ec11169_4270_1_879 :
    Nat :=
  Nat.add ec11169_4270_1_612 ec11169_4270_1_713

@[reducible] noncomputable def ec11169_4270_1_882 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_873

@[reducible] noncomputable def ec11169_4270_1_883 :
    Nat :=
  ec11169_4270_1_17 ec11169_4270_1_874

@[reducible] noncomputable def ec11169_4270_1_886 :
    Nat :=
  Nat.add ec11169_4270_1_723 ec11169_4270_1_615

@[reducible] noncomputable def ec11169_4270_1_887 :
    Nat :=
  Nat.add ec11169_4270_1_672 ec11169_4270_1_686

@[reducible] noncomputable def ec11169_4270_1_888 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_878

@[reducible] noncomputable def ec11169_4270_1_889 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1310716)) ec11169_4270_1_877

@[reducible] noncomputable def ec11169_4270_1_891 :
    Nat :=
  ec11169_4270_1_5 ec11169_4270_1_879

@[reducible] noncomputable def ec11169_4270_1_892 :
    Nat :=
  Nat.add ec11169_4270_1_762 ec11169_4270_1_593

@[reducible] noncomputable def ec11169_4270_1_893 :
    Nat :=
  Nat.add ec11169_4270_1_640 ec11169_4270_1_728

@[reducible] noncomputable def ec11169_4270_1_894 :
    Nat :=
  Nat.add ec11169_4270_1_693 ec11169_4270_1_667

@[reducible] noncomputable def ec11169_4270_1_895 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_887

@[reducible] noncomputable def ec11169_4270_1_898 :
    Nat :=
  Nat.add ec11169_4270_1_684 ec11169_4270_1_695

@[reducible] noncomputable def ec11169_4270_1_899 :
    Nat :=
  Nat.add ec11169_4270_1_683 ec11169_4270_1_696

@[reducible] noncomputable def ec11169_4270_1_901 :
    Nat :=
  Nat.add ec11169_4270_1_623 ec11169_4270_1_747

@[reducible] noncomputable def ec11169_4270_1_902 :
    Nat :=
  Nat.add ec11169_4270_1_760 ec11169_4270_1_618

@[reducible] noncomputable def ec11169_4270_1_903 :
    Nat :=
  ec11169_4270_1_5 ec11169_4270_1_893

@[reducible] noncomputable def ec11169_4270_1_904 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_892

@[reducible] noncomputable def ec11169_4270_1_905 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_894

@[reducible] noncomputable def ec11169_4270_1_906 :
    Nat :=
  Nat.add ec11169_4270_1_708 ec11169_4270_1_679

@[reducible] noncomputable def ec11169_4270_1_907 :
    Nat :=
  Nat.add ec11169_4270_1_632 ec11169_4270_1_769

@[reducible] noncomputable def ec11169_4270_1_909 :
    Nat :=
  Nat.add ec11169_4270_1_651 ec11169_4270_1_735

@[reducible] noncomputable def ec11169_4270_1_911 :
    Nat :=
  ec11169_4270_1_17 ec11169_4270_1_902

@[reducible] noncomputable def ec11169_4270_1_913 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_899

@[reducible] noncomputable def ec11169_4270_1_918 :
    Nat :=
  Nat.add ec11169_4270_1_680 ec11169_4270_1_723

@[reducible] noncomputable def ec11169_4270_1_926 :
    Nat :=
  Nat.add ec11169_4270_1_700 ec11169_4270_1_717

@[reducible] noncomputable def ec11169_4270_1_930 :
    Nat :=
  Nat.add ec11169_4270_1_802 ec11169_4270_1_619

@[reducible] noncomputable def ec11169_4270_1_931 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_906

@[reducible] noncomputable def ec11169_4270_1_932 :
    Nat :=
  ec11169_4270_1_10 ec11169_4270_1_907

@[reducible] noncomputable def ec11169_4270_1_933 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 196607)) ec11169_4270_1_909

@[reducible] noncomputable def ec11169_4270_1_936 :
    Nat :=
  Nat.add ec11169_4270_1_648 ec11169_4270_1_787

@[reducible] noncomputable def ec11169_4270_1_937 :
    Nat :=
  Nat.add ec11169_4270_1_658 ec11169_4270_1_774

@[reducible] noncomputable def ec11169_4270_1_938 :
    Nat :=
  ec11169_4270_1_17 ec11169_4270_1_926

@[reducible] noncomputable def ec11169_4270_1_939 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 655359)) ec11169_4270_1_918

@[reducible] noncomputable def ec11169_4270_1_940 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_930

@[reducible] noncomputable def ec11169_4270_1_944 :
    Nat :=
  Nat.add ec11169_4270_1_681 ec11169_4270_1_759

@[reducible] noncomputable def ec11169_4270_1_946 :
    Nat :=
  Nat.add ec11169_4270_1_714 ec11169_4270_1_722

@[reducible] noncomputable def ec11169_4270_1_954 :
    Nat :=
  ec11169_4270_1_10 ec11169_4270_1_937

@[reducible] noncomputable def ec11169_4270_1_961 :
    Nat :=
  ec11169_4270_1_17 ec11169_4270_1_936

@[reducible] noncomputable def ec11169_4270_1_962 :
    Nat :=
  Nat.add ec11169_4270_1_725 ec11169_4270_1_731

@[reducible] noncomputable def ec11169_4270_1_963 :
    Nat :=
  Nat.add ec11169_4270_1_829 ec11169_4270_1_649

@[reducible] noncomputable def ec11169_4270_1_964 :
    Nat :=
  Nat.add ec11169_4270_1_827 ec11169_4270_1_655

@[reducible] noncomputable def ec11169_4270_1_965 :
    Nat :=
  ec11169_4270_1_17 ec11169_4270_1_944

@[reducible] noncomputable def ec11169_4270_1_966 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1310722)) ec11169_4270_1_946

@[reducible] noncomputable def ec11169_4270_1_967 :
    Nat :=
  Nat.add ec11169_4270_1_654 ec11169_4270_1_834

@[reducible] noncomputable def ec11169_4270_1_968 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_963

@[reducible] noncomputable def ec11169_4270_1_971 :
    Nat :=
  Nat.add ec11169_4270_1_737 ec11169_4270_1_740

@[reducible] noncomputable def ec11169_4270_1_972 :
    Nat :=
  Nat.add ec11169_4270_1_757 ec11169_4270_1_724

@[reducible] noncomputable def ec11169_4270_1_977 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_967

@[reducible] noncomputable def ec11169_4270_1_992 :
    Nat :=
  Nat.add ec11169_4270_1_643 ec11169_4270_1_839

@[reducible] noncomputable def ec11169_4270_1_996 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_972

@[reducible] noncomputable def ec11169_4270_1_1002 :
    Nat :=
  Nat.add ec11169_4270_1_778 ec11169_4270_1_741

@[reducible] noncomputable def ec11169_4270_1_1009 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_992

@[reducible] noncomputable def ec11169_4270_1_1019 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_1002

@[reducible] noncomputable def ec11169_4270_1_1020 :
    Nat :=
  Nat.add ec11169_4270_1_625 ec11169_4270_1_847

@[reducible] noncomputable def ec11169_4270_1_1022 :
    Nat :=
  Nat.add ec11169_4270_1_776 ec11169_4270_1_817

@[reducible] noncomputable def ec11169_4270_1_1023 :
    Nat :=
  Nat.add ec11169_4270_1_782 ec11169_4270_1_812

@[reducible] noncomputable def ec11169_4270_1_1024 :
    Nat :=
  Nat.add ec11169_4270_1_652 ec11169_4270_1_851

@[reducible] noncomputable def ec11169_4270_1_1025 :
    Nat :=
  ec11169_4270_1_17 ec11169_4270_1_1023

@[reducible] noncomputable def ec11169_4270_1_1026 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_1022

@[reducible] noncomputable def ec11169_4270_1_1027 :
    Nat :=
  Nat.add ec11169_4270_1_836 ec11169_4270_1_773

@[reducible] noncomputable def ec11169_4270_1_1028 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_1024

@[reducible] noncomputable def ec11169_4270_1_1029 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_1027

@[reducible] noncomputable def ec11169_4270_1_1031 :
    Nat :=
  Nat.add ec11169_4270_1_831 ec11169_4270_1_835

@[reducible] noncomputable def ec11169_4270_1_1035 :
    Nat :=
  Nat.add ec11169_4270_1_645 ec11169_4270_1_911

@[reducible] noncomputable def ec11169_4270_1_1038 :
    Nat :=
  Nat.add ec11169_4270_1_954 ec11169_4270_1_646

@[reducible] noncomputable def ec11169_4270_1_1039 :
    Nat :=
  Nat.add ec11169_4270_1_764 ec11169_4270_1_886

@[reducible] noncomputable def ec11169_4270_1_1040 :
    Nat :=
  Nat.add ec11169_4270_1_674 ec11169_4270_1_964

@[reducible] noncomputable def ec11169_4270_1_1041 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec11169_4270_1_1039

@[reducible] noncomputable def ec11169_4270_1_1042 :
    Nat :=
  ec11169_4270_1_30 ec11169_4270_1_1040

@[reducible] noncomputable def ec11169_4270_1_1045 :
    Nat :=
  Nat.add ec11169_4270_1_962 ec11169_4270_1_694

@[reducible] noncomputable def ec11169_4270_1_1046 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_1045

@[reducible] noncomputable def ec11169_4270_1_1048 :
    Nat :=
  Nat.add ec11169_4270_1_971 ec11169_4270_1_716

@[reducible] noncomputable def ec11169_4270_1_1049 :
    Nat :=
  Nat.add ec11169_4270_1_832 ec11169_4270_1_898

@[reducible] noncomputable def ec11169_4270_1_1051 :
    Nat :=
  ec11169_4270_1_17 ec11169_4270_1_1049

@[reducible] noncomputable def ec11169_4270_1_1052 :
    Nat :=
  ec11169_4270_1_20 ec11169_4270_1_1048

@[reducible] noncomputable def ec11169_4270_1_1061 :
    Nat :=
  Nat.add ec11169_4270_1_895 ec11169_4270_1_872

@[reducible] noncomputable def ec11169_4270_1_1062 :
    Nat :=
  Nat.add ec11169_4270_1_904 ec11169_4270_1_870

@[reducible] noncomputable def ec11169_4270_1_1064 :
    Nat :=
  Nat.add ec11169_4270_1_875 ec11169_4270_1_931

@[reducible] noncomputable def ec11169_4270_1_1065 :
    Nat :=
  Nat.add ec11169_4270_1_961 ec11169_4270_1_865

@[reducible] noncomputable def ec11169_4270_1_1066 :
    Nat :=
  Nat.add ec11169_4270_1_816 ec11169_4270_1_1031

@[reducible] noncomputable def ec11169_4270_1_1067 :
    Nat :=
  Nat.add ec11169_4270_1_883 ec11169_4270_1_938

@[reducible] noncomputable def ec11169_4270_1_1069 :
    Nat :=
  ec11169_4270_1_17 ec11169_4270_1_1066

@[reducible] noncomputable def ec11169_4270_1_1070 :
    Nat :=
  Nat.add ec11169_4270_1_889 ec11169_4270_1_939

@[reducible] noncomputable def ec11169_4270_1_1073 :
    Nat :=
  Nat.add ec11169_4270_1_966 ec11169_4270_1_933

@[reducible] noncomputable def ec11169_4270_1_1074 :
    Nat :=
  Nat.add ec11169_4270_1_888 ec11169_4270_1_1020

@[reducible] noncomputable def ec11169_4270_1_1075 :
    Nat :=
  Nat.add ec11169_4270_1_869 ec11169_4270_1_1029

@[reducible] noncomputable def ec11169_4270_1_1076 :
    Nat :=
  Nat.add ec11169_4270_1_996 ec11169_4270_1_932

@[reducible] noncomputable def ec11169_4270_1_1077 :
    Nat :=
  Nat.add ec11169_4270_1_882 ec11169_4270_1_1026

@[reducible] noncomputable def ec11169_4270_1_1078 :
    Nat :=
  Nat.add ec11169_4270_1_940 ec11169_4270_1_977

@[reducible] noncomputable def ec11169_4270_1_1080 :
    Nat :=
  Nat.add ec11169_4270_1_1019 ec11169_4270_1_913

@[reducible] noncomputable def ec11169_4270_1_1087 :
    Nat :=
  Nat.add ec11169_4270_1_1028 ec11169_4270_1_1009

@[reducible] noncomputable def ec11169_4270_1_1090 :
    Nat :=
  Nat.add ec11169_4270_1_965 ec11169_4270_1_1035

@[reducible] noncomputable def ec11169_4270_1_1093 :
    Nat :=
  Nat.add ec11169_4270_1_905 ec11169_4270_1_1046

@[reducible] noncomputable def ec11169_4270_1_1095 :
    Nat :=
  Nat.add ec11169_4270_1_1052 ec11169_4270_1_903

@[reducible] noncomputable def ec11169_4270_1_1096 :
    Nat :=
  Nat.add ec11169_4270_1_1042 ec11169_4270_1_968

@[reducible] noncomputable def ec11169_4270_1_1100 :
    Nat :=
  Nat.add ec11169_4270_1_1041 ec11169_4270_1_1025

@[reducible] noncomputable def ec11169_4270_1_1108 :
    Nat :=
  Nat.add ec11169_4270_1_891 ec11169_4270_1_1076

@[reducible] noncomputable def ec11169_4270_1_1119 :
    Nat :=
  Nat.add ec11169_4270_1_1038 ec11169_4270_1_1075

@[reducible] noncomputable def ec11169_4270_1_1120 :
    Nat :=
  Nat.add ec11169_4270_1_1069 ec11169_4270_1_1051

@[reducible] noncomputable def ec11169_4270_1_1122 :
    Nat :=
  Nat.add ec11169_4270_1_1065 ec11169_4270_1_1067

@[reducible] noncomputable def ec11169_4270_1_1130 :
    Nat :=
  Nat.add ec11169_4270_1_1078 ec11169_4270_1_1064

@[reducible] noncomputable def ec11169_4270_1_1140 :
    Nat :=
  Nat.add ec11169_4270_1_1061 ec11169_4270_1_1087

@[reducible] noncomputable def ec11169_4270_1_1143 :
    Nat :=
  Nat.add ec11169_4270_1_1062 ec11169_4270_1_1093

@[reducible] noncomputable def ec11169_4270_1_1151 :
    Nat :=
  Nat.add ec11169_4270_1_1077 ec11169_4270_1_1096

@[reducible] noncomputable def ec11169_4270_1_1152 :
    Nat :=
  Nat.add ec11169_4270_1_1095 ec11169_4270_1_1080

@[reducible] noncomputable def ec11169_4270_1_1154 :
    Nat :=
  Nat.add ec11169_4270_1_1073 ec11169_4270_1_1100

@[reducible] noncomputable def ec11169_4270_1_1172 :
    Nat :=
  Nat.add ec11169_4270_1_1120 ec11169_4270_1_1070

@[reducible] noncomputable def ec11169_4270_1_1180 :
    Nat :=
  Nat.add ec11169_4270_1_1090 ec11169_4270_1_1122

@[reducible] noncomputable def ec11169_4270_1_1181 :
    Nat :=
  Nat.add ec11169_4270_1_1074 ec11169_4270_1_1143

@[reducible] noncomputable def ec11169_4270_1_1197 :
    Nat :=
  Nat.add ec11169_4270_1_1108 ec11169_4270_1_1140

@[reducible] noncomputable def ec11169_4270_1_1201 :
    Nat :=
  Nat.add ec11169_4270_1_1119 ec11169_4270_1_1130

@[reducible] noncomputable def ec11169_4270_1_1206 :
    Nat :=
  Nat.add ec11169_4270_1_1152 ec11169_4270_1_1151

@[reducible] noncomputable def ec11169_4270_1_1210 :
    Nat :=
  Nat.add ec11169_4270_1_1154 ec11169_4270_1_1172

@[reducible] noncomputable def ec11169_4874_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_37

@[reducible] noncomputable def ec11169_4874_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_41

@[reducible] noncomputable def ec11169_4874_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_41

@[reducible] noncomputable def ec11169_4874_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_37

@[reducible] noncomputable def ec11169_4874_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_48

@[reducible] noncomputable def ec11169_4874_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_48

@[reducible] noncomputable def ec11169_4874_1_80 :
    Nat :=
  ec11169_4874_1_60 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_81 :
    Nat :=
  ec11169_4874_1_68 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_84 :
    Nat :=
  ec11169_4874_1_72 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_87 :
    Nat :=
  ec11169_4874_1_70 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_93 :
    Nat :=
  ec11169_4874_1_56 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_78

@[reducible] noncomputable def ec11169_4874_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_79

@[reducible] noncomputable def ec11169_4874_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_78

@[reducible] noncomputable def ec11169_4874_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_91

@[reducible] noncomputable def ec11169_4874_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_83

@[reducible] noncomputable def ec11169_4874_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_83

@[reducible] noncomputable def ec11169_4874_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_91

@[reducible] noncomputable def ec11169_4874_1_116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_79

@[reducible] noncomputable def ec11169_4874_1_118 :
    Nat :=
  ec11169_4874_1_103 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_119 :
    Nat :=
  Nat.mul (nat_lit 16) ec11169_4874_1_84

@[reducible] noncomputable def ec11169_4874_1_124 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4874_1_81

@[reducible] noncomputable def ec11169_4874_1_125 :
    Nat :=
  Nat.mul (nat_lit 2) ec11169_4874_1_87

@[reducible] noncomputable def ec11169_4874_1_126 :
    Nat :=
  ec11169_4874_1_71 ec11169_4874_1_12

@[reducible] noncomputable def ec11169_4874_1_127 :
    Nat :=
  ec11169_4874_1_101 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_130 :
    Nat :=
  ec11169_4874_1_72 ec11169_4874_1_12

@[reducible] noncomputable def ec11169_4874_1_131 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4874_1_93

@[reducible] noncomputable def ec11169_4874_1_132 :
    Nat :=
  ec11169_4874_1_56 ec11169_4874_1_16

@[reducible] noncomputable def ec11169_4874_1_135 :
    Nat :=
  ec11169_4874_1_111 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_136 :
    Nat :=
  ec11169_4874_1_109 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_138 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec11169_4874_1_80

@[reducible] noncomputable def ec11169_4874_1_139 :
    Nat :=
  ec11169_4874_1_116 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_144 :
    Nat :=
  ec11169_4874_1_114 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_146 :
    Nat :=
  ec11169_4874_1_115 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_148 :
    Nat :=
  ec11169_4874_1_106 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_149 :
    Nat :=
  ec11169_4874_1_68 ec11169_4874_1_18

@[reducible] noncomputable def ec11169_4874_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_145

@[reducible] noncomputable def ec11169_4874_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_122

@[reducible] noncomputable def ec11169_4874_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_145

@[reducible] noncomputable def ec11169_4874_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_122

@[reducible] noncomputable def ec11169_4874_1_158 :
    Nat :=
  ec11169_4874_1_106 ec11169_4874_1_23

@[reducible] noncomputable def ec11169_4874_1_159 :
    Nat :=
  ec11169_4874_1_103 ec11169_4874_1_4

@[reducible] noncomputable def ec11169_4874_1_160 :
    Nat :=
  ec11169_4874_1_115 ec11169_4874_1_11

@[reducible] noncomputable def ec11169_4874_1_161 :
    Nat :=
  ec11169_4874_1_155 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_162 :
    Nat :=
  Nat.mul (nat_lit 1275) ec11169_4874_1_135

@[reducible] noncomputable def ec11169_4874_1_163 :
    Nat :=
  Nat.mul (nat_lit 297) ec11169_4874_1_139

@[reducible] noncomputable def ec11169_4874_1_166 :
    Nat :=
  ec11169_4874_1_109 ec11169_4874_1_11

@[reducible] noncomputable def ec11169_4874_1_170 :
    Nat :=
  Nat.mul (nat_lit 1275) ec11169_4874_1_144

@[reducible] noncomputable def ec11169_4874_1_171 :
    Nat :=
  ec11169_4874_1_114 ec11169_4874_1_25

@[reducible] noncomputable def ec11169_4874_1_174 :
    Nat :=
  ec11169_4874_1_101 ec11169_4874_1_23

@[reducible] noncomputable def ec11169_4874_1_175 :
    Nat :=
  ec11169_4874_1_157 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_176 :
    Nat :=
  Nat.mul (nat_lit 1275) ec11169_4874_1_136

@[reducible] noncomputable def ec11169_4874_1_180 :
    Nat :=
  ec11169_4874_1_154 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_183 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4874_1_130

@[reducible] noncomputable def ec11169_4874_1_190 :
    Nat :=
  ec11169_4874_1_111 ec11169_4874_1_25

@[reducible] noncomputable def ec11169_4874_1_191 :
    Nat :=
  ec11169_4874_1_116 ec11169_4874_1_4

@[reducible] noncomputable def ec11169_4874_1_194 :
    Nat :=
  ec11169_4874_1_151 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_195 :
    Nat :=
  ec11169_4874_1_22 ec11169_4874_1_131

@[reducible] noncomputable def ec11169_4874_1_198 :
    Nat → Nat :=
  Nat.add ec11169_4874_1_170

@[reducible] noncomputable def ec11169_4874_1_203 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec11169_4874_1_124

@[reducible] noncomputable def ec11169_4874_1_209 :
    Nat :=
  Nat.mul (nat_lit 64) ec11169_4874_1_171

@[reducible] noncomputable def ec11169_4874_1_210 :
    Nat :=
  ec11169_4874_1_157 ec11169_4874_1_15

@[reducible] noncomputable def ec11169_4874_1_211 :
    Nat :=
  Nat.mul (nat_lit 31875) ec11169_4874_1_161

@[reducible] noncomputable def ec11169_4874_1_212 :
    Nat :=
  ec11169_4874_1_109 ec11169_4874_1_43

@[reducible] noncomputable def ec11169_4874_1_213 :
    Nat :=
  Nat.mul (nat_lit 200) ec11169_4874_1_166

@[reducible] noncomputable def ec11169_4874_1_214 :
    Nat :=
  ec11169_4874_1_114 ec11169_4874_1_54

@[reducible] noncomputable def ec11169_4874_1_217 :
    Nat :=
  ec11169_4874_1_106 ec11169_4874_1_39

@[reducible] noncomputable def ec11169_4874_1_218 :
    Nat :=
  ec11169_4874_1_103 ec11169_4874_1_51

@[reducible] noncomputable def ec11169_4874_1_219 :
    Nat :=
  ec11169_4874_1_116 ec11169_4874_1_51

@[reducible] noncomputable def ec11169_4874_1_221 :
    Nat :=
  Nat.mul (nat_lit 64) ec11169_4874_1_160

@[reducible] noncomputable def ec11169_4874_1_224 :
    Nat :=
  ec11169_4874_1_115 ec11169_4874_1_43

@[reducible] noncomputable def ec11169_4874_1_225 :
    Nat :=
  Nat.mul (nat_lit 891) ec11169_4874_1_175

@[reducible] noncomputable def ec11169_4874_1_227 :
    Nat :=
  ec11169_4874_1_111 ec11169_4874_1_54

@[reducible] noncomputable def ec11169_4874_1_229 :
    Nat :=
  ec11169_4874_1_151 ec11169_4874_1_1

@[reducible] noncomputable def ec11169_4874_1_230 :
    Nat :=
  Nat.mul (nat_lit 64) ec11169_4874_1_190

@[reducible] noncomputable def ec11169_4874_1_231 :
    Nat :=
  ec11169_4874_1_155 ec11169_4874_1_1

@[reducible] noncomputable def ec11169_4874_1_233 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4874_1_194

@[reducible] noncomputable def ec11169_4874_1_234 :
    Nat :=
  ec11169_4874_1_101 ec11169_4874_1_39

@[reducible] noncomputable def ec11169_4874_1_235 :
    Nat :=
  Nat.mul (nat_lit 594) ec11169_4874_1_158

@[reducible] noncomputable def ec11169_4874_1_237 :
    Nat :=
  ec11169_4874_1_154 ec11169_4874_1_15

@[reducible] noncomputable def ec11169_4874_1_246 :
    Nat :=
  Nat.mul (nat_lit 256) ec11169_4874_1_234

@[reducible] noncomputable def ec11169_4874_1_247 :
    Nat :=
  Nat.mul (nat_lit 64) ec11169_4874_1_227

@[reducible] noncomputable def ec11169_4874_1_248 :
    Nat :=
  Nat.mul (nat_lit 128) ec11169_4874_1_218

@[reducible] noncomputable def ec11169_4874_1_249 :
    Nat :=
  ec11169_4874_1_155 ec11169_4874_1_44

@[reducible] noncomputable def ec11169_4874_1_251 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4874_1_210

@[reducible] noncomputable def ec11169_4874_1_253 :
    Nat :=
  ec11169_4874_1_154 ec11169_4874_1_46

@[reducible] noncomputable def ec11169_4874_1_256 :
    Nat :=
  ec11169_4874_1_151 ec11169_4874_1_44

@[reducible] noncomputable def ec11169_4874_1_257 :
    Nat :=
  ec11169_4874_1_157 ec11169_4874_1_46

@[reducible] noncomputable def ec11169_4874_1_258 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4874_1_219

@[reducible] noncomputable def ec11169_4874_1_260 :
    Nat :=
  Nat.add ec11169_4874_1_231 (nat_lit 0)

@[reducible] noncomputable def ec11169_4874_1_263 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31362)) ec11169_4874_1_233

@[reducible] noncomputable def ec11169_4874_1_267 :
    Nat :=
  ec11169_4874_1_151 ec11169_4874_1_82

@[reducible] noncomputable def ec11169_4874_1_268 :
    Nat :=
  Nat.mul (nat_lit 64) ec11169_4874_1_256

@[reducible] noncomputable def ec11169_4874_1_269 :
    Nat :=
  ec11169_4874_1_157 ec11169_4874_1_86

@[reducible] noncomputable def ec11169_4874_1_272 :
    Nat :=
  ec11169_4874_1_154 ec11169_4874_1_86

@[reducible] noncomputable def ec11169_4874_1_281 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec11169_4874_1_260

@[reducible] noncomputable def ec11169_4874_1_284 :
    Nat :=
  Nat.add ec11169_4874_1_138 ec11169_4874_1_149

@[reducible] noncomputable def ec11169_4874_1_286 :
    Nat :=
  Nat.mul (nat_lit 64) ec11169_4874_1_272

@[reducible] noncomputable def ec11169_4874_1_290 :
    Nat :=
  Nat.add ec11169_4874_1_126 ec11169_4874_1_119

@[reducible] noncomputable def ec11169_4874_1_291 :
    Nat :=
  Nat.add ec11169_4874_1_125 ec11169_4874_1_132

@[reducible] noncomputable def ec11169_4874_1_292 :
    Nat :=
  Nat.mul (nat_lit 8) ec11169_4874_1_267

@[reducible] noncomputable def ec11169_4874_1_304 :
    Nat :=
  Nat.add ec11169_4874_1_148 ec11169_4874_1_174

@[reducible] noncomputable def ec11169_4874_1_329 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec11169_4874_1_304

@[reducible] noncomputable def ec11169_4874_1_330 :
    Nat :=
  Nat.add ec11169_4874_1_214 ec11169_4874_1_190

@[reducible] noncomputable def ec11169_4874_1_332 :
    Nat :=
  ec11169_4874_1_198 ec11169_4874_1_230

@[reducible] noncomputable def ec11169_4874_1_335 :
    Nat :=
  Nat.add ec11169_4874_1_176 ec11169_4874_1_221

@[reducible] noncomputable def ec11169_4874_1_339 :
    Nat :=
  Nat.add ec11169_4874_1_171 ec11169_4874_1_227

@[reducible] noncomputable def ec11169_4874_1_341 :
    Nat :=
  Nat.add ec11169_4874_1_175 ec11169_4874_1_237

@[reducible] noncomputable def ec11169_4874_1_345 :
    Nat :=
  ec11169_4874_1_198 ec11169_4874_1_247

@[reducible] noncomputable def ec11169_4874_1_348 :
    Nat :=
  Nat.add ec11169_4874_1_163 ec11169_4874_1_248

@[reducible] noncomputable def ec11169_4874_1_351 :
    Nat :=
  Nat.add ec11169_4874_1_213 ec11169_4874_1_224

@[reducible] noncomputable def ec11169_4874_1_352 :
    Nat :=
  Nat.add ec11169_4874_1_249 ec11169_4874_1_194

@[reducible] noncomputable def ec11169_4874_1_354 :
    Nat :=
  Nat.add ec11169_4874_1_258 ec11169_4874_1_159

@[reducible] noncomputable def ec11169_4874_1_356 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_347

@[reducible] noncomputable def ec11169_4874_1_357 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_330

@[reducible] noncomputable def ec11169_4874_1_358 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_339

@[reducible] noncomputable def ec11169_4874_1_359 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 199)) ec11169_4874_1_335

@[reducible] noncomputable def ec11169_4874_1_360 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 383)) ec11169_4874_1_341

@[reducible] noncomputable def ec11169_4874_1_361 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_347

@[reducible] noncomputable def ec11169_4874_1_364 :
    Nat :=
  ec11169_4874_1_361 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_365 :
    Nat :=
  ec11169_4874_1_356 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_370 :
    Nat :=
  Nat.add ec11169_4874_1_235 ec11169_4874_1_246

@[reducible] noncomputable def ec11169_4874_1_375 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_351

@[reducible] noncomputable def ec11169_4874_1_376 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 511)) ec11169_4874_1_352

@[reducible] noncomputable def ec11169_4874_1_377 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec11169_4874_1_348

@[reducible] noncomputable def ec11169_4874_1_381 :
    Nat :=
  ec11169_4874_1_9 ec11169_4874_1_354

@[reducible] noncomputable def ec11169_4874_1_395 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4874_1_364

@[reducible] noncomputable def ec11169_4874_1_397 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_19

@[reducible] noncomputable def ec11169_4874_1_401 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_19

@[reducible] noncomputable def ec11169_4874_1_407 :
    Nat → Nat :=
  Nat.add ec11169_4874_1_397

@[reducible] noncomputable def ec11169_4874_1_409 :
    Nat :=
  Nat.add ec11169_4874_1_251 ec11169_4874_1_269

@[reducible] noncomputable def ec11169_4874_1_411 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_45

@[reducible] noncomputable def ec11169_4874_1_412 :
    Nat :=
  Nat.mul (nat_lit 594) ec11169_4874_1_397

@[reducible] noncomputable def ec11169_4874_1_413 :
    Nat :=
  Nat.add ec11169_4874_1_211 ec11169_4874_1_292

@[reducible] noncomputable def ec11169_4874_1_415 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_45

@[reducible] noncomputable def ec11169_4874_1_417 :
    Nat :=
  Nat.add ec11169_4874_1_225 ec11169_4874_1_286

@[reducible] noncomputable def ec11169_4874_1_419 :
    Nat :=
  ec11169_4874_1_17 ec11169_4874_1_395

@[reducible] noncomputable def ec11169_4874_1_420 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_75

@[reducible] noncomputable def ec11169_4874_1_421 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4874_1_415

@[reducible] noncomputable def ec11169_4874_1_424 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_75

@[reducible] noncomputable def ec11169_4874_1_436 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_141

@[reducible] noncomputable def ec11169_4874_1_442 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_141

@[reducible] noncomputable def ec11169_4874_1_446 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec11169_4874_1_438

@[reducible] noncomputable def ec11169_4874_1_447 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec11169_4874_1_438

@[reducible] noncomputable def ec11169_4874_1_450 :
    Nat :=
  ec11169_4874_1_446 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_456 :
    Nat :=
  ec11169_4874_1_447 (nat_lit 1)

@[reducible] noncomputable def ec11169_4874_1_458 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_185

@[reducible] noncomputable def ec11169_4874_1_467 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_24

@[reducible] noncomputable def ec11169_4874_1_468 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_208

@[reducible] noncomputable def ec11169_4874_1_471 :
    Nat :=
  Nat.add (nat_lit 0) ec11169_4874_1_450

@[reducible] noncomputable def ec11169_4874_1_475 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_24

@[reducible] noncomputable def ec11169_4874_1_477 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_208

@[reducible] noncomputable def ec11169_4874_1_493 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_52

@[reducible] noncomputable def ec11169_4874_1_495 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_259

@[reducible] noncomputable def ec11169_4874_1_497 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_259

@[reducible] noncomputable def ec11169_4874_1_504 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_52

@[reducible] noncomputable def ec11169_4874_1_505 :
    Nat → Nat :=
  Nat.add ec11169_4874_1_493

@[reducible] noncomputable def ec11169_4874_1_510 :
    Nat :=
  ec11169_4874_1_3 ec11169_4874_1_471

@[reducible] noncomputable def ec11169_4874_1_514 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_273

@[reducible] noncomputable def ec11169_4874_1_518 :
    Nat :=
  Nat.mul (nat_lit 4) ec11169_4874_1_504

@[reducible] noncomputable def ec11169_4874_1_522 :
    Nat :=
  Nat.mul (nat_lit 594) ec11169_4874_1_493

@[reducible] noncomputable def ec11169_4874_1_523 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_273

@[reducible] noncomputable def ec11169_4874_1_524 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_88

@[reducible] noncomputable def ec11169_4874_1_527 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_88

@[reducible] noncomputable def ec11169_4874_1_533 :
    Nat :=
  Nat.mul (nat_lit 256) ec11169_4874_1_514

@[reducible] noncomputable def ec11169_4874_1_535 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_293

@[reducible] noncomputable def ec11169_4874_1_537 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_293

@[reducible] noncomputable def ec11169_4874_1_546 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_140

@[reducible] noncomputable def ec11169_4874_1_547 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4874_1_524

@[reducible] noncomputable def ec11169_4874_1_548 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_140

@[reducible] noncomputable def ec11169_4874_1_552 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4874_1_523

@[reducible] noncomputable def ec11169_4874_1_558 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_184

@[reducible] noncomputable def ec11169_4874_1_560 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_300

@[reducible] noncomputable def ec11169_4874_1_564 :
    Nat :=
  Nat.add ec11169_4874_1_409 ec11169_4874_1_253

@[reducible] noncomputable def ec11169_4874_1_565 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_184

@[reducible] noncomputable def ec11169_4874_1_569 :
    Nat :=
  Nat.add ec11169_4874_1_281 ec11169_4874_1_376

@[reducible] noncomputable def ec11169_4874_1_572 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_300

@[reducible] noncomputable def ec11169_4874_1_574 :
    Nat :=
  Nat.add ec11169_4874_1_413 ec11169_4874_1_263

@[reducible] noncomputable def ec11169_4874_1_577 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_216

@[reducible] noncomputable def ec11169_4874_1_581 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_216

@[reducible] noncomputable def ec11169_4874_1_582 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_317

@[reducible] noncomputable def ec11169_4874_1_583 :
    Nat :=
  Nat.mul (nat_lit 2) ec11169_4874_1_572

@[reducible] noncomputable def ec11169_4874_1_584 :
    Nat :=
  Nat.mul (nat_lit 200) ec11169_4874_1_560

@[reducible] noncomputable def ec11169_4874_1_594 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_564

@[reducible] noncomputable def ec11169_4874_1_602 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_250

@[reducible] noncomputable def ec11169_4874_1_606 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_250

@[reducible] noncomputable def ec11169_4874_1_609 :
    Nat :=
  ec11169_4874_1_361 ec11169_4874_1_331

@[reducible] noncomputable def ec11169_4874_1_610 :
    Nat :=
  ec11169_4874_1_356 ec11169_4874_1_331

@[reducible] noncomputable def ec11169_4874_1_618 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_271

@[reducible] noncomputable def ec11169_4874_1_627 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_271

@[reducible] noncomputable def ec11169_4874_1_639 :
    Nat :=
  Nat.add ec11169_4874_1_345 ec11169_4874_1_357

@[reducible] noncomputable def ec11169_4874_1_648 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_294

@[reducible] noncomputable def ec11169_4874_1_651 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_294

@[reducible] noncomputable def ec11169_4874_1_672 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_301

@[reducible] noncomputable def ec11169_4874_1_675 :
    Nat :=
  Nat.mul (nat_lit 6) ec11169_4874_1_651

@[reducible] noncomputable def ec11169_4874_1_676 :
    Nat :=
  Nat.mul (nat_lit 256) ec11169_4874_1_648

@[reducible] noncomputable def ec11169_4874_1_678 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_301

@[reducible] noncomputable def ec11169_4874_1_686 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_310

@[reducible] noncomputable def ec11169_4874_1_687 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_310

@[reducible] noncomputable def ec11169_4874_1_693 :
    Nat :=
  Nat.add ec11169_4874_1_365 ec11169_4874_1_401

@[reducible] noncomputable def ec11169_4874_1_699 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_333

@[reducible] noncomputable def ec11169_4874_1_704 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_333

@[reducible] noncomputable def ec11169_4874_1_709 :
    Nat :=
  ec11169_4874_1_17 ec11169_4874_1_693

@[reducible] noncomputable def ec11169_4874_1_716 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_346

@[reducible] noncomputable def ec11169_4874_1_717 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_346

@[reducible] noncomputable def ec11169_4874_1_718 :
    Nat :=
  ec11169_4874_1_407 ec11169_4874_1_411

@[reducible] noncomputable def ec11169_4874_1_725 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_372

@[reducible] noncomputable def ec11169_4874_1_727 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_372

@[reducible] noncomputable def ec11169_4874_1_731 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 76031)) ec11169_4874_1_718

@[reducible] noncomputable def ec11169_4874_1_732 :
    Nat → Nat :=
  Nat.add ec11169_4874_1_725

@[reducible] noncomputable def ec11169_4874_1_736 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_386

@[reducible] noncomputable def ec11169_4874_1_742 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_386

@[reducible] noncomputable def ec11169_4874_1_743 :
    Nat :=
  Nat.mul (nat_lit 400) ec11169_4874_1_727

@[reducible] noncomputable def ec11169_4874_1_749 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_416

@[reducible] noncomputable def ec11169_4874_1_751 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_416

@[reducible] noncomputable def ec11169_4874_1_753 :
    Nat :=
  ec11169_4874_1_447 ec11169_4874_1_425

@[reducible] noncomputable def ec11169_4874_1_755 :
    Nat :=
  ec11169_4874_1_446 ec11169_4874_1_425

@[reducible] noncomputable def ec11169_4874_1_758 :
    Nat :=
  Nat.add ec11169_4874_1_424 ec11169_4874_1_442

@[reducible] noncomputable def ec11169_4874_1_770 :
    Nat :=
  ec11169_4874_1_10 ec11169_4874_1_758

@[reducible] noncomputable def ec11169_4874_1_775 :
    Nat :=
  Nat.add ec11169_4874_1_468 ec11169_4874_1_420

@[reducible] noncomputable def ec11169_4874_1_786 :
    Nat :=
  Nat.add ec11169_4874_1_421 ec11169_4874_1_497

@[reducible] noncomputable def ec11169_4874_1_791 :
    Nat :=
  ec11169_4874_1_407 ec11169_4874_1_535

@[reducible] noncomputable def ec11169_4874_1_794 :
    Nat :=
  ec11169_4874_1_10 ec11169_4874_1_775

@[reducible] noncomputable def ec11169_4874_1_800 :
    Nat :=
  Nat.add ec11169_4874_1_412 ec11169_4874_1_533

@[reducible] noncomputable def ec11169_4874_1_801 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_791

@[reducible] noncomputable def ec11169_4874_1_804 :
    Nat :=
  Nat.add ec11169_4874_1_456 ec11169_4874_1_504

@[reducible] noncomputable def ec11169_4874_1_806 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 296)) ec11169_4874_1_800

@[reducible] noncomputable def ec11169_4874_1_810 :
    Nat :=
  Nat.add ec11169_4874_1_417 ec11169_4874_1_594

@[reducible] noncomputable def ec11169_4874_1_811 :
    Nat :=
  ec11169_4874_1_3 ec11169_4874_1_804

@[reducible] noncomputable def ec11169_4874_1_812 :
    Nat :=
  Nat.add ec11169_4874_1_436 ec11169_4874_1_572

@[reducible] noncomputable def ec11169_4874_1_817 :
    Nat :=
  ec11169_4874_1_505 ec11169_4874_1_527

@[reducible] noncomputable def ec11169_4874_1_818 :
    Nat :=
  ec11169_4874_1_10 ec11169_4874_1_812

@[reducible] noncomputable def ec11169_4874_1_819 :
    Nat :=
  Nat.add ec11169_4874_1_552 ec11169_4874_1_495

@[reducible] noncomputable def ec11169_4874_1_821 :
    Nat :=
  Nat.add ec11169_4874_1_458 ec11169_4874_1_583

@[reducible] noncomputable def ec11169_4874_1_823 :
    Nat :=
  ec11169_4874_1_7 ec11169_4874_1_817

@[reducible] noncomputable def ec11169_4874_1_825 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_821

@[reducible] noncomputable def ec11169_4874_1_827 :
    Nat :=
  ec11169_4874_1_10 ec11169_4874_1_819

@[reducible] noncomputable def ec11169_4874_1_831 :
    Nat :=
  Nat.add ec11169_4874_1_548 ec11169_4874_1_565

@[reducible] noncomputable def ec11169_4874_1_835 :
    Nat :=
  Nat.add ec11169_4874_1_419 ec11169_4874_1_709

@[reducible] noncomputable def ec11169_4874_1_838 :
    Nat :=
  ec11169_4874_1_6 ec11169_4874_1_831

@[reducible] noncomputable def ec11169_4874_1_840 :
    Nat :=
  Nat.add ec11169_4874_1_602 ec11169_4874_1_546

@[reducible] noncomputable def ec11169_4874_1_841 :
    Nat :=
  Nat.add ec11169_4874_1_537 ec11169_4874_1_610

@[reducible] noncomputable def ec11169_4874_1_847 :
    Nat :=
  Nat.add ec11169_4874_1_547 ec11169_4874_1_627

@[reducible] noncomputable def ec11169_4874_1_854 :
    Nat :=
  ec11169_4874_1_6 ec11169_4874_1_840

@[reducible] noncomputable def ec11169_4874_1_855 :
    Nat :=
  ec11169_4874_1_505 ec11169_4874_1_686

@[reducible] noncomputable def ec11169_4874_1_857 :
    Nat :=
  Nat.add ec11169_4874_1_522 ec11169_4874_1_676

@[reducible] noncomputable def ec11169_4874_1_858 :
    Nat :=
  Nat.add ec11169_4874_1_584 ec11169_4874_1_609

@[reducible] noncomputable def ec11169_4874_1_864 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_858

@[reducible] noncomputable def ec11169_4874_1_865 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_855

@[reducible] noncomputable def ec11169_4874_1_866 :
    Nat :=
  ec11169_4874_1_0 ec11169_4874_1_857

@[reducible] noncomputable def ec11169_4874_1_875 :
    Nat :=
  Nat.add ec11169_4874_1_743 ec11169_4874_1_467

@[reducible] noncomputable def ec11169_4874_1_885 :
    Nat :=
  Nat.add ec11169_4874_1_475 ec11169_4874_1_751

@[reducible] noncomputable def ec11169_4874_1_886 :
    Nat :=
  ec11169_4874_1_732 ec11169_4874_1_518

@[reducible] noncomputable def ec11169_4874_1_888 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_875

@[reducible] noncomputable def ec11169_4874_1_890 :
    Nat :=
  Nat.add ec11169_4874_1_675 ec11169_4874_1_618

@[reducible] noncomputable def ec11169_4874_1_892 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_885

@[reducible] noncomputable def ec11169_4874_1_896 :
    Nat :=
  Nat.add ec11169_4874_1_717 ec11169_4874_1_577

@[reducible] noncomputable def ec11169_4874_1_897 :
    Nat :=
  Nat.add ec11169_4874_1_558 ec11169_4874_1_725

@[reducible] noncomputable def ec11169_4874_1_898 :
    Nat :=
  ec11169_4874_1_6 ec11169_4874_1_890

@[reducible] noncomputable def ec11169_4874_1_906 :
    Nat :=
  ec11169_4874_1_6 ec11169_4874_1_897

@[reducible] noncomputable def ec11169_4874_1_907 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_896

@[reducible] noncomputable def ec11169_4874_1_908 :
    Nat :=
  Nat.add ec11169_4874_1_786 ec11169_4874_1_477

@[reducible] noncomputable def ec11169_4874_1_917 :
    Nat :=
  ec11169_4874_1_10 ec11169_4874_1_908

@[reducible] noncomputable def ec11169_4874_1_922 :
    Nat :=
  Nat.add ec11169_4874_1_581 ec11169_4874_1_755

@[reducible] noncomputable def ec11169_4874_1_923 :
    Nat :=
  Nat.add ec11169_4874_1_687 ec11169_4874_1_699

@[reducible] noncomputable def ec11169_4874_1_931 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_922

@[reducible] noncomputable def ec11169_4874_1_933 :
    Nat :=
  Nat.add ec11169_4874_1_678 ec11169_4874_1_736

@[reducible] noncomputable def ec11169_4874_1_940 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_933

@[reducible] noncomputable def ec11169_4874_1_945 :
    Nat :=
  ec11169_4874_1_732 ec11169_4874_1_716

@[reducible] noncomputable def ec11169_4874_1_951 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_945

@[reducible] noncomputable def ec11169_4874_1_966 :
    Nat :=
  Nat.add ec11169_4874_1_749 ec11169_4874_1_753

@[reducible] noncomputable def ec11169_4874_1_976 :
    Nat :=
  Nat.add ec11169_4874_1_841 ec11169_4874_1_582

@[reducible] noncomputable def ec11169_4874_1_980 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_976

@[reducible] noncomputable def ec11169_4874_1_983 :
    Nat :=
  Nat.add ec11169_4874_1_847 ec11169_4874_1_606

@[reducible] noncomputable def ec11169_4874_1_986 :
    Nat :=
  ec11169_4874_1_6 ec11169_4874_1_983

@[reducible] noncomputable def ec11169_4874_1_989 :
    Nat :=
  Nat.add ec11169_4874_1_806 ec11169_4874_1_770

@[reducible] noncomputable def ec11169_4874_1_990 :
    Nat :=
  Nat.add ec11169_4874_1_825 ec11169_4874_1_731

@[reducible] noncomputable def ec11169_4874_1_1004 :
    Nat :=
  Nat.add ec11169_4874_1_931 ec11169_4874_1_510

@[reducible] noncomputable def ec11169_4874_1_1011 :
    Nat :=
  Nat.add ec11169_4874_1_801 ec11169_4874_1_835

@[reducible] noncomputable def ec11169_4874_1_1012 :
    Nat :=
  Nat.add ec11169_4874_1_742 ec11169_4874_1_886

@[reducible] noncomputable def ec11169_4874_1_1013 :
    Nat :=
  Nat.add ec11169_4874_1_923 ec11169_4874_1_672

@[reducible] noncomputable def ec11169_4874_1_1015 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_1012

@[reducible] noncomputable def ec11169_4874_1_1017 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_1013

@[reducible] noncomputable def ec11169_4874_1_1032 :
    Nat :=
  Nat.add ec11169_4874_1_811 ec11169_4874_1_907

@[reducible] noncomputable def ec11169_4874_1_1033 :
    Nat :=
  Nat.add ec11169_4874_1_866 ec11169_4874_1_838

@[reducible] noncomputable def ec11169_4874_1_1034 :
    Nat :=
  Nat.add ec11169_4874_1_966 ec11169_4874_1_704

@[reducible] noncomputable def ec11169_4874_1_1036 :
    Nat :=
  ec11169_4874_1_26 ec11169_4874_1_1034

@[reducible] noncomputable def ec11169_4874_1_1038 :
    Nat :=
  Nat.add ec11169_4874_1_917 ec11169_4874_1_827

@[reducible] noncomputable def ec11169_4874_1_1049 :
    Nat :=
  Nat.add ec11169_4874_1_940 ec11169_4874_1_823

@[reducible] noncomputable def ec11169_4874_1_1051 :
    Nat :=
  Nat.add ec11169_4874_1_865 ec11169_4874_1_906

@[reducible] noncomputable def ec11169_4874_1_1064 :
    Nat :=
  Nat.add ec11169_4874_1_818 ec11169_4874_1_980

@[reducible] noncomputable def ec11169_4874_1_1067 :
    Nat :=
  Nat.add ec11169_4874_1_951 ec11169_4874_1_892

@[reducible] noncomputable def ec11169_4874_1_1071 :
    Nat :=
  Nat.add ec11169_4874_1_854 ec11169_4874_1_986

@[reducible] noncomputable def ec11169_4874_1_1076 :
    Nat :=
  Nat.add ec11169_4874_1_864 ec11169_4874_1_990

@[reducible] noncomputable def ec11169_4874_1_1080 :
    Nat :=
  Nat.add ec11169_4874_1_794 ec11169_4874_1_1038

@[reducible] noncomputable def ec11169_4874_1_1085 :
    Nat :=
  Nat.add ec11169_4874_1_898 ec11169_4874_1_1033

@[reducible] noncomputable def ec11169_4874_1_1092 :
    Nat :=
  Nat.add ec11169_4874_1_888 ec11169_4874_1_1049

@[reducible] noncomputable def ec11169_4874_1_1101 :
    Nat :=
  Nat.add ec11169_4874_1_1017 ec11169_4874_1_1015

@[reducible] noncomputable def ec11169_4874_1_1102 :
    Nat :=
  Nat.add ec11169_4874_1_1004 ec11169_4874_1_1032

@[reducible] noncomputable def ec11169_4874_1_1110 :
    Nat :=
  Nat.add ec11169_4874_1_989 ec11169_4874_1_1064

@[reducible] noncomputable def ec11169_4874_1_1131 :
    Nat :=
  Nat.add ec11169_4874_1_1011 ec11169_4874_1_1076

@[reducible] noncomputable def ec11169_4874_1_1145 :
    Nat :=
  Nat.add ec11169_4874_1_1036 ec11169_4874_1_1101

@[reducible] noncomputable def ec11169_4874_1_1147 :
    Nat :=
  Nat.add ec11169_4874_1_1067 ec11169_4874_1_1092

@[reducible] noncomputable def ec11169_4874_1_1148 :
    Nat :=
  Nat.add ec11169_4874_1_1071 ec11169_4874_1_1085

@[reducible] noncomputable def ec11169_4874_1_1161 :
    Nat :=
  Nat.add ec11169_4874_1_1080 ec11169_4874_1_1110

@[reducible] noncomputable def ec11169_4874_1_1180 :
    Nat :=
  Nat.add ec11169_4874_1_1051 ec11169_4874_1_1145

@[reducible] noncomputable def ec11169_4874_1_1211 :
    Nat :=
  Nat.add ec11169_4874_1_1102 ec11169_4874_1_1147

@[reducible] noncomputable def ec11169_4874_1_1254 :
    Nat :=
  Nat.add ec11169_4874_1_1148 ec11169_4874_1_1180

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_DigitSum_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Scalar estimates for accumulating digits

We use the manuscript's precision level at *each* index independently.
We don't need the additional reduction to just three circuits.
The tail is controlled directly: any polynomial in `log(k+log m)`
at depth `k = N - j ≥ 1` from the end
is absorbed by `c k + (log m)^(1/4)`, even leaving room for inexpensive
summation. We allow a bounded cumulative expenditure, charging both price
errors and log-width errors against the same `1/k^2` schedule.

`D` denotes the uniform digit size/error constant in `HasDigitCircuits`
(not a site). `Fits` says the width bounds can cover both initialization
and each step.

Asymptotic estimates here use the `scl` tactic from OAI.NumberTheory.Transcendence.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum

open Primes Real Filter

variable {sa : ScaleParams}

variable {K : Type} [Field K] [NumberField K]
variable (Q : DigitPrime K)

@[reducible] noncomputable def ec81416_6903_1_87 :
    Nat :=
  ec81416_6903_1_82 (nat_lit 1)

@[reducible] noncomputable def ec81416_6903_1_454 :
    Nat :=
  ec81416_6903_1_0 ec81416_6903_1_438

@[reducible] noncomputable def ec81416_6903_1_455 :
    Nat :=
  ec81416_6903_1_451 (nat_lit 1)

@[reducible] noncomputable def ec81416_6903_1_457 :
    Nat :=
  ec81416_6903_1_453 (nat_lit 1)

@[reducible] noncomputable def ec81416_6903_1_463 :
    Nat :=
  Nat.mul (nat_lit 70) ec81416_6903_1_455

@[reducible] noncomputable def ec81416_6903_1_464 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_6903_1_457

@[reducible] noncomputable def ec81416_6903_1_465 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_6903_1_455

@[reducible] noncomputable def ec81416_6903_1_467 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_6903_1_455

@[reducible] noncomputable def ec81416_6903_1_468 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_3

@[reducible] noncomputable def ec81416_6903_1_470 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_3

@[reducible] noncomputable def ec81416_6903_1_472 :
    Nat :=
  Nat.add ec81416_6903_1_419 ec81416_6903_1_298

@[reducible] noncomputable def ec81416_6903_1_475 :
    Nat :=
  Nat.add ec81416_6903_1_417 ec81416_6903_1_299

@[reducible] noncomputable def ec81416_6903_1_477 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_62

@[reducible] noncomputable def ec81416_6903_1_478 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_62

@[reducible] noncomputable def ec81416_6903_1_481 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15845632502391698915663431925759)) ec81416_6903_1_465

@[reducible] noncomputable def ec81416_6903_1_482 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6903_1_473

@[reducible] noncomputable def ec81416_6903_1_484 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6903_1_473

@[reducible] noncomputable def ec81416_6903_1_488 :
    Nat :=
  ec81416_6903_1_484 (nat_lit 1)

@[reducible] noncomputable def ec81416_6903_1_490 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_111

@[reducible] noncomputable def ec81416_6903_1_491 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_111

@[reducible] noncomputable def ec81416_6903_1_492 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_6903_1_478

@[reducible] noncomputable def ec81416_6903_1_493 :
    Nat :=
  ec81416_6903_1_482 (nat_lit 1)

@[reducible] noncomputable def ec81416_6903_1_494 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec81416_6903_1_472

@[reducible] noncomputable def ec81416_6903_1_495 :
    Nat :=
  ec81416_6903_1_0 ec81416_6903_1_475

@[reducible] noncomputable def ec81416_6903_1_496 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_6903_1_493

@[reducible] noncomputable def ec81416_6903_1_497 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_179

@[reducible] noncomputable def ec81416_6903_1_498 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_25

@[reducible] noncomputable def ec81416_6903_1_499 :
    Nat :=
  Nat.mul (nat_lit 70) ec81416_6903_1_493

@[reducible] noncomputable def ec81416_6903_1_500 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_6903_1_491

@[reducible] noncomputable def ec81416_6903_1_501 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_179

@[reducible] noncomputable def ec81416_6903_1_502 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_6903_1_488

@[reducible] noncomputable def ec81416_6903_1_503 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_6903_1_493

@[reducible] noncomputable def ec81416_6903_1_504 :
    Nat :=
  Nat.mul (nat_lit 1) ec81416_6903_1_490

@[reducible] noncomputable def ec81416_6903_1_505 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_25

@[reducible] noncomputable def ec81416_6903_1_507 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_234

@[reducible] noncomputable def ec81416_6903_1_508 :
    Nat :=
  Nat.add ec81416_6903_1_432 ec81416_6903_1_332

@[reducible] noncomputable def ec81416_6903_1_509 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_43

@[reducible] noncomputable def ec81416_6903_1_510 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_234

@[reducible] noncomputable def ec81416_6903_1_511 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_43

@[reducible] noncomputable def ec81416_6903_1_512 :
    Nat :=
  Nat.add ec81416_6903_1_343 ec81416_6903_1_421

@[reducible] noncomputable def ec81416_6903_1_513 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_6903_1_505

@[reducible] noncomputable def ec81416_6903_1_514 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2076918743398819016558286467867934719)) ec81416_6903_1_496

@[reducible] noncomputable def ec81416_6903_1_516 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_99

@[reducible] noncomputable def ec81416_6903_1_517 :
    Nat :=
  Nat.mul (nat_lit 1) ec81416_6903_1_509

@[reducible] noncomputable def ec81416_6903_1_518 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_310

@[reducible] noncomputable def ec81416_6903_1_519 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_310

@[reducible] noncomputable def ec81416_6903_1_520 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_99

@[reducible] noncomputable def ec81416_6903_1_521 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_6903_1_511

@[reducible] noncomputable def ec81416_6903_1_522 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_323

@[reducible] noncomputable def ec81416_6903_1_525 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_185

@[reducible] noncomputable def ec81416_6903_1_528 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_185

@[reducible] noncomputable def ec81416_6903_1_529 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_323

@[reducible] noncomputable def ec81416_6903_1_533 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_251

@[reducible] noncomputable def ec81416_6903_1_534 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_336

@[reducible] noncomputable def ec81416_6903_1_535 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_336

theorem ec81416_6903_1_536 :
    ∀ (r t v : Real), @Filter.Eventually Nat (fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) (nat_lit 3) (@Nat.cast Real Real.instNatCast i)) ec81416_6903_1_26 :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natTop Bool.false (ec81416_6903_1_471 r t v) (nat_lit 3) Nat ec81416_6903_1_26 (fun (x : Nat) ↦ x) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto Nat ec81416_6903_1_26)

@[reducible] noncomputable def ec81416_6903_1_537 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_348

@[reducible] noncomputable def ec81416_6903_1_538 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_348

@[reducible] noncomputable def ec81416_6903_1_539 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_277

@[reducible] noncomputable def ec81416_6903_1_540 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_277

@[reducible] noncomputable def ec81416_6903_1_542 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_330

@[reducible] noncomputable def ec81416_6903_1_543 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_359

@[reducible] noncomputable def ec81416_6903_1_544 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_330

@[reducible] noncomputable def ec81416_6903_1_545 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_6903_1_539

@[reducible] noncomputable def ec81416_6903_1_546 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_359

@[reducible] noncomputable def ec81416_6903_1_547 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_340

@[reducible] noncomputable def ec81416_6903_1_548 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_340

@[reducible] noncomputable def ec81416_6903_1_549 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_369

@[reducible] noncomputable def ec81416_6903_1_550 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_369

@[reducible] noncomputable def ec81416_6903_1_551 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_6903_1_546

@[reducible] noncomputable def ec81416_6903_1_552 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_351

@[reducible] noncomputable def ec81416_6903_1_553 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_379

@[reducible] noncomputable def ec81416_6903_1_554 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_351

@[reducible] noncomputable def ec81416_6903_1_555 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_379

@[reducible] noncomputable def ec81416_6903_1_557 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_355

@[reducible] noncomputable def ec81416_6903_1_561 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_392

@[reducible] noncomputable def ec81416_6903_1_562 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_392

@[reducible] noncomputable def ec81416_6903_1_563 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_355

@[reducible] noncomputable def ec81416_6903_1_564 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_403

@[reducible] noncomputable def ec81416_6903_1_565 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_403

@[reducible] noncomputable def ec81416_6903_1_566 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_362

@[reducible] noncomputable def ec81416_6903_1_567 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_362

@[reducible] noncomputable def ec81416_6903_1_568 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_6903_1_565

@[reducible] noncomputable def ec81416_6903_1_569 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_375

@[reducible] noncomputable def ec81416_6903_1_570 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_375

@[reducible] noncomputable def ec81416_6903_1_571 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_407

@[reducible] noncomputable def ec81416_6903_1_572 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_407

@[reducible] noncomputable def ec81416_6903_1_573 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_6903_1_570

@[reducible] noncomputable def ec81416_6903_1_574 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_413

@[reducible] noncomputable def ec81416_6903_1_575 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_390

@[reducible] noncomputable def ec81416_6903_1_576 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_390

@[reducible] noncomputable def ec81416_6903_1_577 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_413

@[reducible] noncomputable def ec81416_6903_1_578 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_400

@[reducible] noncomputable def ec81416_6903_1_579 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_424

@[reducible] noncomputable def ec81416_6903_1_580 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_424

@[reducible] noncomputable def ec81416_6903_1_581 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_400

@[reducible] noncomputable def ec81416_6903_1_582 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_409

@[reducible] noncomputable def ec81416_6903_1_583 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_435

@[reducible] noncomputable def ec81416_6903_1_584 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_409

@[reducible] noncomputable def ec81416_6903_1_585 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_435

@[reducible] noncomputable def ec81416_6903_1_586 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_6903_1_582

@[reducible] noncomputable def ec81416_6903_1_587 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_414

@[reducible] noncomputable def ec81416_6903_1_588 :
    Nat :=
  ec81416_6903_1_453 ec81416_6903_1_437

@[reducible] noncomputable def ec81416_6903_1_589 :
    Nat :=
  ec81416_6903_1_451 ec81416_6903_1_437

@[reducible] noncomputable def ec81416_6903_1_590 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_6903_1_585

@[reducible] noncomputable def ec81416_6903_1_591 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_414

@[reducible] noncomputable def ec81416_6903_1_592 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_427

@[reducible] noncomputable def ec81416_6903_1_593 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_427

@[reducible] noncomputable def ec81416_6903_1_594 :
    Nat :=
  Nat.add ec81416_6903_1_415 ec81416_6903_1_495

@[reducible] noncomputable def ec81416_6903_1_595 :
    Nat :=
  Nat.add ec81416_6903_1_420 ec81416_6903_1_494

@[reducible] noncomputable def ec81416_6903_1_596 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_434

@[reducible] noncomputable def ec81416_6903_1_597 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_434

@[reducible] noncomputable def ec81416_6903_1_598 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_439

@[reducible] noncomputable def ec81416_6903_1_599 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_439

@[reducible] noncomputable def ec81416_6903_1_601 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_450

@[reducible] noncomputable def ec81416_6903_1_602 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_450

@[reducible] noncomputable def ec81416_6903_1_603 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_6903_1_602

@[reducible] noncomputable def ec81416_6903_1_604 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_456

@[reducible] noncomputable def ec81416_6903_1_605 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_456

@[reducible] noncomputable def ec81416_6903_1_606 :
    Nat :=
  Nat.add ec81416_6903_1_477 ec81416_6903_1_467

@[reducible] noncomputable def ec81416_6903_1_607 :
    Nat :=
  ec81416_6903_1_484 ec81416_6903_1_462

@[reducible] noncomputable def ec81416_6903_1_608 :
    Nat :=
  Nat.add ec81416_6903_1_464 ec81416_6903_1_477

@[reducible] noncomputable def ec81416_6903_1_609 :
    Nat :=
  ec81416_6903_1_482 ec81416_6903_1_462

@[reducible] noncomputable def ec81416_6903_1_610 :
    Nat :=
  Nat.add ec81416_6903_1_468 ec81416_6903_1_477

@[reducible] noncomputable def ec81416_6903_1_611 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 858993459174)) ec81416_6903_1_608

@[reducible] noncomputable def ec81416_6903_1_612 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_610

@[reducible] noncomputable def ec81416_6903_1_616 :
    Nat :=
  Nat.add ec81416_6903_1_500 ec81416_6903_1_463

@[reducible] noncomputable def ec81416_6903_1_621 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 17179901951)) ec81416_6903_1_616

@[reducible] noncomputable def ec81416_6903_1_622 :
    Nat :=
  Nat.add ec81416_6903_1_492 ec81416_6903_1_501

@[reducible] noncomputable def ec81416_6903_1_623 :
    Nat :=
  Nat.add ec81416_6903_1_502 ec81416_6903_1_498

@[reducible] noncomputable def ec81416_6903_1_624 :
    Nat :=
  Nat.add ec81416_6903_1_498 ec81416_6903_1_503

@[reducible] noncomputable def ec81416_6903_1_625 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_622

@[reducible] noncomputable def ec81416_6903_1_626 :
    Nat :=
  Nat.add ec81416_6903_1_510 ec81416_6903_1_504

@[reducible] noncomputable def ec81416_6903_1_627 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 112589990683443174)) ec81416_6903_1_623

@[reducible] noncomputable def ec81416_6903_1_628 :
    Nat :=
  Nat.add ec81416_6903_1_521 ec81416_6903_1_499

@[reducible] noncomputable def ec81416_6903_1_629 :
    Nat :=
  Nat.add ec81416_6903_1_513 ec81416_6903_1_516

@[reducible] noncomputable def ec81416_6903_1_631 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 562951027195903)) ec81416_6903_1_628

@[reducible] noncomputable def ec81416_6903_1_632 :
    Nat :=
  ec81416_6903_1_22 ec81416_6903_1_629

@[reducible] noncomputable def ec81416_6903_1_633 :
    Nat :=
  Nat.add ec81416_6903_1_544 ec81416_6903_1_503

@[reducible] noncomputable def ec81416_6903_1_634 :
    Nat :=
  Nat.add ec81416_6903_1_519 ec81416_6903_1_538

@[reducible] noncomputable def ec81416_6903_1_635 :
    Nat :=
  ec81416_6903_1_24 ec81416_6903_1_634

@[reducible] noncomputable def ec81416_6903_1_636 :
    Nat :=
  Nat.add ec81416_6903_1_533 ec81416_6903_1_544

@[reducible] noncomputable def ec81416_6903_1_638 :
    Nat :=
  Nat.add ec81416_6903_1_583 ec81416_6903_1_470

@[reducible] noncomputable def ec81416_6903_1_639 :
    Nat :=
  Nat.add ec81416_6903_1_571 ec81416_6903_1_504

@[reducible] noncomputable def ec81416_6903_1_640 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_636

@[reducible] noncomputable def ec81416_6903_1_641 :
    Nat :=
  Nat.add ec81416_6903_1_579 ec81416_6903_1_490

@[reducible] noncomputable def ec81416_6903_1_642 :
    Nat :=
  Nat.add ec81416_6903_1_568 ec81416_6903_1_518

@[reducible] noncomputable def ec81416_6903_1_643 :
    Nat :=
  Nat.add ec81416_6903_1_537 ec81416_6903_1_555

@[reducible] noncomputable def ec81416_6903_1_644 :
    Nat :=
  ec81416_6903_1_9 ec81416_6903_1_641

@[reducible] noncomputable def ec81416_6903_1_645 :
    Nat :=
  ec81416_6903_1_24 ec81416_6903_1_643

@[reducible] noncomputable def ec81416_6903_1_646 :
    Nat :=
  ec81416_6903_1_21 ec81416_6903_1_642

@[reducible] noncomputable def ec81416_6903_1_647 :
    Nat :=
  Nat.add ec81416_6903_1_497 ec81416_6903_1_589

@[reducible] noncomputable def ec81416_6903_1_648 :
    Nat :=
  Nat.add ec81416_6903_1_534 ec81416_6903_1_577

@[reducible] noncomputable def ec81416_6903_1_649 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_647

@[reducible] noncomputable def ec81416_6903_1_650 :
    Nat :=
  Nat.add ec81416_6903_1_553 ec81416_6903_1_562

@[reducible] noncomputable def ec81416_6903_1_651 :
    Nat :=
  Nat.add ec81416_6903_1_547 ec81416_6903_1_566

@[reducible] noncomputable def ec81416_6903_1_652 :
    Nat :=
  Nat.add ec81416_6903_1_590 ec81416_6903_1_518

@[reducible] noncomputable def ec81416_6903_1_653 :
    Nat :=
  Nat.add ec81416_6903_1_576 ec81416_6903_1_540

@[reducible] noncomputable def ec81416_6903_1_654 :
    Nat :=
  ec81416_6903_1_24 ec81416_6903_1_648

@[reducible] noncomputable def ec81416_6903_1_656 :
    Nat :=
  Nat.add ec81416_6903_1_592 ec81416_6903_1_517

@[reducible] noncomputable def ec81416_6903_1_658 :
    Nat :=
  Nat.add ec81416_6903_1_588 ec81416_6903_1_522

@[reducible] noncomputable def ec81416_6903_1_659 :
    Nat :=
  ec81416_6903_1_22 ec81416_6903_1_653

@[reducible] noncomputable def ec81416_6903_1_660 :
    Nat :=
  ec81416_6903_1_16 ec81416_6903_1_651

@[reducible] noncomputable def ec81416_6903_1_661 :
    Nat :=
  ec81416_6903_1_21 ec81416_6903_1_652

@[reducible] noncomputable def ec81416_6903_1_662 :
    Nat :=
  Nat.add ec81416_6903_1_598 ec81416_6903_1_509

@[reducible] noncomputable def ec81416_6903_1_663 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_658

@[reducible] noncomputable def ec81416_6903_1_664 :
    Nat :=
  ec81416_6903_1_30 ec81416_6903_1_662

@[reducible] noncomputable def ec81416_6903_1_665 :
    Nat :=
  Nat.add ec81416_6903_1_564 ec81416_6903_1_572

@[reducible] noncomputable def ec81416_6903_1_666 :
    Nat :=
  Nat.add ec81416_6903_1_574 ec81416_6903_1_562

@[reducible] noncomputable def ec81416_6903_1_667 :
    Nat :=
  Nat.add ec81416_6903_1_580 ec81416_6903_1_561

@[reducible] noncomputable def ec81416_6903_1_668 :
    Nat :=
  Nat.add ec81416_6903_1_586 ec81416_6903_1_548

@[reducible] noncomputable def ec81416_6903_1_669 :
    Nat :=
  Nat.add ec81416_6903_1_604 ec81416_6903_1_525

@[reducible] noncomputable def ec81416_6903_1_670 :
    Nat :=
  Nat.add ec81416_6903_1_520 ec81416_6903_1_609

@[reducible] noncomputable def ec81416_6903_1_671 :
    Nat :=
  Nat.add ec81416_6903_1_567 ec81416_6903_1_578

@[reducible] noncomputable def ec81416_6903_1_672 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 53687091199)) ec81416_6903_1_668

@[reducible] noncomputable def ec81416_6903_1_673 :
    Nat :=
  ec81416_6903_1_9 ec81416_6903_1_667

@[reducible] noncomputable def ec81416_6903_1_674 :
    Nat :=
  ec81416_6903_1_17 ec81416_6903_1_669

@[reducible] noncomputable def ec81416_6903_1_675 :
    Nat :=
  ec81416_6903_1_22 ec81416_6903_1_670

@[reducible] noncomputable def ec81416_6903_1_676 :
    Nat :=
  ec81416_6903_1_16 ec81416_6903_1_671

@[reducible] noncomputable def ec81416_6903_1_677 :
    Nat :=
  Nat.add ec81416_6903_1_557 ec81416_6903_1_596

@[reducible] noncomputable def ec81416_6903_1_678 :
    Nat :=
  Nat.add ec81416_6903_1_603 ec81416_6903_1_548

@[reducible] noncomputable def ec81416_6903_1_679 :
    Nat :=
  ec81416_6903_1_16 ec81416_6903_1_677

@[reducible] noncomputable def ec81416_6903_1_680 :
    Nat :=
  Nat.add ec81416_6903_1_551 ec81416_6903_1_606

@[reducible] noncomputable def ec81416_6903_1_681 :
    Nat :=
  Nat.add ec81416_6903_1_581 ec81416_6903_1_591

@[reducible] noncomputable def ec81416_6903_1_683 :
    Nat :=
  ec81416_6903_1_24 ec81416_6903_1_678

@[reducible] noncomputable def ec81416_6903_1_684 :
    Nat :=
  Nat.add ec81416_6903_1_607 ec81416_6903_1_552

@[reducible] noncomputable def ec81416_6903_1_685 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec81416_6903_1_680

@[reducible] noncomputable def ec81416_6903_1_686 :
    Nat :=
  Nat.add ec81416_6903_1_584 ec81416_6903_1_593

@[reducible] noncomputable def ec81416_6903_1_687 :
    Nat :=
  ec81416_6903_1_22 ec81416_6903_1_684

@[reducible] noncomputable def ec81416_6903_1_689 :
    Nat :=
  Nat.add ec81416_6903_1_597 ec81416_6903_1_591

@[reducible] noncomputable def ec81416_6903_1_690 :
    Nat :=
  Nat.add ec81416_6903_1_599 ec81416_6903_1_587

@[reducible] noncomputable def ec81416_6903_1_691 :
    Nat :=
  Nat.add ec81416_6903_1_549 ec81416_6903_1_626

@[reducible] noncomputable def ec81416_6903_1_692 :
    Nat :=
  ec81416_6903_1_30 ec81416_6903_1_690

@[reducible] noncomputable def ec81416_6903_1_693 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_691

@[reducible] noncomputable def ec81416_6903_1_694 :
    Nat :=
  Nat.add ec81416_6903_1_573 ec81416_6903_1_624

@[reducible] noncomputable def ec81416_6903_1_695 :
    Nat :=
  Nat.add ec81416_6903_1_545 ec81416_6903_1_633

@[reducible] noncomputable def ec81416_6903_1_696 :
    Nat :=
  Nat.add ec81416_6903_1_507 ec81416_6903_1_638

@[reducible] noncomputable def ec81416_6903_1_697 :
    Nat :=
  Nat.add ec81416_6903_1_601 ec81416_6903_1_605

@[reducible] noncomputable def ec81416_6903_1_698 :
    Nat :=
  Nat.add ec81416_6903_1_640 ec81416_6903_1_514

@[reducible] noncomputable def ec81416_6903_1_699 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_695

@[reducible] noncomputable def ec81416_6903_1_700 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_696

@[reducible] noncomputable def ec81416_6903_1_701 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 819224)) ec81416_6903_1_694

@[reducible] noncomputable def ec81416_6903_1_702 :
    Nat :=
  Nat.add ec81416_6903_1_529 ec81416_6903_1_639

@[reducible] noncomputable def ec81416_6903_1_703 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_702

@[reducible] noncomputable def ec81416_6903_1_704 :
    Nat :=
  Nat.add ec81416_6903_1_661 ec81416_6903_1_481

@[reducible] noncomputable def ec81416_6903_1_705 :
    Nat :=
  Nat.add ec81416_6903_1_650 ec81416_6903_1_535

@[reducible] noncomputable def ec81416_6903_1_708 :
    Nat :=
  ec81416_6903_1_24 ec81416_6903_1_705

@[reducible] noncomputable def ec81416_6903_1_709 :
    Nat :=
  Nat.add ec81416_6903_1_554 ec81416_6903_1_656

@[reducible] noncomputable def ec81416_6903_1_710 :
    Nat :=
  Nat.add ec81416_6903_1_666 ec81416_6903_1_543

@[reducible] noncomputable def ec81416_6903_1_711 :
    Nat :=
  ec81416_6903_1_22 ec81416_6903_1_709

@[reducible] noncomputable def ec81416_6903_1_712 :
    Nat :=
  Nat.add ec81416_6903_1_665 ec81416_6903_1_550

@[reducible] noncomputable def ec81416_6903_1_713 :
    Nat :=
  ec81416_6903_1_24 ec81416_6903_1_710

@[reducible] noncomputable def ec81416_6903_1_714 :
    Nat :=
  ec81416_6903_1_34 ec81416_6903_1_712

@[reducible] noncomputable def ec81416_6903_1_715 :
    Nat :=
  Nat.add ec81416_6903_1_646 ec81416_6903_1_612

@[reducible] noncomputable def ec81416_6903_1_716 :
    Nat :=
  Nat.add ec81416_6903_1_681 ec81416_6903_1_563

@[reducible] noncomputable def ec81416_6903_1_717 :
    Nat :=
  ec81416_6903_1_16 ec81416_6903_1_716

@[reducible] noncomputable def ec81416_6903_1_719 :
    Nat :=
  Nat.add ec81416_6903_1_686 ec81416_6903_1_575

@[reducible] noncomputable def ec81416_6903_1_720 :
    Nat :=
  Nat.add ec81416_6903_1_689 ec81416_6903_1_569

@[reducible] noncomputable def ec81416_6903_1_721 :
    Nat :=
  ec81416_6903_1_22 ec81416_6903_1_719

@[reducible] noncomputable def ec81416_6903_1_722 :
    Nat :=
  ec81416_6903_1_16 ec81416_6903_1_720

@[reducible] noncomputable def ec81416_6903_1_723 :
    Nat :=
  Nat.add ec81416_6903_1_542 ec81416_6903_1_697

@[reducible] noncomputable def ec81416_6903_1_724 :
    Nat :=
  ec81416_6903_1_17 ec81416_6903_1_723

@[reducible] noncomputable def ec81416_6903_1_726 :
    Nat :=
  Nat.add ec81416_6903_1_625 ec81416_6903_1_673

@[reducible] noncomputable def ec81416_6903_1_727 :
    Nat :=
  Nat.add ec81416_6903_1_635 ec81416_6903_1_663

@[reducible] noncomputable def ec81416_6903_1_728 :
    Nat :=
  Nat.add ec81416_6903_1_632 ec81416_6903_1_674

@[reducible] noncomputable def ec81416_6903_1_729 :
    Nat :=
  Nat.add ec81416_6903_1_645 ec81416_6903_1_649

@[reducible] noncomputable def ec81416_6903_1_730 :
    Real → Real → Real → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec81416_6903_1_26 :=
  fun (r t v : Real) ↦ ec81416_6903_1_212 (ec81416_6903_1_48 (ec81416_6903_1_48 (ec81416_6903_1_48 (ec81416_6903_1_48 (@OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec81416_6903_1_26 (ec81416_6903_1_515 r t v) (ec81416_6903_1_536 r t v)) ec81416_6903_1_58) ec81416_6903_1_326) ec81416_6903_1_430) (ec81416_6903_1_48 ec81416_6903_1_430 ec81416_6903_1_430))

@[reducible] noncomputable def ec81416_6903_1_732 :
    Nat :=
  Nat.add ec81416_6903_1_664 ec81416_6903_1_672

@[reducible] noncomputable def ec81416_6903_1_733 :
    Nat :=
  Nat.add ec81416_6903_1_676 ec81416_6903_1_675

@[reducible] noncomputable def ec81416_6903_1_734 :
    Nat :=
  Nat.add ec81416_6903_1_714 ec81416_6903_1_611

@[reducible] noncomputable def ec81416_6903_1_735 :
    Nat :=
  Nat.add ec81416_6903_1_627 ec81416_6903_1_711

@[reducible] noncomputable def ec81416_6903_1_736 :
    Nat :=
  Nat.add ec81416_6903_1_701 ec81416_6903_1_659

@[reducible] noncomputable def ec81416_6903_1_737 :
    Nat :=
  Nat.add ec81416_6903_1_700 ec81416_6903_1_693

@[reducible] noncomputable def ec81416_6903_1_738 :
    Nat :=
  Nat.add ec81416_6903_1_644 ec81416_6903_1_715

@[reducible] noncomputable def ec81416_6903_1_739 :
    Nat :=
  Nat.add ec81416_6903_1_621 ec81416_6903_1_727

@[reducible] noncomputable def ec81416_6903_1_740 :
    Nat :=
  Nat.add ec81416_6903_1_660 ec81416_6903_1_724

@[reducible] noncomputable def ec81416_6903_1_742 :
    Nat :=
  Nat.add ec81416_6903_1_708 ec81416_6903_1_713

@[reducible] noncomputable def ec81416_6903_1_743 :
    Nat :=
  Nat.add ec81416_6903_1_699 ec81416_6903_1_717

@[reducible] noncomputable def ec81416_6903_1_744 :
    Nat :=
  Nat.add ec81416_6903_1_687 ec81416_6903_1_728

@[reducible] noncomputable def ec81416_6903_1_745 :
    Nat :=
  Nat.add ec81416_6903_1_683 ec81416_6903_1_733

@[reducible] noncomputable def ec81416_6903_1_746 :
    Nat :=
  Nat.add ec81416_6903_1_692 ec81416_6903_1_732

@[reducible] noncomputable def ec81416_6903_1_747 :
    Nat :=
  Nat.add ec81416_6903_1_685 ec81416_6903_1_734

@[reducible] noncomputable def ec81416_6903_1_748 :
    Nat :=
  Nat.add ec81416_6903_1_631 ec81416_6903_1_740

@[reducible] noncomputable def ec81416_6903_1_749 :
    Nat :=
  Nat.add ec81416_6903_1_703 ec81416_6903_1_737

@[reducible] noncomputable def ec81416_6903_1_750 :
    Nat :=
  Nat.add ec81416_6903_1_654 ec81416_6903_1_742

@[reducible] noncomputable def ec81416_6903_1_751 :
    Nat :=
  Nat.add ec81416_6903_1_704 ec81416_6903_1_739

@[reducible] noncomputable def ec81416_6903_1_752 :
    Nat :=
  Nat.add ec81416_6903_1_721 ec81416_6903_1_735

@[reducible] noncomputable def ec81416_6903_1_753 :
    Nat :=
  Nat.add ec81416_6903_1_722 ec81416_6903_1_736

@[reducible] noncomputable def ec81416_6903_1_754 :
    Nat :=
  Nat.add ec81416_6903_1_679 ec81416_6903_1_743

@[reducible] noncomputable def ec81416_6903_1_755 :
    Nat :=
  Nat.add ec81416_6903_1_726 ec81416_6903_1_738

@[reducible] noncomputable def ec81416_6903_1_756 :
    Nat :=
  Nat.add ec81416_6903_1_698 ec81416_6903_1_748

@[reducible] noncomputable def ec81416_6903_1_757 :
    Nat :=
  Nat.add ec81416_6903_1_729 ec81416_6903_1_750

@[reducible] noncomputable def ec81416_6903_1_758 :
    Nat :=
  Nat.add ec81416_6903_1_744 ec81416_6903_1_746

@[reducible] noncomputable def ec81416_6903_1_759 :
    Nat :=
  Nat.add ec81416_6903_1_747 ec81416_6903_1_749

@[reducible] noncomputable def ec81416_6903_1_760 :
    Nat :=
  Nat.add ec81416_6903_1_745 ec81416_6903_1_754

@[reducible] noncomputable def ec81416_6903_1_762 :
    Nat :=
  Nat.add ec81416_6903_1_753 ec81416_6903_1_752

@[reducible] noncomputable def ec81416_6903_1_763 :
    Nat :=
  Nat.add ec81416_6903_1_751 ec81416_6903_1_755

@[reducible] noncomputable def ec81416_6903_1_764 :
    Nat :=
  Nat.add ec81416_6903_1_756 ec81416_6903_1_758

@[reducible] noncomputable def ec81416_6903_1_765 :
    Nat :=
  Nat.add ec81416_6903_1_757 ec81416_6903_1_759

@[reducible] noncomputable def ec81416_6903_1_767 :
    Nat :=
  Nat.add ec81416_6903_1_760 ec81416_6903_1_762

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instT2Space _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice.instTopologicalSpace _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instMulActionAlgEquiv _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.PPlace.instNonempty _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMulActionAlgEquivAboveAlgebraMap _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Arith.instFiniteSubtypePlaceEqOptionPrimesBase _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Menu.instFintypeSubtypeObjMem _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate.Copy.lot_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.rel_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.separates_view _root_.OAI.NumberTheory.Transcendence.Tensor.Layout.supp_view
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# A cold price from a height obstruction

Take as input `TensorHeight.HeightObstruction` from the OAI.NumberTheory.Transcendence library:
on number fields within `ℂ` containing `i`, it supplies a
`Flat.Profile` with a height obstruction for archimedean + dyadic
measurements. Convert it to our price conventions and extract
an archimedean-only obstruction.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Flat PeriodRelations Schanuel

variable (v : _root_.OAI.NumberTheory.Transcendence.Tensor.Flat.Profile)
  {X I : Type}
  [Fintype I]

variable [Finite X]

def flex : FlexPrice Plane (trivAV ℂ) where
  val := fee v
  ultra := trivAV_ultra _
  val_eq_bot := by
    intro X _ L T
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · simp [fee_eq_log _ _ h, h]
  val_tmul := by
    intro X Y _ _ L M T U
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_eq_expBot, expBot_add, exp_fee, exp_fee, exp_fee, v.mul]
  val_smul := by
    intro X _ L c T
    rcases isEmpty_or_nonempty X with hX | hX
    · simp [fee_empty]
    rcases eq_or_ne c 0 with rfl | h
    · simp [fee_zero]
    rw [trivAV_eq_one h, logBot_one, zero_add, ← expBot_eq_expBot, exp_fee, exp_fee]
    refine (v.smul_le ..).antisymm ?_
    simpa [inv_smul_smul₀ h] using v.smul_le L (c • T) c⁻¹
  mono_kernel := by
    intro X Y _ _ L M T U f hf _ h
    rcases isEmpty_or_nonempty X with hX | hX
    · have hU : U = 0 := funext (by simp [h])
      simp [hU, fee_zero]
    rcases isEmpty_or_nonempty Y with hY | hY
    · simp [fee_empty]
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    exact v.mono ((L.res_iff M ..).mpr ⟨f, hf, h⟩)

lemma direct_fee {s : Finset Plane} {L : Layout Plane X} {T : I → X → ℂ}
    (hs : s.Nonempty) (hL : L.supp ⊆ s) (h : Profile.Block s L T) :
    fee v L (∑ i, T i) = soft (v.overhead s) (fun i => fee v L (T i)) := by
  rcases isEmpty_or_nonempty X with hX | hX
  · simp [fee_empty]
  rcases (v.overhead_nn s).lt_or_eq with hw | hw
  · apply scaleBot_injective (inv_ne_zero hw.ne')
    apply expBot_injective
    rw [expBot_soft hw.ne']
    simpa only [exp_scaleBot (inv_pos.mpr hw), exp_fee] using v.direct h hs hL hw
  rw [← hw, soft_zero]
  apply le_antisymm
  · rcases isEmpty_or_nonempty I with hI | hI
    · simp [fee_zero]
    obtain ⟨i, hi⟩ := v.sum hL T
    refine le_trans ?_ (Finset.le_sup (f := fun i => fee v L (T i)) (Finset.mem_univ i))
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    simpa [← hw] using hi
  · -- Restrict to a single summand.
    refine Finset.sup_le fun i _ => ?_
    rw [← expBot_le_expBot, exp_fee, exp_fee]
    have hm := v.mono (h.extract hs hL hL (fun _ : Unit => i)
      (Function.injective_of_subsingleton _) (fun _ => L.res_refl _))
    simpa only [v.mul, v.sh_eq_exp, ← hw, zero_mul, Real.rpow_zero, mul_one] using hm

def cold (ht : v.Tight) (hv : Score.Conic v) : ColdPrice ℂ where
  toFlexPrice := flex v
  width_nonneg s _ := by rw [← ht.overhead]; exact v.overhead_nn s
  width_singleton x := by rw [← ht.overhead, v.overhead_subsingleton (by simp)]
  direct hs hL h := by rw [← ht.overhead]; exact direct_fee _ hs hL h
  hom := by
    intro X _ L T a ha
    change fee v _ T = scaleBot a (fee v L T)
    rcases eq_or_ne T 0 with rfl | h
    · simp [fee_zero]
    · have : Nonempty X := (Function.ne_iff.mp h).nonempty
      -- Homogeneity from Conic (also immediate by scaling back).
      have he : v.log (L.map (a • ·)) T = a * v.log L T := by
        simpa only [id_eq, Layout.map_id] using hv.log_smul L T id ha.le
      rw [fee_eq_log _ _ h, fee_eq_log _ _ h, scaleBot_coe,
        Score.logρ_eq, Score.logρ_eq, he, mul_assoc]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Mirror_MeanWidth
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.Fit.instCoeFunBoundsForallObjForallRealProp _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Widths: discharging `WidthLaw` via TensorRate

Uses the same pair and triple calculation as `TensorRate.Rates.wid_laws`
(`TensorRate.FlatLaw`), here globally.
-/

noncomputable section

open OAI.NumberTheory.Transcendence Tensor Schanuel TensorPrice OAI.NumberTheory.ExtendedRiemannHypothesis.TensorRate
open scoped Classical

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror

def rates [PriceCorrespondence] {K X : Type} [Field K] (p : _root_.OAI.NumberTheory.Transcendence.Schanuel.TensorPrice.Price K X) : Rates K X :=
  ⟨_, PriceCorrespondence.rates p⟩

end OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Low
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Tensor.Diagonal.instFiniteSigned _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_pair _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.center_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.comap_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_empty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copies_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.copy_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.expand_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.has_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_const _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.join_le_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.map_id _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_finset_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_layout_encode _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.separates_map_iff _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_bot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_layout _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_map _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.supp_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low digit propagation

We instantiate the propagation induction twice, verifying

* tag propagation for full signals;
* knowledge propagation for residuals modulo a fixed precision.

At product gates, the complementary walls interplay with momentum
decomposition in the two variants much as for probe depth.
Here decomposition comes from

* the virtual spectral algebra product rule (in particular
  both factors must be in the last spectrum at their momenta);
* infimal convolution for knowledge.

See `Tagged` for how we can use finite geometry also on
the compactification.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor NumberField Propagate Set Filter

variable {K : Type} [Field K] [NumberField K] {E : Type} {V : View Plane E}
  {q : ℕ} {p : Params q}

section Tag

lemma tracks_thin (p : Params q) (U : Cell) :
    Tracks (thin p U) (fun P => ∀ u ∈ U.vertices, P.coord u ≤ ((p.B ^ 4 : ℝ) : EReal)) := by
  apply Tracks.of_stable
  · exact .ball _ (fun _ _ => (Momentum.stableObs_coord _).le _)
  · intro z
    change U.support z ≤ p.B ^ 4 ↔ _
    simp only [U.support_eq, Finset.sup'_le_iff, Momentum.of_coord, EReal.coe_le_coe_iff]

variable {k : Type} [Field k] {m : ℕ} {A : SpectralAlgebra k m} {t : CoreTest K A E}

lemma tagged_wall (p : Params q) (hav : t.Available V) {U : Cell} {x} {i : ℕ}
    (hx : V.center.HoldsOn U x) :
    Tagged A i (test t x) (thin p U)ᶜ := by
  intro P
  by_cases hp : P ∈ A.spec i (test t x)
  · filter_upwards [hav.eventually_support_le (hx.map Prod.snd) hp] with _ h hz
    exact (hz (h.trans (le_trans (by norm_num) (threshold p)))).elim
  · exact .of_forall (fun _ _ => hp)

end Tag

section Peel

/-- If one factor is known at depth one on the needed band, then so is
the product (using walls where necessary). -/
lemma knows_product (p : Params q) [NeZero q] {N : ℕ}
    {A B : Cell} {U S : Set Plane} {x y : E → ZMod (q ^ N)}
    (ha : V.Knows q x A.support)
    (hb : V.Knows q y B.support) (hy : V.Knows q y (S.indicator 1))
    (hgeom : ∀ X Y, X + Y ∈ U → X ∈ thin p A → Y ∈ thin p B → Y ∈ S) :
    V.Knows q (x * y) (U.indicator 1) := by
  refine ha.mul (hy.sup hb) fun X Y => ?_
  refine via_small p (fun _ => threshold p) (A.support_nonneg X)
    (le_max_of_le_right (B.support_nonneg Y)) ?_
  intro hp hX hY
  refine le_add_of_nonneg_of_le (A.support_nonneg X) (le_max_of_le_left ?_)
  rw [indicator_of_mem (hgeom X Y hp hX (max_le_iff.mp hY).2)]
  exact le_rfl

end Peel

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Potential
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Convex potential and probe windows

`potential i` is the target of probe-depth propagation at degree `i`,
as in (t:depth). The target is only on the band (the band of a window
chosen for depth propagation here) where the normalized horizontal
momentum is in a trimmed subinterval of [1,q].

This file sets up the target and proves the numerical properties used
to propagate depth through multiplication, permutations, etc.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

@[reducible] noncomputable def ec62705_1375_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1375_1_28

@[reducible] noncomputable def ec62705_1375_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1375_1_27

@[reducible] noncomputable def ec62705_1375_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1375_1_27

@[reducible] noncomputable def ec62705_1375_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1375_1_22

@[reducible] noncomputable def ec62705_1375_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1375_1_28

@[reducible] noncomputable def ec62705_1375_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1375_1_22

@[reducible] noncomputable def ec62705_1375_1_41 :
    Nat :=
  ec62705_1375_1_33 (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_42 :
    Nat :=
  ec62705_1375_1_36 (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_43 :
    Nat :=
  ec62705_1375_1_38 (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_44 :
    Nat :=
  ec62705_1375_1_34 (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_45 :
    Nat :=
  ec62705_1375_1_30 (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_46 :
    Nat :=
  ec62705_1375_1_35 (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_49 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1375_1_45

@[reducible] noncomputable def ec62705_1375_1_50 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1375_1_41

@[reducible] noncomputable def ec62705_1375_1_51 :
    Nat :=
  ec62705_1375_1_33 ec62705_1375_1_1

@[reducible] noncomputable def ec62705_1375_1_53 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1375_1_43

@[reducible] noncomputable def ec62705_1375_1_54 :
    Nat :=
  Nat.mul (nat_lit 2) ec62705_1375_1_44

@[reducible] noncomputable def ec62705_1375_1_55 :
    Nat :=
  ec62705_1375_1_35 ec62705_1375_1_2

@[reducible] noncomputable def ec62705_1375_1_56 :
    Nat :=
  Nat.mul (nat_lit 10000) ec62705_1375_1_42

@[reducible] noncomputable def ec62705_1375_1_57 :
    Nat :=
  ec62705_1375_1_30 ec62705_1375_1_7

@[reducible] noncomputable def ec62705_1375_1_58 :
    Nat :=
  ec62705_1375_1_38 ec62705_1375_1_2

@[reducible] noncomputable def ec62705_1375_1_59 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1375_1_58

@[reducible] noncomputable def ec62705_1375_1_65 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec62705_1375_1_50

@[reducible] noncomputable def ec62705_1375_1_66 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec62705_1375_1_49

@[reducible] noncomputable def ec62705_1375_1_77 :
    Nat :=
  Nat.add ec62705_1375_1_54 ec62705_1375_1_51

@[reducible] noncomputable def ec62705_1375_1_78 :
    Nat :=
  Nat.add ec62705_1375_1_56 ec62705_1375_1_57

@[reducible] noncomputable def ec62705_1375_1_80 :
    Nat :=
  Nat.add ec62705_1375_1_55 ec62705_1375_1_53

@[reducible] noncomputable def ec62705_1375_1_106 :
    Nat :=
  Nat.add ec62705_1375_1_59 ec62705_1375_1_80

@[reducible] noncomputable def ec62705_1375_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_1375_1_117

@[reducible] noncomputable def ec62705_1375_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_1375_1_117

@[reducible] noncomputable def ec62705_1375_1_124 :
    Nat :=
  ec62705_1375_1_123 (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_125 :
    Nat :=
  ec62705_1375_1_120 (nat_lit 1)

@[reducible] noncomputable def ec62705_1375_1_127 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_4

@[reducible] noncomputable def ec62705_1375_1_128 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_1375_1_124

@[reducible] noncomputable def ec62705_1375_1_129 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_4

@[reducible] noncomputable def ec62705_1375_1_130 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_21

@[reducible] noncomputable def ec62705_1375_1_131 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_21

@[reducible] noncomputable def ec62705_1375_1_132 :
    Nat :=
  ec62705_1375_1_3 ec62705_1375_1_128

@[reducible] noncomputable def ec62705_1375_1_133 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_40

@[reducible] noncomputable def ec62705_1375_1_134 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_40

@[reducible] noncomputable def ec62705_1375_1_136 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_52

@[reducible] noncomputable def ec62705_1375_1_137 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_52

@[reducible] noncomputable def ec62705_1375_1_140 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_62

@[reducible] noncomputable def ec62705_1375_1_141 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_62

@[reducible] noncomputable def ec62705_1375_1_142 :
    Nat :=
  Nat.mul (nat_lit 594) ec62705_1375_1_136

@[reducible] noncomputable def ec62705_1375_1_144 :
    Nat :=
  Nat.mul (nat_lit 2) ec62705_1375_1_140

@[reducible] noncomputable def ec62705_1375_1_145 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_67

@[reducible] noncomputable def ec62705_1375_1_146 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_67

@[reducible] noncomputable def ec62705_1375_1_147 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1375_1_141

@[reducible] noncomputable def ec62705_1375_1_149 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_71

@[reducible] noncomputable def ec62705_1375_1_150 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_71

@[reducible] noncomputable def ec62705_1375_1_151 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_72

@[reducible] noncomputable def ec62705_1375_1_156 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_72

@[reducible] noncomputable def ec62705_1375_1_157 :
    Nat :=
  Nat.mul (nat_lit 256) ec62705_1375_1_150

@[reducible] noncomputable def ec62705_1375_1_158 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_1375_1_149

@[reducible] noncomputable def ec62705_1375_1_159 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_74

@[reducible] noncomputable def ec62705_1375_1_160 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_74

@[reducible] noncomputable def ec62705_1375_1_161 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_85

@[reducible] noncomputable def ec62705_1375_1_162 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_85

@[reducible] noncomputable def ec62705_1375_1_163 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_94

@[reducible] noncomputable def ec62705_1375_1_164 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_94

@[reducible] noncomputable def ec62705_1375_1_165 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_99

@[reducible] noncomputable def ec62705_1375_1_166 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_99

@[reducible] noncomputable def ec62705_1375_1_167 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_101

@[reducible] noncomputable def ec62705_1375_1_168 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_101

@[reducible] noncomputable def ec62705_1375_1_169 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_102

@[reducible] noncomputable def ec62705_1375_1_170 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_102

@[reducible] noncomputable def ec62705_1375_1_171 :
    Nat :=
  Nat.mul (nat_lit 8) ec62705_1375_1_170

@[reducible] noncomputable def ec62705_1375_1_172 :
    Nat :=
  Nat.mul (nat_lit 2) ec62705_1375_1_169

@[reducible] noncomputable def ec62705_1375_1_173 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_105

@[reducible] noncomputable def ec62705_1375_1_174 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_105

@[reducible] noncomputable def ec62705_1375_1_176 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_108

@[reducible] noncomputable def ec62705_1375_1_177 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_108

@[reducible] noncomputable def ec62705_1375_1_179 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_110

@[reducible] noncomputable def ec62705_1375_1_180 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_110

@[reducible] noncomputable def ec62705_1375_1_181 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_114

@[reducible] noncomputable def ec62705_1375_1_182 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_114

@[reducible] noncomputable def ec62705_1375_1_183 :
    Nat :=
  ec62705_1375_1_120 ec62705_1375_1_116

@[reducible] noncomputable def ec62705_1375_1_184 :
    Nat :=
  ec62705_1375_1_123 ec62705_1375_1_116

@[reducible] noncomputable def ec62705_1375_1_193 :
    Nat :=
  Nat.add ec62705_1375_1_125 ec62705_1375_1_137

@[reducible] noncomputable def ec62705_1375_1_194 :
    Nat :=
  Nat.add ec62705_1375_1_133 ec62705_1375_1_131

@[reducible] noncomputable def ec62705_1375_1_195 :
    Nat :=
  ec62705_1375_1_3 ec62705_1375_1_193

@[reducible] noncomputable def ec62705_1375_1_196 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_194

@[reducible] noncomputable def ec62705_1375_1_197 :
    Nat :=
  Nat.add ec62705_1375_1_134 ec62705_1375_1_144

@[reducible] noncomputable def ec62705_1375_1_198 :
    Nat :=
  Nat.add ec62705_1375_1_136 ec62705_1375_1_140

@[reducible] noncomputable def ec62705_1375_1_199 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1023)) ec62705_1375_1_198

@[reducible] noncomputable def ec62705_1375_1_200 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec62705_1375_1_197

@[reducible] noncomputable def ec62705_1375_1_201 :
    Nat :=
  Nat.add ec62705_1375_1_147 ec62705_1375_1_145

@[reducible] noncomputable def ec62705_1375_1_203 :
    Nat :=
  Nat.add ec62705_1375_1_142 ec62705_1375_1_157

@[reducible] noncomputable def ec62705_1375_1_204 :
    Nat :=
  Nat.add ec62705_1375_1_163 ec62705_1375_1_130

@[reducible] noncomputable def ec62705_1375_1_205 :
    Nat :=
  Nat.add ec62705_1375_1_158 ec62705_1375_1_146

@[reducible] noncomputable def ec62705_1375_1_206 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec62705_1375_1_203

@[reducible] noncomputable def ec62705_1375_1_208 :
    Nat :=
  ec62705_1375_1_9 ec62705_1375_1_205

@[reducible] noncomputable def ec62705_1375_1_209 :
    Nat :=
  Nat.add ec62705_1375_1_127 ec62705_1375_1_174

@[reducible] noncomputable def ec62705_1375_1_210 :
    Nat :=
  ec62705_1375_1_9 ec62705_1375_1_209

@[reducible] noncomputable def ec62705_1375_1_212 :
    Nat :=
  Nat.add ec62705_1375_1_177 ec62705_1375_1_133

@[reducible] noncomputable def ec62705_1375_1_213 :
    Nat :=
  Nat.add ec62705_1375_1_160 ec62705_1375_1_162

@[reducible] noncomputable def ec62705_1375_1_215 :
    Nat :=
  Nat.add ec62705_1375_1_166 ec62705_1375_1_164

@[reducible] noncomputable def ec62705_1375_1_216 :
    Nat :=
  Nat.add ec62705_1375_1_161 ec62705_1375_1_167

@[reducible] noncomputable def ec62705_1375_1_217 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_216

@[reducible] noncomputable def ec62705_1375_1_218 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_215

@[reducible] noncomputable def ec62705_1375_1_219 :
    Nat :=
  Nat.add ec62705_1375_1_159 ec62705_1375_1_179

@[reducible] noncomputable def ec62705_1375_1_220 :
    Nat :=
  Nat.add ec62705_1375_1_181 ec62705_1375_1_151

@[reducible] noncomputable def ec62705_1375_1_221 :
    Nat :=
  Nat.add ec62705_1375_1_165 ec62705_1375_1_172

@[reducible] noncomputable def ec62705_1375_1_222 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_219

@[reducible] noncomputable def ec62705_1375_1_223 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_220

@[reducible] noncomputable def ec62705_1375_1_224 :
    Nat :=
  Nat.add ec62705_1375_1_171 ec62705_1375_1_168

@[reducible] noncomputable def ec62705_1375_1_225 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_221

@[reducible] noncomputable def ec62705_1375_1_226 :
    Nat :=
  Nat.add ec62705_1375_1_173 ec62705_1375_1_169

@[reducible] noncomputable def ec62705_1375_1_227 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_224

@[reducible] noncomputable def ec62705_1375_1_228 :
    Nat :=
  Nat.add ec62705_1375_1_176 ec62705_1375_1_169

@[reducible] noncomputable def ec62705_1375_1_229 :
    Nat :=
  ec62705_1375_1_9 ec62705_1375_1_226

@[reducible] noncomputable def ec62705_1375_1_230 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_228

@[reducible] noncomputable def ec62705_1375_1_231 :
    Nat :=
  Nat.add ec62705_1375_1_201 ec62705_1375_1_129

@[reducible] noncomputable def ec62705_1375_1_232 :
    Nat :=
  Nat.add ec62705_1375_1_180 ec62705_1375_1_184

@[reducible] noncomputable def ec62705_1375_1_233 :
    Nat :=
  ec62705_1375_1_9 ec62705_1375_1_231

@[reducible] noncomputable def ec62705_1375_1_234 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_232

@[reducible] noncomputable def ec62705_1375_1_236 :
    Nat :=
  Nat.add ec62705_1375_1_156 ec62705_1375_1_213

@[reducible] noncomputable def ec62705_1375_1_238 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_236

@[reducible] noncomputable def ec62705_1375_1_239 :
    Nat :=
  Nat.add ec62705_1375_1_204 ec62705_1375_1_182

@[reducible] noncomputable def ec62705_1375_1_240 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_239

@[reducible] noncomputable def ec62705_1375_1_241 :
    Nat :=
  Nat.add ec62705_1375_1_230 ec62705_1375_1_132

@[reducible] noncomputable def ec62705_1375_1_242 :
    Nat :=
  Nat.add ec62705_1375_1_183 ec62705_1375_1_212

@[reducible] noncomputable def ec62705_1375_1_243 :
    Nat :=
  Nat.add ec62705_1375_1_196 ec62705_1375_1_200

@[reducible] noncomputable def ec62705_1375_1_244 :
    Nat :=
  ec62705_1375_1_11 ec62705_1375_1_242

@[reducible] noncomputable def ec62705_1375_1_246 :
    Nat :=
  Nat.add ec62705_1375_1_208 ec62705_1375_1_206

@[reducible] noncomputable def ec62705_1375_1_250 :
    Nat :=
  Nat.add ec62705_1375_1_217 ec62705_1375_1_225

@[reducible] noncomputable def ec62705_1375_1_251 :
    Nat :=
  Nat.add ec62705_1375_1_210 ec62705_1375_1_233

@[reducible] noncomputable def ec62705_1375_1_252 :
    Nat :=
  Nat.add ec62705_1375_1_222 ec62705_1375_1_223

@[reducible] noncomputable def ec62705_1375_1_253 :
    Nat :=
  Nat.add ec62705_1375_1_234 ec62705_1375_1_218

@[reducible] noncomputable def ec62705_1375_1_255 :
    Nat :=
  Nat.add ec62705_1375_1_199 ec62705_1375_1_246

@[reducible] noncomputable def ec62705_1375_1_257 :
    Nat :=
  Nat.add ec62705_1375_1_195 ec62705_1375_1_253

@[reducible] noncomputable def ec62705_1375_1_258 :
    Nat :=
  Nat.add ec62705_1375_1_244 ec62705_1375_1_240

@[reducible] noncomputable def ec62705_1375_1_261 :
    Nat :=
  Nat.add ec62705_1375_1_227 ec62705_1375_1_251

@[reducible] noncomputable def ec62705_1375_1_263 :
    Nat :=
  Nat.add ec62705_1375_1_238 ec62705_1375_1_252

@[reducible] noncomputable def ec62705_1375_1_265 :
    Nat :=
  Nat.add ec62705_1375_1_243 ec62705_1375_1_255

@[reducible] noncomputable def ec62705_1375_1_266 :
    Nat :=
  Nat.add ec62705_1375_1_229 ec62705_1375_1_258

@[reducible] noncomputable def ec62705_1375_1_268 :
    Nat :=
  Nat.add ec62705_1375_1_241 ec62705_1375_1_257

@[reducible] noncomputable def ec62705_1375_1_270 :
    Nat :=
  Nat.add ec62705_1375_1_250 ec62705_1375_1_261

@[reducible] noncomputable def ec62705_1375_1_289 :
    Nat :=
  Nat.add ec62705_1375_1_266 ec62705_1375_1_263

@[reducible] noncomputable def ec62705_1375_1_292 :
    Nat :=
  Nat.add ec62705_1375_1_268 ec62705_1375_1_270

@[reducible] noncomputable def ec62705_1375_1_294 :
    Nat :=
  Nat.add ec62705_1375_1_265 ec62705_1375_1_289

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Localize
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Localize a high seed's first factors

Re-split each distinct shared first factor, separately in each lane.
For estimates we can simply fix a sufficiently large, polynomial, fan
parameter; the width after this step only has to be polylog in multiplicity
(note we don't change the observable, whose width must remain polylog
in **precision**).
-/

noncomputable section

/-!
## Fan for re-splitting a seed's first packet

Its middle bin isolates the open sector containing the original angle.
This serves the same purpose as the fan in "Localizing the bits" (line 8317);
the two sector cuts suffice since we also cut first along the vertical.
-/

/-!
## Separating anchor and output

Purely planar obstruction to a contribution from the discard pieces when re-splitting a
seed's bit packet, as in the argument immediately after (a:bitanchor). We measure separation
by a multiple of the linear functional `Iy.lo * s - r`, avoiding slope division in the
addition step.
-/

/-!
## Re-splitting preserves the seed's geometric payload

The localized first factor uses only the middle piece. This is safe because the product
of any discarded piece with the anchor has spectrum missing all endpoints, by separation
(`pass_mul_y`). Cf. (a:bitanchor).
-/

/-!
## Precision for re-splitting

Numerical bounds used to strengthen a high seed's wall.
-/
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

open Filter

@[reducible] noncomputable def ec57982_10032_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388616) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635129348) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829630672900) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) ec57982_10032_1_29

@[reducible] noncomputable def ec57982_10032_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829630672900) ec57982_10032_1_66

@[reducible] noncomputable def ec57982_10032_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_40

@[reducible] noncomputable def ec57982_10032_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_32

@[reducible] noncomputable def ec57982_10032_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_60

@[reducible] noncomputable def ec57982_10032_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_9

@[reducible] noncomputable def ec57982_10032_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec57982_10032_1_58

@[reducible] noncomputable def ec57982_10032_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) ec57982_10032_1_4

@[reducible] noncomputable def ec57982_10032_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_14

@[reducible] noncomputable def ec57982_10032_1_119 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec57982_10032_1_41

@[reducible] noncomputable def ec57982_10032_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec57982_10032_1_34

@[reducible] noncomputable def ec57982_10032_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) ec57982_10032_1_15

@[reducible] noncomputable def ec57982_10032_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388616) ec57982_10032_1_28

@[reducible] noncomputable def ec57982_10032_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) ec57982_10032_1_54

@[reducible] noncomputable def ec57982_10032_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec57982_10032_1_69

@[reducible] noncomputable def ec57982_10032_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635129348) ec57982_10032_1_51

@[reducible] noncomputable def ec57982_10032_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_124

@[reducible] noncomputable def ec57982_10032_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_98

@[reducible] noncomputable def ec57982_10032_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_86

@[reducible] noncomputable def ec57982_10032_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_98

@[reducible] noncomputable def ec57982_10032_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_131

@[reducible] noncomputable def ec57982_10032_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_131

@[reducible] noncomputable def ec57982_10032_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_90

@[reducible] noncomputable def ec57982_10032_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_114

@[reducible] noncomputable def ec57982_10032_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_86

@[reducible] noncomputable def ec57982_10032_1_160 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_124

@[reducible] noncomputable def ec57982_10032_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_90

@[reducible] noncomputable def ec57982_10032_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_114

@[reducible] noncomputable def ec57982_10032_1_166 :
    Nat :=
  ec57982_10032_1_148 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_167 :
    Nat :=
  ec57982_10032_1_155 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_169 :
    Nat :=
  ec57982_10032_1_164 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec57982_10032_1_112

@[reducible] noncomputable def ec57982_10032_1_171 :
    Nat :=
  ec57982_10032_1_160 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_172 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) ec57982_10032_1_129

@[reducible] noncomputable def ec57982_10032_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388616) ec57982_10032_1_127

@[reducible] noncomputable def ec57982_10032_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635129348) ec57982_10032_1_133

@[reducible] noncomputable def ec57982_10032_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_93

@[reducible] noncomputable def ec57982_10032_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_96

@[reducible] noncomputable def ec57982_10032_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) ec57982_10032_1_123

@[reducible] noncomputable def ec57982_10032_1_182 :
    Nat :=
  ec57982_10032_1_149 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_88

@[reducible] noncomputable def ec57982_10032_1_202 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec57982_10032_1_122

@[reducible] noncomputable def ec57982_10032_1_206 :
    Nat :=
  ec57982_10032_1_154 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_207 :
    Nat :=
  ec57982_10032_1_158 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_211 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_102

@[reducible] noncomputable def ec57982_10032_1_217 :
    Nat :=
  ec57982_10032_1_140 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_218 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) ec57982_10032_1_81

@[reducible] noncomputable def ec57982_10032_1_219 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) ec57982_10032_1_111

@[reducible] noncomputable def ec57982_10032_1_220 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec57982_10032_1_119

@[reducible] noncomputable def ec57982_10032_1_225 :
    Nat :=
  ec57982_10032_1_144 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) ec57982_10032_1_115

@[reducible] noncomputable def ec57982_10032_1_232 :
    Nat :=
  ec57982_10032_1_150 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_234 :
    Nat :=
  ec57982_10032_1_156 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_235 :
    Nat :=
  ec57982_10032_1_162 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_236 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_116

@[reducible] noncomputable def ec57982_10032_1_246 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_174

@[reducible] noncomputable def ec57982_10032_1_248 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_238

@[reducible] noncomputable def ec57982_10032_1_249 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_220

@[reducible] noncomputable def ec57982_10032_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_230

@[reducible] noncomputable def ec57982_10032_1_253 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_176

@[reducible] noncomputable def ec57982_10032_1_259 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_221

@[reducible] noncomputable def ec57982_10032_1_262 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_202

@[reducible] noncomputable def ec57982_10032_1_263 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_230

@[reducible] noncomputable def ec57982_10032_1_265 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_173

@[reducible] noncomputable def ec57982_10032_1_266 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_170

@[reducible] noncomputable def ec57982_10032_1_267 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_223

@[reducible] noncomputable def ec57982_10032_1_268 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_221

@[reducible] noncomputable def ec57982_10032_1_269 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_237

@[reducible] noncomputable def ec57982_10032_1_271 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_173

@[reducible] noncomputable def ec57982_10032_1_273 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_223

@[reducible] noncomputable def ec57982_10032_1_276 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_238

@[reducible] noncomputable def ec57982_10032_1_277 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_174

@[reducible] noncomputable def ec57982_10032_1_280 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_220

@[reducible] noncomputable def ec57982_10032_1_285 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_202

@[reducible] noncomputable def ec57982_10032_1_286 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_176

@[reducible] noncomputable def ec57982_10032_1_292 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_170

@[reducible] noncomputable def ec57982_10032_1_294 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_237

@[reducible] noncomputable def ec57982_10032_1_297 :
    Nat :=
  ec57982_10032_1_278 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_298 :
    Nat :=
  ec57982_10032_1_273 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_299 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_182

@[reducible] noncomputable def ec57982_10032_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) ec57982_10032_1_181

@[reducible] noncomputable def ec57982_10032_1_301 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) ec57982_10032_1_231

@[reducible] noncomputable def ec57982_10032_1_302 :
    Nat :=
  ec57982_10032_1_144 ec57982_10032_1_8

@[reducible] noncomputable def ec57982_10032_1_303 :
    Nat :=
  ec57982_10032_1_154 ec57982_10032_1_69

@[reducible] noncomputable def ec57982_10032_1_307 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_166

@[reducible] noncomputable def ec57982_10032_1_310 :
    Nat :=
  ec57982_10032_1_250 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_311 :
    Nat :=
  Nat.mul (nat_lit 60) ec57982_10032_1_167

@[reducible] noncomputable def ec57982_10032_1_312 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_234

@[reducible] noncomputable def ec57982_10032_1_314 :
    Nat :=
  Nat.mul (nat_lit 88) ec57982_10032_1_171

@[reducible] noncomputable def ec57982_10032_1_315 :
    Nat :=
  ec57982_10032_1_140 ec57982_10032_1_18

@[reducible] noncomputable def ec57982_10032_1_317 :
    Nat :=
  ec57982_10032_1_263 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_318 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_211

@[reducible] noncomputable def ec57982_10032_1_322 :
    Nat :=
  ec57982_10032_1_268 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_324 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_179

@[reducible] noncomputable def ec57982_10032_1_325 :
    Nat :=
  ec57982_10032_1_267 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_326 :
    Nat :=
  ec57982_10032_1_259 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_328 :
    Nat :=
  Nat.mul (nat_lit 94446609070457407668224) ec57982_10032_1_207

@[reducible] noncomputable def ec57982_10032_1_329 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) ec57982_10032_1_219

@[reducible] noncomputable def ec57982_10032_1_330 :
    Nat :=
  Nat.mul (nat_lit 70) ec57982_10032_1_206

@[reducible] noncomputable def ec57982_10032_1_331 :
    Nat :=
  ec57982_10032_1_150 ec57982_10032_1_69

@[reducible] noncomputable def ec57982_10032_1_333 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_235

@[reducible] noncomputable def ec57982_10032_1_337 :
    Nat :=
  ec57982_10032_1_276 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_338 :
    Nat :=
  ec57982_10032_1_269 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_339 :
    Nat :=
  ec57982_10032_1_281 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_342 :
    Nat :=
  ec57982_10032_1_249 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_343 :
    Nat :=
  ec57982_10032_1_280 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_347 :
    Nat :=
  ec57982_10032_1_271 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_357 :
    Nat :=
  ec57982_10032_1_292 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_359 :
    Nat :=
  ec57982_10032_1_295 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_360 :
    Nat :=
  ec57982_10032_1_265 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_361 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_177

@[reducible] noncomputable def ec57982_10032_1_362 :
    Nat :=
  ec57982_10032_1_294 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_364 :
    Nat :=
  ec57982_10032_1_248 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_365 :
    Nat :=
  ec57982_10032_1_286 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_367 :
    Nat :=
  ec57982_10032_1_149 ec57982_10032_1_8

@[reducible] noncomputable def ec57982_10032_1_368 :
    Nat :=
  ec57982_10032_1_164 ec57982_10032_1_47

@[reducible] noncomputable def ec57982_10032_1_370 :
    Nat :=
  ec57982_10032_1_148 ec57982_10032_1_66

@[reducible] noncomputable def ec57982_10032_1_375 :
    Nat :=
  ec57982_10032_1_262 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_376 :
    Nat :=
  ec57982_10032_1_285 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_380 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) ec57982_10032_1_218

@[reducible] noncomputable def ec57982_10032_1_382 :
    Nat :=
  ec57982_10032_1_155 ec57982_10032_1_23

@[reducible] noncomputable def ec57982_10032_1_384 :
    Nat :=
  ec57982_10032_1_253 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_386 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_184

@[reducible] noncomputable def ec57982_10032_1_388 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_236

@[reducible] noncomputable def ec57982_10032_1_391 :
    Nat :=
  ec57982_10032_1_266 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_392 :
    Nat :=
  ec57982_10032_1_162 ec57982_10032_1_23

@[reducible] noncomputable def ec57982_10032_1_393 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_217

@[reducible] noncomputable def ec57982_10032_1_395 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_225

@[reducible] noncomputable def ec57982_10032_1_396 :
    Nat :=
  ec57982_10032_1_277 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_397 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) ec57982_10032_1_172

@[reducible] noncomputable def ec57982_10032_1_398 :
    Nat :=
  ec57982_10032_1_156 ec57982_10032_1_47

@[reducible] noncomputable def ec57982_10032_1_399 :
    Nat :=
  ec57982_10032_1_246 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_401 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_169

@[reducible] noncomputable def ec57982_10032_1_402 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_335

@[reducible] noncomputable def ec57982_10032_1_403 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_300

@[reducible] noncomputable def ec57982_10032_1_404 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_329

@[reducible] noncomputable def ec57982_10032_1_406 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_380

@[reducible] noncomputable def ec57982_10032_1_407 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_397

@[reducible] noncomputable def ec57982_10032_1_409 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_329

@[reducible] noncomputable def ec57982_10032_1_410 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_397

@[reducible] noncomputable def ec57982_10032_1_411 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_380

@[reducible] noncomputable def ec57982_10032_1_414 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_301

@[reducible] noncomputable def ec57982_10032_1_415 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_300

@[reducible] noncomputable def ec57982_10032_1_417 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_335

@[reducible] noncomputable def ec57982_10032_1_418 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_301

@[reducible] noncomputable def ec57982_10032_1_421 :
    Nat :=
  Nat.mul (nat_lit 69) ec57982_10032_1_375

@[reducible] noncomputable def ec57982_10032_1_425 :
    Nat :=
  ec57982_10032_1_262 ec57982_10032_1_34

@[reducible] noncomputable def ec57982_10032_1_429 :
    Nat :=
  ec57982_10032_1_266 ec57982_10032_1_58

@[reducible] noncomputable def ec57982_10032_1_430 :
    Nat :=
  ec57982_10032_1_273 ec57982_10032_1_22

@[reducible] noncomputable def ec57982_10032_1_431 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_396

@[reducible] noncomputable def ec57982_10032_1_432 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_343

@[reducible] noncomputable def ec57982_10032_1_435 :
    Nat :=
  ec57982_10032_1_269 ec57982_10032_1_19

@[reducible] noncomputable def ec57982_10032_1_437 :
    Nat :=
  Nat.mul (nat_lit 69) ec57982_10032_1_391

@[reducible] noncomputable def ec57982_10032_1_438 :
    Nat :=
  ec57982_10032_1_402 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_440 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec57982_10032_1_364

@[reducible] noncomputable def ec57982_10032_1_441 :
    Nat :=
  Nat.mul (nat_lit 9007130534215680) ec57982_10032_1_322

@[reducible] noncomputable def ec57982_10032_1_442 :
    Nat :=
  ec57982_10032_1_271 ec57982_10032_1_37

@[reducible] noncomputable def ec57982_10032_1_445 :
    Nat :=
  ec57982_10032_1_405 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_447 :
    Nat :=
  Nat.mul (nat_lit 137437904896) ec57982_10032_1_298

@[reducible] noncomputable def ec57982_10032_1_448 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_318

@[reducible] noncomputable def ec57982_10032_1_449 :
    Nat :=
  ec57982_10032_1_246 ec57982_10032_1_28

@[reducible] noncomputable def ec57982_10032_1_451 :
    Nat :=
  ec57982_10032_1_294 ec57982_10032_1_19

@[reducible] noncomputable def ec57982_10032_1_457 :
    Nat :=
  ec57982_10032_1_265 ec57982_10032_1_37

@[reducible] noncomputable def ec57982_10032_1_459 :
    Nat :=
  ec57982_10032_1_249 ec57982_10032_1_41

@[reducible] noncomputable def ec57982_10032_1_460 :
    Nat :=
  ec57982_10032_1_250 ec57982_10032_1_26

@[reducible] noncomputable def ec57982_10032_1_462 :
    Nat :=
  ec57982_10032_1_417 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_463 :
    Nat :=
  ec57982_10032_1_413 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_464 :
    Nat :=
  ec57982_10032_1_268 ec57982_10032_1_25

@[reducible] noncomputable def ec57982_10032_1_465 :
    Nat :=
  ec57982_10032_1_406 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_468 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec57982_10032_1_310

@[reducible] noncomputable def ec57982_10032_1_471 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_338

@[reducible] noncomputable def ec57982_10032_1_473 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_361

@[reducible] noncomputable def ec57982_10032_1_474 :
    Nat :=
  ec57982_10032_1_414 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_475 :
    Nat :=
  Nat.mul (nat_lit 900713053421568000) ec57982_10032_1_326

@[reducible] noncomputable def ec57982_10032_1_476 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_317

@[reducible] noncomputable def ec57982_10032_1_477 :
    Nat :=
  ec57982_10032_1_410 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_479 :
    Nat :=
  ec57982_10032_1_404 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_482 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_386

@[reducible] noncomputable def ec57982_10032_1_484 :
    Nat :=
  ec57982_10032_1_409 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_486 :
    Nat :=
  ec57982_10032_1_248 ec57982_10032_1_43

@[reducible] noncomputable def ec57982_10032_1_487 :
    Nat :=
  Nat.mul (nat_lit 540427832052940800) ec57982_10032_1_360

@[reducible] noncomputable def ec57982_10032_1_492 :
    Nat :=
  ec57982_10032_1_253 ec57982_10032_1_51

@[reducible] noncomputable def ec57982_10032_1_495 :
    Nat :=
  ec57982_10032_1_280 ec57982_10032_1_41

@[reducible] noncomputable def ec57982_10032_1_496 :
    Nat :=
  ec57982_10032_1_418 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_499 :
    Nat :=
  ec57982_10032_1_285 ec57982_10032_1_34

@[reducible] noncomputable def ec57982_10032_1_503 :
    Nat :=
  ec57982_10032_1_411 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_504 :
    Nat :=
  ec57982_10032_1_278 ec57982_10032_1_63

@[reducible] noncomputable def ec57982_10032_1_507 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_325

@[reducible] noncomputable def ec57982_10032_1_508 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_384

@[reducible] noncomputable def ec57982_10032_1_509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_324

@[reducible] noncomputable def ec57982_10032_1_510 :
    Nat :=
  Nat.mul (nat_lit 1441140885474508800) ec57982_10032_1_365

@[reducible] noncomputable def ec57982_10032_1_512 :
    Nat :=
  ec57982_10032_1_407 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_513 :
    Nat :=
  ec57982_10032_1_259 ec57982_10032_1_25

@[reducible] noncomputable def ec57982_10032_1_514 :
    Nat :=
  ec57982_10032_1_415 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_515 :
    Nat :=
  Nat.mul (nat_lit 9007130534215680) ec57982_10032_1_347

@[reducible] noncomputable def ec57982_10032_1_516 :
    Nat :=
  ec57982_10032_1_277 ec57982_10032_1_28

@[reducible] noncomputable def ec57982_10032_1_518 :
    Nat :=
  Nat.mul (nat_lit 60) ec57982_10032_1_382

@[reducible] noncomputable def ec57982_10032_1_521 :
    Nat :=
  ec57982_10032_1_267 ec57982_10032_1_22

@[reducible] noncomputable def ec57982_10032_1_522 :
    Nat :=
  Nat.mul (nat_lit 20493) ec57982_10032_1_359

@[reducible] noncomputable def ec57982_10032_1_523 :
    Nat :=
  ec57982_10032_1_292 ec57982_10032_1_58

@[reducible] noncomputable def ec57982_10032_1_524 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_388

@[reducible] noncomputable def ec57982_10032_1_525 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_331

@[reducible] noncomputable def ec57982_10032_1_527 :
    Nat :=
  ec57982_10032_1_263 ec57982_10032_1_26

@[reducible] noncomputable def ec57982_10032_1_528 :
    Nat :=
  Nat.mul (nat_lit 137437904896) ec57982_10032_1_317

@[reducible] noncomputable def ec57982_10032_1_530 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec57982_10032_1_399

@[reducible] noncomputable def ec57982_10032_1_531 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_10032_1_337

@[reducible] noncomputable def ec57982_10032_1_532 :
    Nat :=
  ec57982_10032_1_276 ec57982_10032_1_43

@[reducible] noncomputable def ec57982_10032_1_533 :
    Nat :=
  Nat.mul (nat_lit 9007130534215680) ec57982_10032_1_325

@[reducible] noncomputable def ec57982_10032_1_534 :
    Nat :=
  ec57982_10032_1_403 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_535 :
    Nat :=
  Nat.mul (nat_lit 15) ec57982_10032_1_315

@[reducible] noncomputable def ec57982_10032_1_538 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_392

@[reducible] noncomputable def ec57982_10032_1_541 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 87)) ec57982_10032_1_393

@[reducible] noncomputable def ec57982_10032_1_542 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_333

@[reducible] noncomputable def ec57982_10032_1_543 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1048574)) ec57982_10032_1_401

@[reducible] noncomputable def ec57982_10032_1_544 :
    Nat :=
  ec57982_10032_1_13 ec57982_10032_1_307

@[reducible] noncomputable def ec57982_10032_1_545 :
    Nat :=
  ec57982_10032_1_2 ec57982_10032_1_401

@[reducible] noncomputable def ec57982_10032_1_547 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_395

@[reducible] noncomputable def ec57982_10032_1_548 :
    Nat → Nat :=
  Nat.add ec57982_10032_1_451

@[reducible] noncomputable def ec57982_10032_1_550 :
    Nat :=
  ec57982_10032_1_402 ec57982_10032_1_12

@[reducible] noncomputable def ec57982_10032_1_551 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_463

@[reducible] noncomputable def ec57982_10032_1_554 :
    Nat :=
  Nat.mul (nat_lit 540427832052940800) ec57982_10032_1_534

@[reducible] noncomputable def ec57982_10032_1_555 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_435

@[reducible] noncomputable def ec57982_10032_1_556 :
    Nat :=
  ec57982_10032_1_413 ec57982_10032_1_62

@[reducible] noncomputable def ec57982_10032_1_557 :
    Nat :=
  ec57982_10032_1_249 ec57982_10032_1_119

@[reducible] noncomputable def ec57982_10032_1_558 :
    Nat :=
  ec57982_10032_1_418 ec57982_10032_1_4

@[reducible] noncomputable def ec57982_10032_1_559 :
    Nat :=
  ec57982_10032_1_266 ec57982_10032_1_112

@[reducible] noncomputable def ec57982_10032_1_560 :
    Nat :=
  ec57982_10032_1_253 ec57982_10032_1_133

@[reducible] noncomputable def ec57982_10032_1_561 :
    Nat :=
  ec57982_10032_1_409 ec57982_10032_1_53

@[reducible] noncomputable def ec57982_10032_1_562 :
    Nat :=
  Nat.mul (nat_lit 9007130534215680) ec57982_10032_1_462

@[reducible] noncomputable def ec57982_10032_1_563 :
    Nat :=
  ec57982_10032_1_267 ec57982_10032_1_85

@[reducible] noncomputable def ec57982_10032_1_565 :
    Nat :=
  Nat.mul (nat_lit 69) ec57982_10032_1_484

@[reducible] noncomputable def ec57982_10032_1_566 :
    Nat :=
  ec57982_10032_1_268 ec57982_10032_1_139

@[reducible] noncomputable def ec57982_10032_1_567 :
    Nat :=
  Nat.mul (nat_lit 12800) ec57982_10032_1_504

@[reducible] noncomputable def ec57982_10032_1_568 :
    Nat :=
  ec57982_10032_1_265 ec57982_10032_1_108

@[reducible] noncomputable def ec57982_10032_1_569 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_523

@[reducible] noncomputable def ec57982_10032_1_570 :
    Nat :=
  Nat.mul (nat_lit 60) ec57982_10032_1_442

@[reducible] noncomputable def ec57982_10032_1_571 :
    Nat :=
  Nat.mul (nat_lit 7) ec57982_10032_1_463

@[reducible] noncomputable def ec57982_10032_1_572 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_482

@[reducible] noncomputable def ec57982_10032_1_573 :
    Nat :=
  ec57982_10032_1_250 ec57982_10032_1_106

@[reducible] noncomputable def ec57982_10032_1_574 :
    Nat :=
  Nat.mul (nat_lit 9609216) ec57982_10032_1_496

@[reducible] noncomputable def ec57982_10032_1_576 :
    Nat :=
  Nat.mul (nat_lit 20493) ec57982_10032_1_484

@[reducible] noncomputable def ec57982_10032_1_577 :
    Nat :=
  ec57982_10032_1_269 ec57982_10032_1_110

@[reducible] noncomputable def ec57982_10032_1_578 :
    Nat :=
  ec57982_10032_1_411 ec57982_10032_1_29

@[reducible] noncomputable def ec57982_10032_1_579 :
    Nat :=
  ec57982_10032_1_404 ec57982_10032_1_53

@[reducible] noncomputable def ec57982_10032_1_580 :
    Nat :=
  Nat.add ec57982_10032_1_449 (nat_lit 0)

@[reducible] noncomputable def ec57982_10032_1_581 :
    Nat :=
  ec57982_10032_1_295 ec57982_10032_1_125

@[reducible] noncomputable def ec57982_10032_1_583 :
    Nat :=
  ec57982_10032_1_294 ec57982_10032_1_110

@[reducible] noncomputable def ec57982_10032_1_584 :
    Nat :=
  ec57982_10032_1_263 ec57982_10032_1_106

@[reducible] noncomputable def ec57982_10032_1_585 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_474

@[reducible] noncomputable def ec57982_10032_1_586 :
    Nat :=
  Nat.mul (nat_lit 900713053421568000) ec57982_10032_1_534

@[reducible] noncomputable def ec57982_10032_1_587 :
    Nat :=
  ec57982_10032_1_417 ec57982_10032_1_12

@[reducible] noncomputable def ec57982_10032_1_590 :
    Nat :=
  ec57982_10032_1_405 ec57982_10032_1_35

@[reducible] noncomputable def ec57982_10032_1_592 :
    Nat :=
  ec57982_10032_1_259 ec57982_10032_1_139

@[reducible] noncomputable def ec57982_10032_1_593 :
    Nat :=
  ec57982_10032_1_285 ec57982_10032_1_122

@[reducible] noncomputable def ec57982_10032_1_594 :
    Nat :=
  ec57982_10032_1_246 ec57982_10032_1_127

@[reducible] noncomputable def ec57982_10032_1_595 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_524

@[reducible] noncomputable def ec57982_10032_1_596 :
    Nat :=
  ec57982_10032_1_262 ec57982_10032_1_122

@[reducible] noncomputable def ec57982_10032_1_597 :
    Nat :=
  Nat.mul (nat_lit 5) ec57982_10032_1_477

@[reducible] noncomputable def ec57982_10032_1_599 :
    Nat :=
  Nat.mul (nat_lit 900713053421568000) ec57982_10032_1_465

@[reducible] noncomputable def ec57982_10032_1_600 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_464

@[reducible] noncomputable def ec57982_10032_1_601 :
    Nat :=
  ec57982_10032_1_277 ec57982_10032_1_127

@[reducible] noncomputable def ec57982_10032_1_603 :
    Nat :=
  ec57982_10032_1_415 ec57982_10032_1_15

@[reducible] noncomputable def ec57982_10032_1_605 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_509

@[reducible] noncomputable def ec57982_10032_1_606 :
    Nat :=
  ec57982_10032_1_273 ec57982_10032_1_85

@[reducible] noncomputable def ec57982_10032_1_607 :
    Nat :=
  ec57982_10032_1_292 ec57982_10032_1_112

@[reducible] noncomputable def ec57982_10032_1_608 :
    Nat :=
  ec57982_10032_1_414 ec57982_10032_1_4

@[reducible] noncomputable def ec57982_10032_1_609 :
    Nat :=
  Nat.mul (nat_lit 594) ec57982_10032_1_429

@[reducible] noncomputable def ec57982_10032_1_610 :
    Nat :=
  ec57982_10032_1_276 ec57982_10032_1_109

@[reducible] noncomputable def ec57982_10032_1_612 :
    Nat :=
  Nat.mul (nat_lit 7) ec57982_10032_1_474

@[reducible] noncomputable def ec57982_10032_1_613 :
    Nat :=
  ec57982_10032_1_271 ec57982_10032_1_108

@[reducible] noncomputable def ec57982_10032_1_614 :
    Nat :=
  Nat.mul (nat_lit 540427832052940800) ec57982_10032_1_465

@[reducible] noncomputable def ec57982_10032_1_615 :
    Nat :=
  ec57982_10032_1_280 ec57982_10032_1_119

@[reducible] noncomputable def ec57982_10032_1_617 :
    Nat :=
  ec57982_10032_1_410 ec57982_10032_1_54

@[reducible] noncomputable def ec57982_10032_1_618 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_448

@[reducible] noncomputable def ec57982_10032_1_620 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_473

@[reducible] noncomputable def ec57982_10032_1_621 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_499

@[reducible] noncomputable def ec57982_10032_1_622 :
    Nat :=
  ec57982_10032_1_406 ec57982_10032_1_29

@[reducible] noncomputable def ec57982_10032_1_623 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec57982_10032_1_503

@[reducible] noncomputable def ec57982_10032_1_624 :
    Nat :=
  ec57982_10032_1_416 ec57982_10032_1_62

@[reducible] noncomputable def ec57982_10032_1_626 :
    Nat :=
  Nat.mul (nat_lit 88) ec57982_10032_1_477

@[reducible] noncomputable def ec57982_10032_1_627 :
    Nat :=
  ec57982_10032_1_248 ec57982_10032_1_109

@[reducible] noncomputable def ec57982_10032_1_628 :
    Nat :=
  ec57982_10032_1_407 ec57982_10032_1_54

@[reducible] noncomputable def ec57982_10032_1_629 :
    Nat :=
  ec57982_10032_1_408 ec57982_10032_1_35

@[reducible] noncomputable def ec57982_10032_1_630 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_503

@[reducible] noncomputable def ec57982_10032_1_631 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_532

@[reducible] noncomputable def ec57982_10032_1_632 :
    Nat :=
  ec57982_10032_1_286 ec57982_10032_1_133

@[reducible] noncomputable def ec57982_10032_1_633 :
    Nat → Nat :=
  Nat.add ec57982_10032_1_583

@[reducible] noncomputable def ec57982_10032_1_634 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_538

@[reducible] noncomputable def ec57982_10032_1_635 :
    Nat → Nat :=
  Nat.add ec57982_10032_1_555

@[reducible] noncomputable def ec57982_10032_1_636 :
    Nat :=
  ec57982_10032_1_71 ec57982_10032_1_431

@[reducible] noncomputable def ec57982_10032_1_637 :
    Nat :=
  ec57982_10032_1_417 ec57982_10032_1_104

@[reducible] noncomputable def ec57982_10032_1_639 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_573

@[reducible] noncomputable def ec57982_10032_1_640 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_632

@[reducible] noncomputable def ec57982_10032_1_641 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_572

@[reducible] noncomputable def ec57982_10032_1_642 :
    Nat :=
  ec57982_10032_1_407 ec57982_10032_1_129

@[reducible] noncomputable def ec57982_10032_1_646 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_622

@[reducible] noncomputable def ec57982_10032_1_647 :
    Nat :=
  Nat.add ec57982_10032_1_624 (nat_lit 0)

@[reducible] noncomputable def ec57982_10032_1_648 :
    Nat :=
  ec57982_10032_1_413 ec57982_10032_1_126

@[reducible] noncomputable def ec57982_10032_1_649 :
    Nat :=
  ec57982_10032_1_408 ec57982_10032_1_100

@[reducible] noncomputable def ec57982_10032_1_650 :
    Nat :=
  ec57982_10032_1_404 ec57982_10032_1_111

@[reducible] noncomputable def ec57982_10032_1_651 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_577

@[reducible] noncomputable def ec57982_10032_1_653 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_620

@[reducible] noncomputable def ec57982_10032_1_654 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_557

@[reducible] noncomputable def ec57982_10032_1_655 :
    Nat :=
  ec57982_10032_1_414 ec57982_10032_1_115

@[reducible] noncomputable def ec57982_10032_1_656 :
    Nat :=
  Nat.add ec57982_10032_1_558 (nat_lit 0)

@[reducible] noncomputable def ec57982_10032_1_657 :
    Nat :=
  ec57982_10032_1_411 ec57982_10032_1_81

@[reducible] noncomputable def ec57982_10032_1_658 :
    Nat :=
  ec57982_10032_1_402 ec57982_10032_1_104

@[reducible] noncomputable def ec57982_10032_1_662 :
    Nat :=
  ec57982_10032_1_410 ec57982_10032_1_129

@[reducible] noncomputable def ec57982_10032_1_664 :
    Nat :=
  ec57982_10032_1_416 ec57982_10032_1_126

@[reducible] noncomputable def ec57982_10032_1_666 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_618

@[reducible] noncomputable def ec57982_10032_1_667 :
    Nat :=
  ec57982_10032_1_409 ec57982_10032_1_111

@[reducible] noncomputable def ec57982_10032_1_668 :
    Nat :=
  Nat.mul (nat_lit 15) ec57982_10032_1_628

@[reducible] noncomputable def ec57982_10032_1_669 :
    Nat :=
  ec57982_10032_1_415 ec57982_10032_1_123

@[reducible] noncomputable def ec57982_10032_1_670 :
    Nat :=
  Nat.mul (nat_lit 256) ec57982_10032_1_607

@[reducible] noncomputable def ec57982_10032_1_671 :
    Nat :=
  ec57982_10032_1_406 ec57982_10032_1_81

@[reducible] noncomputable def ec57982_10032_1_673 :
    Nat :=
  Nat.mul (nat_lit 9007130534215680) ec57982_10032_1_587

@[reducible] noncomputable def ec57982_10032_1_674 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_606

@[reducible] noncomputable def ec57982_10032_1_675 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_605

@[reducible] noncomputable def ec57982_10032_1_676 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_595

@[reducible] noncomputable def ec57982_10032_1_677 :
    Nat :=
  ec57982_10032_1_418 ec57982_10032_1_115

@[reducible] noncomputable def ec57982_10032_1_679 :
    Nat :=
  ec57982_10032_1_403 ec57982_10032_1_123

@[reducible] noncomputable def ec57982_10032_1_682 :
    Nat :=
  ec57982_10032_1_13 ec57982_10032_1_630

@[reducible] noncomputable def ec57982_10032_1_684 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 96091711)) ec57982_10032_1_585

@[reducible] noncomputable def ec57982_10032_1_685 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_665

@[reducible] noncomputable def ec57982_10032_1_686 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20971071)) ec57982_10032_1_551

@[reducible] noncomputable def ec57982_10032_1_687 :
    Nat → Nat :=
  Nat.add ec57982_10032_1_651

@[reducible] noncomputable def ec57982_10032_1_688 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_641

@[reducible] noncomputable def ec57982_10032_1_689 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_641

@[reducible] noncomputable def ec57982_10032_1_691 :
    Nat :=
  ec57982_10032_1_681 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_692 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_658

@[reducible] noncomputable def ec57982_10032_1_696 :
    Nat :=
  Nat.mul (nat_lit 4) ec57982_10032_1_667

@[reducible] noncomputable def ec57982_10032_1_697 :
    Nat :=
  ec57982_10032_1_407 ec57982_10032_1_172

@[reducible] noncomputable def ec57982_10032_1_698 :
    Nat :=
  ec57982_10032_1_685 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_699 :
    Nat :=
  ec57982_10032_1_405 ec57982_10032_1_210

@[reducible] noncomputable def ec57982_10032_1_700 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_650

@[reducible] noncomputable def ec57982_10032_1_702 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_675

@[reducible] noncomputable def ec57982_10032_1_703 :
    Nat :=
  Nat.mul (nat_lit 10) ec57982_10032_1_664

@[reducible] noncomputable def ec57982_10032_1_704 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_653

@[reducible] noncomputable def ec57982_10032_1_705 :
    Nat :=
  ec57982_10032_1_689 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_706 :
    Nat :=
  Nat.add ec57982_10032_1_398 ec57982_10032_1_169

@[reducible] noncomputable def ec57982_10032_1_707 :
    Nat :=
  ec57982_10032_1_408 ec57982_10032_1_210

@[reducible] noncomputable def ec57982_10032_1_709 :
    Nat :=
  ec57982_10032_1_404 ec57982_10032_1_219

@[reducible] noncomputable def ec57982_10032_1_710 :
    Nat :=
  ec57982_10032_1_415 ec57982_10032_1_181

@[reducible] noncomputable def ec57982_10032_1_711 :
    Nat :=
  ec57982_10032_1_688 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_713 :
    Nat :=
  ec57982_10032_1_402 ec57982_10032_1_216

@[reducible] noncomputable def ec57982_10032_1_714 :
    Nat :=
  Nat.mul (nat_lit 64) ec57982_10032_1_648

@[reducible] noncomputable def ec57982_10032_1_715 :
    Nat :=
  ec57982_10032_1_410 ec57982_10032_1_172

@[reducible] noncomputable def ec57982_10032_1_716 :
    Nat :=
  Nat.mul (nat_lit 64) ec57982_10032_1_655

@[reducible] noncomputable def ec57982_10032_1_718 :
    Nat :=
  Nat.mul (nat_lit 10) ec57982_10032_1_677

@[reducible] noncomputable def ec57982_10032_1_721 :
    Nat :=
  ec57982_10032_1_411 ec57982_10032_1_218

@[reducible] noncomputable def ec57982_10032_1_722 :
    Nat :=
  ec57982_10032_1_403 ec57982_10032_1_181

@[reducible] noncomputable def ec57982_10032_1_723 :
    Nat :=
  ec57982_10032_1_417 ec57982_10032_1_216

@[reducible] noncomputable def ec57982_10032_1_724 :
    Nat :=
  ec57982_10032_1_406 ec57982_10032_1_218

@[reducible] noncomputable def ec57982_10032_1_725 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_676

@[reducible] noncomputable def ec57982_10032_1_727 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_666

@[reducible] noncomputable def ec57982_10032_1_728 :
    Nat :=
  ec57982_10032_1_414 ec57982_10032_1_231

@[reducible] noncomputable def ec57982_10032_1_729 :
    Nat :=
  ec57982_10032_1_409 ec57982_10032_1_219

@[reducible] noncomputable def ec57982_10032_1_732 :
    Nat :=
  ec57982_10032_1_49 ec57982_10032_1_647

@[reducible] noncomputable def ec57982_10032_1_733 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_727

@[reducible] noncomputable def ec57982_10032_1_734 :
    Nat :=
  ec57982_10032_1_49 ec57982_10032_1_656

@[reducible] noncomputable def ec57982_10032_1_735 :
    Nat → Nat :=
  Nat.add ec57982_10032_1_692

@[reducible] noncomputable def ec57982_10032_1_737 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_727

@[reducible] noncomputable def ec57982_10032_1_739 :
    Nat :=
  ec57982_10032_1_681 ec57982_10032_1_59

@[reducible] noncomputable def ec57982_10032_1_740 :
    Nat :=
  ec57982_10032_1_737 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_741 :
    Nat :=
  Nat.add ec57982_10032_1_518 ec57982_10032_1_235

@[reducible] noncomputable def ec57982_10032_1_742 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_711

@[reducible] noncomputable def ec57982_10032_1_743 :
    Nat :=
  Nat.add ec57982_10032_1_311 ec57982_10032_1_392

@[reducible] noncomputable def ec57982_10032_1_744 :
    Nat :=
  Nat.add ec57982_10032_1_328 ec57982_10032_1_370

@[reducible] noncomputable def ec57982_10032_1_745 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_711

@[reducible] noncomputable def ec57982_10032_1_746 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_704

@[reducible] noncomputable def ec57982_10032_1_747 :
    Nat :=
  Nat.add ec57982_10032_1_312 ec57982_10032_1_368

@[reducible] noncomputable def ec57982_10032_1_749 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_725

@[reducible] noncomputable def ec57982_10032_1_750 :
    Nat :=
  Nat.add ec57982_10032_1_299 ec57982_10032_1_302

@[reducible] noncomputable def ec57982_10032_1_751 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_702

@[reducible] noncomputable def ec57982_10032_1_752 :
    Nat :=
  ec57982_10032_1_689 ec57982_10032_1_40

@[reducible] noncomputable def ec57982_10032_1_753 :
    Nat :=
  Nat.mul (nat_lit 69) ec57982_10032_1_705

@[reducible] noncomputable def ec57982_10032_1_754 :
    Nat :=
  Nat.mul (nat_lit 3200) ec57982_10032_1_709

@[reducible] noncomputable def ec57982_10032_1_757 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_717

@[reducible] noncomputable def ec57982_10032_1_758 :
    Nat :=
  ec57982_10032_1_688 ec57982_10032_1_40

@[reducible] noncomputable def ec57982_10032_1_759 :
    Nat :=
  ec57982_10032_1_685 ec57982_10032_1_59

@[reducible] noncomputable def ec57982_10032_1_760 :
    Nat :=
  ec57982_10032_1_733 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_763 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec57982_10032_1_705

@[reducible] noncomputable def ec57982_10032_1_765 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_757

@[reducible] noncomputable def ec57982_10032_1_768 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_757

@[reducible] noncomputable def ec57982_10032_1_769 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_738

@[reducible] noncomputable def ec57982_10032_1_771 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_749

@[reducible] noncomputable def ec57982_10032_1_774 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_762

@[reducible] noncomputable def ec57982_10032_1_775 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_749

@[reducible] noncomputable def ec57982_10032_1_777 :
    Nat :=
  ec57982_10032_1_685 ec57982_10032_1_118

@[reducible] noncomputable def ec57982_10032_1_778 :
    Nat :=
  ec57982_10032_1_773 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_779 :
    Nat :=
  ec57982_10032_1_681 ec57982_10032_1_118

@[reducible] noncomputable def ec57982_10032_1_780 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_758

@[reducible] noncomputable def ec57982_10032_1_781 :
    Nat :=
  Nat.add ec57982_10032_1_314 ec57982_10032_1_535

@[reducible] noncomputable def ec57982_10032_1_782 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_751

@[reducible] noncomputable def ec57982_10032_1_783 :
    Nat :=
  ec57982_10032_1_688 ec57982_10032_1_88

@[reducible] noncomputable def ec57982_10032_1_784 :
    Nat :=
  ec57982_10032_1_775 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_785 :
    Nat :=
  ec57982_10032_1_774 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_786 :
    Nat :=
  ec57982_10032_1_769 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_787 :
    Nat :=
  ec57982_10032_1_771 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_789 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_746

@[reducible] noncomputable def ec57982_10032_1_790 :
    Nat :=
  Nat.add ec57982_10032_1_459 ec57982_10032_1_343

@[reducible] noncomputable def ec57982_10032_1_791 :
    Nat :=
  ec57982_10032_1_689 ec57982_10032_1_88

@[reducible] noncomputable def ec57982_10032_1_793 :
    Nat :=
  Nat.mul (nat_lit 5) ec57982_10032_1_752

@[reducible] noncomputable def ec57982_10032_1_794 :
    Nat :=
  ec57982_10032_1_737 ec57982_10032_1_9

@[reducible] noncomputable def ec57982_10032_1_795 :
    Nat :=
  ec57982_10032_1_768 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_796 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_760

@[reducible] noncomputable def ec57982_10032_1_797 :
    Nat :=
  ec57982_10032_1_766 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_798 :
    Nat :=
  Nat.mul (nat_lit 60) ec57982_10032_1_759

@[reducible] noncomputable def ec57982_10032_1_801 :
    Nat :=
  ec57982_10032_1_733 ec57982_10032_1_9

@[reducible] noncomputable def ec57982_10032_1_803 :
    Nat :=
  ec57982_10032_1_765 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_805 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec57982_10032_1_740

@[reducible] noncomputable def ec57982_10032_1_806 :
    Nat :=
  ec57982_10032_1_548 ec57982_10032_1_362

@[reducible] noncomputable def ec57982_10032_1_807 :
    Nat :=
  Nat.mul (nat_lit 70) ec57982_10032_1_760

@[reducible] noncomputable def ec57982_10032_1_809 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6044536864352777321660415)) ec57982_10032_1_742

@[reducible] noncomputable def ec57982_10032_1_810 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_789

@[reducible] noncomputable def ec57982_10032_1_811 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_789

@[reducible] noncomputable def ec57982_10032_1_813 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_10032_1_795

@[reducible] noncomputable def ec57982_10032_1_814 :
    Nat :=
  ec57982_10032_1_633 ec57982_10032_1_338

@[reducible] noncomputable def ec57982_10032_1_815 :
    Nat :=
  ec57982_10032_1_766 ec57982_10032_1_1

@[reducible] noncomputable def ec57982_10032_1_816 :
    Nat :=
  ec57982_10032_1_681 ec57982_10032_1_229

@[reducible] noncomputable def ec57982_10032_1_817 :
    Nat :=
  ec57982_10032_1_771 ec57982_10032_1_14

@[reducible] noncomputable def ec57982_10032_1_818 :
    Nat :=
  Nat.add ec57982_10032_1_492 ec57982_10032_1_508

@[reducible] noncomputable def ec57982_10032_1_819 :
    Nat :=
  ec57982_10032_1_811 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_821 :
    Nat :=
  ec57982_10032_1_773 ec57982_10032_1_27

@[reducible] noncomputable def ec57982_10032_1_822 :
    Nat :=
  ec57982_10032_1_733 ec57982_10032_1_102

@[reducible] noncomputable def ec57982_10032_1_823 :
    Nat :=
  ec57982_10032_1_633 ec57982_10032_1_362

@[reducible] noncomputable def ec57982_10032_1_824 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_803

@[reducible] noncomputable def ec57982_10032_1_826 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_794

@[reducible] noncomputable def ec57982_10032_1_827 :
    Nat :=
  Nat.add ec57982_10032_1_521 ec57982_10032_1_507

@[reducible] noncomputable def ec57982_10032_1_829 :
    Nat :=
  Nat.mul (nat_lit 1) ec57982_10032_1_801

@[reducible] noncomputable def ec57982_10032_1_831 :
    Nat :=
  ec57982_10032_1_774 ec57982_10032_1_27

@[reducible] noncomputable def ec57982_10032_1_832 :
    Nat :=
  Nat.add ec57982_10032_1_531 ec57982_10032_1_486

@[reducible] noncomputable def ec57982_10032_1_833 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_797

@[reducible] noncomputable def ec57982_10032_1_836 :
    Nat :=
  Nat.add ec57982_10032_1_527 ec57982_10032_1_476

@[reducible] noncomputable def ec57982_10032_1_837 :
    Nat :=
  ec57982_10032_1_737 ec57982_10032_1_102

@[reducible] noncomputable def ec57982_10032_1_839 :
    Nat :=
  Nat.mul (nat_lit 70) ec57982_10032_1_797

@[reducible] noncomputable def ec57982_10032_1_840 :
    Nat :=
  ec57982_10032_1_810 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_841 :
    Nat :=
  ec57982_10032_1_768 ec57982_10032_1_3

@[reducible] noncomputable def ec57982_10032_1_843 :
    Nat :=
  Nat.add ec57982_10032_1_495 ec57982_10032_1_432

@[reducible] noncomputable def ec57982_10032_1_844 :
    Nat :=
  ec57982_10032_1_688 ec57982_10032_1_184

@[reducible] noncomputable def ec57982_10032_1_845 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec57982_10032_1_786

@[reducible] noncomputable def ec57982_10032_1_846 :
    Nat :=
  ec57982_10032_1_765 ec57982_10032_1_3

@[reducible] noncomputable def ec57982_10032_1_848 :
    Nat :=
  ec57982_10032_1_689 ec57982_10032_1_184

@[reducible] noncomputable def ec57982_10032_1_850 :
    Nat :=
  ec57982_10032_1_769 ec57982_10032_1_1

@[reducible] noncomputable def ec57982_10032_1_851 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_782

@[reducible] noncomputable def ec57982_10032_1_852 :
    Nat :=
  Nat.add ec57982_10032_1_441 ec57982_10032_1_513

@[reducible] noncomputable def ec57982_10032_1_853 :
    Nat :=
  ec57982_10032_1_775 ec57982_10032_1_14

@[reducible] noncomputable def ec57982_10032_1_855 :
    Nat :=
  Nat.add ec57982_10032_1_515 ec57982_10032_1_457

@[reducible] noncomputable def ec57982_10032_1_856 :
    Nat :=
  ec57982_10032_1_685 ec57982_10032_1_229

@[reducible] noncomputable def ec57982_10032_1_857 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_803

@[reducible] noncomputable def ec57982_10032_1_865 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9223372036854775807929)) ec57982_10032_1_796

@[reducible] noncomputable def ec57982_10032_1_866 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_819

@[reducible] noncomputable def ec57982_10032_1_867 :
    Nat :=
  ec57982_10032_1_771 ec57982_10032_1_116

@[reducible] noncomputable def ec57982_10032_1_868 :
    Nat :=
  ec57982_10032_1_765 ec57982_10032_1_91

@[reducible] noncomputable def ec57982_10032_1_869 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec57982_10032_1_853

@[reducible] noncomputable def ec57982_10032_1_870 :
    Nat :=
  Nat.add ec57982_10032_1_522 ec57982_10032_1_567

@[reducible] noncomputable def ec57982_10032_1_871 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_821

@[reducible] noncomputable def ec57982_10032_1_872 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec57982_10032_1_840

@[reducible] noncomputable def ec57982_10032_1_873 :
    Nat :=
  Nat.mul (nat_lit 69) ec57982_10032_1_840

@[reducible] noncomputable def ec57982_10032_1_874 :
    Nat :=
  ec57982_10032_1_769 ec57982_10032_1_135

@[reducible] noncomputable def ec57982_10032_1_875 :
    Nat :=
  ec57982_10032_1_733 ec57982_10032_1_211

@[reducible] noncomputable def ec57982_10032_1_876 :
    Nat :=
  Nat.add ec57982_10032_1_468 ec57982_10032_1_584

@[reducible] noncomputable def ec57982_10032_1_878 :
    Nat :=
  ec57982_10032_1_737 ec57982_10032_1_211

@[reducible] noncomputable def ec57982_10032_1_879 :
    Nat :=
  ec57982_10032_1_633 ec57982_10032_1_451

@[reducible] noncomputable def ec57982_10032_1_880 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec57982_10032_1_831

@[reducible] noncomputable def ec57982_10032_1_881 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_819

@[reducible] noncomputable def ec57982_10032_1_882 :
    Nat :=
  Nat.add ec57982_10032_1_447 ec57982_10032_1_563

@[reducible] noncomputable def ec57982_10032_1_886 :
    Nat :=
  Nat.add ec57982_10032_1_445 ec57982_10032_1_629

@[reducible] noncomputable def ec57982_10032_1_887 :
    Nat :=
  ec57982_10032_1_775 ec57982_10032_1_116

@[reducible] noncomputable def ec57982_10032_1_888 :
    Nat :=
  ec57982_10032_1_685 ec57982_10032_1_340

@[reducible] noncomputable def ec57982_10032_1_889 :
    Nat :=
  ec57982_10032_1_774 ec57982_10032_1_128

@[reducible] noncomputable def ec57982_10032_1_890 :
    Nat :=
  Nat.add ec57982_10032_1_530 ec57982_10032_1_601

@[reducible] noncomputable def ec57982_10032_1_891 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_850

@[reducible] noncomputable def ec57982_10032_1_892 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_841

@[reducible] noncomputable def ec57982_10032_1_893 :
    Nat :=
  ec57982_10032_1_768 ec57982_10032_1_91

@[reducible] noncomputable def ec57982_10032_1_895 :
    Nat :=
  Nat.add ec57982_10032_1_425 ec57982_10032_1_593

@[reducible] noncomputable def ec57982_10032_1_896 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_851

@[reducible] noncomputable def ec57982_10032_1_897 :
    Nat :=
  ec57982_10032_1_810 ec57982_10032_1_32

@[reducible] noncomputable def ec57982_10032_1_898 :
    Nat :=
  Nat.add ec57982_10032_1_437 ec57982_10032_1_569

@[reducible] noncomputable def ec57982_10032_1_899 :
    Nat :=
  Nat.mul (nat_lit 15) ec57982_10032_1_815

@[reducible] noncomputable def ec57982_10032_1_900 :
    Nat :=
  ec57982_10032_1_811 ec57982_10032_1_32

@[reducible] noncomputable def ec57982_10032_1_902 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_821

@[reducible] noncomputable def ec57982_10032_1_903 :
    Nat :=
  ec57982_10032_1_773 ec57982_10032_1_128

@[reducible] noncomputable def ec57982_10032_1_904 :
    Nat :=
  Nat.add ec57982_10032_1_421 ec57982_10032_1_621

@[reducible] noncomputable def ec57982_10032_1_905 :
    Nat :=
  Nat.add ec57982_10032_1_594 ec57982_10032_1_516

@[reducible] noncomputable def ec57982_10032_1_908 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_817

@[reducible] noncomputable def ec57982_10032_1_909 :
    Nat :=
  Nat.mul (nat_lit 9) ec57982_10032_1_815

@[reducible] noncomputable def ec57982_10032_1_910 :
    Nat :=
  ec57982_10032_1_689 ec57982_10032_1_386

@[reducible] noncomputable def ec57982_10032_1_911 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_817

@[reducible] noncomputable def ec57982_10032_1_912 :
    Nat :=
  ec57982_10032_1_688 ec57982_10032_1_386

@[reducible] noncomputable def ec57982_10032_1_913 :
    Nat :=
  ec57982_10032_1_548 ec57982_10032_1_583

@[reducible] noncomputable def ec57982_10032_1_914 :
    Nat :=
  ec57982_10032_1_681 ec57982_10032_1_340

@[reducible] noncomputable def ec57982_10032_1_915 :
    Nat :=
  Nat.add ec57982_10032_1_510 ec57982_10032_1_560

@[reducible] noncomputable def ec57982_10032_1_916 :
    Nat :=
  ec57982_10032_1_2 ec57982_10032_1_832

@[reducible] noncomputable def ec57982_10032_1_917 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 900713053421567999)) ec57982_10032_1_857

@[reducible] noncomputable def ec57982_10032_1_920 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_855

@[reducible] noncomputable def ec57982_10032_1_921 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5534023222112865482489)) ec57982_10032_1_833

@[reducible] noncomputable def ec57982_10032_1_925 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_852

@[reducible] noncomputable def ec57982_10032_1_928 :
    Nat :=
  ec57982_10032_1_771 ec57982_10032_1_236

@[reducible] noncomputable def ec57982_10032_1_930 :
    Nat :=
  ec57982_10032_1_689 ec57982_10032_1_482

@[reducible] noncomputable def ec57982_10032_1_931 :
    Nat :=
  Nat.add ec57982_10032_1_600 ec57982_10032_1_592

@[reducible] noncomputable def ec57982_10032_1_932 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_896

@[reducible] noncomputable def ec57982_10032_1_933 :
    Nat :=
  ec57982_10032_1_773 ec57982_10032_1_203

@[reducible] noncomputable def ec57982_10032_1_935 :
    Nat :=
  ec57982_10032_1_688 ec57982_10032_1_482

@[reducible] noncomputable def ec57982_10032_1_936 :
    Nat :=
  ec57982_10032_1_737 ec57982_10032_1_318

@[reducible] noncomputable def ec57982_10032_1_937 :
    Nat :=
  ec57982_10032_1_765 ec57982_10032_1_196

@[reducible] noncomputable def ec57982_10032_1_939 :
    Nat :=
  ec57982_10032_1_685 ec57982_10032_1_455

@[reducible] noncomputable def ec57982_10032_1_940 :
    Nat :=
  Nat.add ec57982_10032_1_631 ec57982_10032_1_627

@[reducible] noncomputable def ec57982_10032_1_941 :
    Nat :=
  Nat.mul (nat_lit 512) ec57982_10032_1_914

@[reducible] noncomputable def ec57982_10032_1_942 :
    Nat :=
  Nat.add ec57982_10032_1_570 ec57982_10032_1_568

@[reducible] noncomputable def ec57982_10032_1_944 :
    Nat :=
  Nat.mul (nat_lit 60) ec57982_10032_1_903

@[reducible] noncomputable def ec57982_10032_1_945 :
    Nat :=
  ec57982_10032_1_774 ec57982_10032_1_203

@[reducible] noncomputable def ec57982_10032_1_946 :
    Nat :=
  ec57982_10032_1_766 ec57982_10032_1_194

@[reducible] noncomputable def ec57982_10032_1_950 :
    Nat :=
  ec57982_10032_1_733 ec57982_10032_1_318

@[reducible] noncomputable def ec57982_10032_1_951 :
    Nat :=
  ec57982_10032_1_769 ec57982_10032_1_194

@[reducible] noncomputable def ec57982_10032_1_952 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_888

@[reducible] noncomputable def ec57982_10032_1_953 :
    Nat :=
  ec57982_10032_1_775 ec57982_10032_1_236

@[reducible] noncomputable def ec57982_10032_1_954 :
    Nat :=
  ec57982_10032_1_681 ec57982_10032_1_455

@[reducible] noncomputable def ec57982_10032_1_955 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_900

@[reducible] noncomputable def ec57982_10032_1_957 :
    Nat :=
  ec57982_10032_1_768 ec57982_10032_1_196

@[reducible] noncomputable def ec57982_10032_1_959 :
    Nat :=
  ec57982_10032_1_810 ec57982_10032_1_93

@[reducible] noncomputable def ec57982_10032_1_960 :
    Nat :=
  ec57982_10032_1_811 ec57982_10032_1_93

@[reducible] noncomputable def ec57982_10032_1_961 :
    Nat :=
  Nat.mul (nat_lit 60) ec57982_10032_1_887

@[reducible] noncomputable def ec57982_10032_1_963 :
    Nat :=
  Nat.mul (nat_lit 7) ec57982_10032_1_897

@[reducible] noncomputable def ec57982_10032_1_964 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_895

@[reducible] noncomputable def ec57982_10032_1_965 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec57982_10032_1_898

@[reducible] noncomputable def ec57982_10032_1_966 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 771778243241979264999795720191)) ec57982_10032_1_881

@[reducible] noncomputable def ec57982_10032_1_967 :
    Nat :=
  ec57982_10032_1_44 ec57982_10032_1_915

@[reducible] noncomputable def ec57982_10032_1_968 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4332790137498830958388838399)) ec57982_10032_1_871

@[reducible] noncomputable def ec57982_10032_1_969 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec57982_10032_1_870

@[reducible] noncomputable def ec57982_10032_1_970 :
    Nat :=
  ec57982_10032_1_44 ec57982_10032_1_876

@[reducible] noncomputable def ec57982_10032_1_971 :
    Nat :=
  ec57982_10032_1_44 ec57982_10032_1_882

@[reducible] noncomputable def ec57982_10032_1_972 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38685626227668133557043199)) ec57982_10032_1_908

@[reducible] noncomputable def ec57982_10032_1_973 :
    Nat :=
  ec57982_10032_1_737 ec57982_10032_1_448

@[reducible] noncomputable def ec57982_10032_1_974 :
    Nat :=
  ec57982_10032_1_810 ec57982_10032_1_177

@[reducible] noncomputable def ec57982_10032_1_975 :
    Nat :=
  ec57982_10032_1_765 ec57982_10032_1_372

@[reducible] noncomputable def ec57982_10032_1_976 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_932

@[reducible] noncomputable def ec57982_10032_1_977 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_957

@[reducible] noncomputable def ec57982_10032_1_978 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_930

@[reducible] noncomputable def ec57982_10032_1_979 :
    Nat :=
  ec57982_10032_1_811 ec57982_10032_1_177

@[reducible] noncomputable def ec57982_10032_1_980 :
    Nat :=
  ec57982_10032_1_733 ec57982_10032_1_448

@[reducible] noncomputable def ec57982_10032_1_981 :
    Nat :=
  ec57982_10032_1_688 ec57982_10032_1_572

@[reducible] noncomputable def ec57982_10032_1_982 :
    Nat :=
  ec57982_10032_1_689 ec57982_10032_1_572

@[reducible] noncomputable def ec57982_10032_1_984 :
    Nat :=
  Nat.add ec57982_10032_1_617 ec57982_10032_1_662

@[reducible] noncomputable def ec57982_10032_1_985 :
    Nat :=
  ec57982_10032_1_769 ec57982_10032_1_323

@[reducible] noncomputable def ec57982_10032_1_986 :
    Nat :=
  ec57982_10032_1_775 ec57982_10032_1_388

@[reducible] noncomputable def ec57982_10032_1_987 :
    Nat :=
  ec57982_10032_1_771 ec57982_10032_1_388

@[reducible] noncomputable def ec57982_10032_1_988 :
    Nat :=
  Nat.add ec57982_10032_1_609 ec57982_10032_1_670

@[reducible] noncomputable def ec57982_10032_1_990 :
    Nat :=
  Nat.add ec57982_10032_1_646 ec57982_10032_1_623

@[reducible] noncomputable def ec57982_10032_1_991 :
    Nat :=
  Nat.add ec57982_10032_1_599 ec57982_10032_1_657

@[reducible] noncomputable def ec57982_10032_1_992 :
    Nat :=
  ec57982_10032_1_774 ec57982_10032_1_332

@[reducible] noncomputable def ec57982_10032_1_993 :
    Nat :=
  ec57982_10032_1_685 ec57982_10032_1_582

@[reducible] noncomputable def ec57982_10032_1_995 :
    Nat :=
  Nat.add ec57982_10032_1_586 ec57982_10032_1_669

@[reducible] noncomputable def ec57982_10032_1_996 :
    Nat :=
  Nat.add ec57982_10032_1_626 ec57982_10032_1_668

@[reducible] noncomputable def ec57982_10032_1_997 :
    Nat :=
  ec57982_10032_1_766 ec57982_10032_1_323

@[reducible] noncomputable def ec57982_10032_1_998 :
    Nat :=
  ec57982_10032_1_768 ec57982_10032_1_372

@[reducible] noncomputable def ec57982_10032_1_999 :
    Nat :=
  Nat.add ec57982_10032_1_597 ec57982_10032_1_642

@[reducible] noncomputable def ec57982_10032_1_1019 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_998

@[reducible] noncomputable def ec57982_10032_1_1021 :
    Nat :=
  ec57982_10032_1_810 ec57982_10032_1_361

@[reducible] noncomputable def ec57982_10032_1_1022 :
    Nat :=
  ec57982_10032_1_1007 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_1023 :
    Nat :=
  ec57982_10032_1_766 ec57982_10032_1_506

@[reducible] noncomputable def ec57982_10032_1_1024 :
    Nat :=
  ec57982_10032_1_733 ec57982_10032_1_618

@[reducible] noncomputable def ec57982_10032_1_1025 :
    Nat :=
  ec57982_10032_1_775 ec57982_10032_1_524

@[reducible] noncomputable def ec57982_10032_1_1026 :
    Nat :=
  Nat.add ec57982_10032_1_554 ec57982_10032_1_710

@[reducible] noncomputable def ec57982_10032_1_1027 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 583888) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 583888) ec57982_10032_1_125) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 583888) ec57982_10032_1_125 ec57982_10032_1_76 ec57982_10032_1_776

@[reducible] noncomputable def ec57982_10032_1_1028 :
    Nat :=
  Nat.add ec57982_10032_1_718 ec57982_10032_1_612

@[reducible] noncomputable def ec57982_10032_1_1029 :
    Nat :=
  ec57982_10032_1_769 ec57982_10032_1_506

@[reducible] noncomputable def ec57982_10032_1_1030 :
    Nat :=
  ec57982_10032_1_1009 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_1031 :
    Nat :=
  ec57982_10032_1_771 ec57982_10032_1_524

@[reducible] noncomputable def ec57982_10032_1_1033 :
    Nat :=
  ec57982_10032_1_774 ec57982_10032_1_490

@[reducible] noncomputable def ec57982_10032_1_1034 :
    Nat :=
  Nat.add ec57982_10032_1_614 ec57982_10032_1_721

@[reducible] noncomputable def ec57982_10032_1_1035 :
    Nat :=
  Nat.mul (nat_lit 5) ec57982_10032_1_985

@[reducible] noncomputable def ec57982_10032_1_1036 :
    Nat :=
  ec57982_10032_1_1011 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_1037 :
    Nat :=
  Nat.add ec57982_10032_1_562 ec57982_10032_1_713

@[reducible] noncomputable def ec57982_10032_1_1038 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_976

@[reducible] noncomputable def ec57982_10032_1_1039 :
    Nat :=
  Nat.add ec57982_10032_1_703 ec57982_10032_1_571

@[reducible] noncomputable def ec57982_10032_1_1040 :
    Nat :=
  ec57982_10032_1_773 ec57982_10032_1_490

@[reducible] noncomputable def ec57982_10032_1_1041 :
    Nat :=
  Nat.add ec57982_10032_1_574 ec57982_10032_1_728

@[reducible] noncomputable def ec57982_10032_1_1042 :
    Nat :=
  ec57982_10032_1_811 ec57982_10032_1_361

@[reducible] noncomputable def ec57982_10032_1_1043 :
    Nat :=
  ec57982_10032_1_768 ec57982_10032_1_450

@[reducible] noncomputable def ec57982_10032_1_1044 :
    Nat :=
  ec57982_10032_1_1010 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_1047 :
    Nat :=
  ec57982_10032_1_737 ec57982_10032_1_618

@[reducible] noncomputable def ec57982_10032_1_1048 :
    Nat :=
  Nat.add ec57982_10032_1_565 ec57982_10032_1_700

@[reducible] noncomputable def ec57982_10032_1_1049 :
    Nat :=
  Nat.mul (nat_lit 5) ec57982_10032_1_973

@[reducible] noncomputable def ec57982_10032_1_1050 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_987

@[reducible] noncomputable def ec57982_10032_1_1051 :
    Nat :=
  ec57982_10032_1_765 ec57982_10032_1_450

@[reducible] noncomputable def ec57982_10032_1_1053 :
    Nat :=
  Nat.add ec57982_10032_1_545 ec57982_10032_1_747

@[reducible] noncomputable def ec57982_10032_1_1058 :
    Nat → Nat :=
  Nat.add ec57982_10032_1_1040

@[reducible] noncomputable def ec57982_10032_1_1063 :
    Nat :=
  ec57982_10032_1_44 ec57982_10032_1_991

@[reducible] noncomputable def ec57982_10032_1_1065 :
    Nat :=
  ec57982_10032_1_45 ec57982_10032_1_999

@[reducible] noncomputable def ec57982_10032_1_1066 :
    Nat :=
  Nat.add ec57982_10032_1_547 ec57982_10032_1_750

@[reducible] noncomputable def ec57982_10032_1_1067 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_988

@[reducible] noncomputable def ec57982_10032_1_1068 :
    Nat :=
  Nat.add ec57982_10032_1_543 ec57982_10032_1_747

@[reducible] noncomputable def ec57982_10032_1_1069 :
    Nat :=
  ec57982_10032_1_771 ec57982_10032_1_595

@[reducible] noncomputable def ec57982_10032_1_1070 :
    Nat :=
  Nat.add ec57982_10032_1_671 ec57982_10032_1_724

@[reducible] noncomputable def ec57982_10032_1_1071 :
    Nat :=
  ec57982_10032_1_773 ec57982_10032_1_552

@[reducible] noncomputable def ec57982_10032_1_1072 :
    Nat :=
  ec57982_10032_1_766 ec57982_10032_1_591

@[reducible] noncomputable def ec57982_10032_1_1073 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_21

@[reducible] noncomputable def ec57982_10032_1_1074 :
    Nat :=
  ec57982_10032_1_737 ec57982_10032_1_666

@[reducible] noncomputable def ec57982_10032_1_1075 :
    Nat :=
  Nat.add ec57982_10032_1_673 ec57982_10032_1_713

@[reducible] noncomputable def ec57982_10032_1_1076 :
    Nat :=
  ec57982_10032_1_775 ec57982_10032_1_595

@[reducible] noncomputable def ec57982_10032_1_1077 :
    Nat :=
  Nat.add ec57982_10032_1_649 ec57982_10032_1_707

@[reducible] noncomputable def ec57982_10032_1_1078 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_65

@[reducible] noncomputable def ec57982_10032_1_1079 :
    Nat :=
  Nat.add ec57982_10032_1_723 ec57982_10032_1_637

@[reducible] noncomputable def ec57982_10032_1_1080 :
    Nat :=
  Nat.mul (nat_lit 512) ec57982_10032_1_1033

@[reducible] noncomputable def ec57982_10032_1_1081 :
    Nat :=
  ec57982_10032_1_765 ec57982_10032_1_598

@[reducible] noncomputable def ec57982_10032_1_1082 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_1025

@[reducible] noncomputable def ec57982_10032_1_1083 :
    Nat :=
  ec57982_10032_1_811 ec57982_10032_1_473

@[reducible] noncomputable def ec57982_10032_1_1084 :
    Nat :=
  Nat.add ec57982_10032_1_679 ec57982_10032_1_722

@[reducible] noncomputable def ec57982_10032_1_1085 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_1040

@[reducible] noncomputable def ec57982_10032_1_1087 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1043

@[reducible] noncomputable def ec57982_10032_1_1088 :
    Nat :=
  ec57982_10032_1_733 ec57982_10032_1_666

@[reducible] noncomputable def ec57982_10032_1_1089 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_65

@[reducible] noncomputable def ec57982_10032_1_1091 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec57982_10032_1_1030

@[reducible] noncomputable def ec57982_10032_1_1092 :
    Nat :=
  ec57982_10032_1_768 ec57982_10032_1_598

@[reducible] noncomputable def ec57982_10032_1_1093 :
    Nat :=
  Nat.add ec57982_10032_1_576 ec57982_10032_1_754

@[reducible] noncomputable def ec57982_10032_1_1094 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_1036

@[reducible] noncomputable def ec57982_10032_1_1095 :
    Nat :=
  ec57982_10032_1_774 ec57982_10032_1_552

@[reducible] noncomputable def ec57982_10032_1_1096 :
    Nat :=
  ec57982_10032_1_769 ec57982_10032_1_591

@[reducible] noncomputable def ec57982_10032_1_1097 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_21

@[reducible] noncomputable def ec57982_10032_1_1098 :
    Nat :=
  Nat.mul (nat_lit 10000) ec57982_10032_1_1042

@[reducible] noncomputable def ec57982_10032_1_1099 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_1022

@[reducible] noncomputable def ec57982_10032_1_1100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_1018

@[reducible] noncomputable def ec57982_10032_1_1101 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_1038

@[reducible] noncomputable def ec57982_10032_1_1102 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_1022

@[reducible] noncomputable def ec57982_10032_1_1103 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_10032_1_1044

@[reducible] noncomputable def ec57982_10032_1_1104 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_1036

@[reducible] noncomputable def ec57982_10032_1_1105 :
    Nat :=
  Nat.mul (nat_lit 32768) ec57982_10032_1_1021

@[reducible] noncomputable def ec57982_10032_1_1106 :
    Nat :=
  ec57982_10032_1_810 ec57982_10032_1_473

@[reducible] noncomputable def ec57982_10032_1_1107 :
    Nat :=
  ec57982_10032_1_44 ec57982_10032_1_1034

@[reducible] noncomputable def ec57982_10032_1_1108 :
    Nat → Nat :=
  Nat.add ec57982_10032_1_1079

@[reducible] noncomputable def ec57982_10032_1_1110 :
    Nat :=
  ec57982_10032_1_70 ec57982_10032_1_1028

@[reducible] noncomputable def ec57982_10032_1_1111 :
    Nat :=
  ec57982_10032_1_64 ec57982_10032_1_1048

@[reducible] noncomputable def ec57982_10032_1_1112 :
    Nat :=
  ec57982_10032_1_70 ec57982_10032_1_1039

@[reducible] noncomputable def ec57982_10032_1_1113 :
    Nat :=
  ec57982_10032_1_49 ec57982_10032_1_1017

@[reducible] noncomputable def ec57982_10032_1_1114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1100

@[reducible] noncomputable def ec57982_10032_1_1115 :
    Nat :=
  ec57982_10032_1_49 ec57982_10032_1_1041

@[reducible] noncomputable def ec57982_10032_1_1116 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1100

@[reducible] noncomputable def ec57982_10032_1_1117 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_1050

@[reducible] noncomputable def ec57982_10032_1_1118 :
    Nat :=
  Nat.add ec57982_10032_1_823 ec57982_10032_1_435

@[reducible] noncomputable def ec57982_10032_1_1119 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_121

@[reducible] noncomputable def ec57982_10032_1_1120 :
    Nat :=
  ec57982_10032_1_766 ec57982_10032_1_660

@[reducible] noncomputable def ec57982_10032_1_1121 :
    Nat :=
  ec57982_10032_1_771 ec57982_10032_1_676

@[reducible] noncomputable def ec57982_10032_1_1122 :
    Nat :=
  ec57982_10032_1_768 ec57982_10032_1_661

@[reducible] noncomputable def ec57982_10032_1_1123 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_121

@[reducible] noncomputable def ec57982_10032_1_1124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) ec57982_10032_1_3 ec57982_10032_1_756 ec57982_10032_1_434

@[reducible] noncomputable def ec57982_10032_1_1125 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_1073

@[reducible] noncomputable def ec57982_10032_1_1126 :
    Nat :=
  ec57982_10032_1_774 ec57982_10032_1_659

@[reducible] noncomputable def ec57982_10032_1_1127 :
    Nat :=
  ec57982_10032_1_1116 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_1129 :
    Nat :=
  ec57982_10032_1_810 ec57982_10032_1_620

@[reducible] noncomputable def ec57982_10032_1_1130 :
    Nat :=
  ec57982_10032_1_765 ec57982_10032_1_661

@[reducible] noncomputable def ec57982_10032_1_1131 :
    Nat :=
  ec57982_10032_1_811 ec57982_10032_1_620

@[reducible] noncomputable def ec57982_10032_1_1132 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_1089

@[reducible] noncomputable def ec57982_10032_1_1135 :
    Nat :=
  Nat.add ec57982_10032_1_696 ec57982_10032_1_729

@[reducible] noncomputable def ec57982_10032_1_1136 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 832) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) ec57982_10032_1_129) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 832) ec57982_10032_1_129 ec57982_10032_1_291 (ec57982_10032_1_770 C)

@[reducible] noncomputable def ec57982_10032_1_1138 :
    Nat :=
  Nat.add ec57982_10032_1_806 ec57982_10032_1_577

@[reducible] noncomputable def ec57982_10032_1_1139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_21) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_21 ec57982_10032_1_756 ec57982_10032_1_419

@[reducible] noncomputable def ec57982_10032_1_1140 :
    Nat :=
  Nat.add ec57982_10032_1_879 ec57982_10032_1_338

@[reducible] noncomputable def ec57982_10032_1_1141 :
    Nat :=
  Nat.add ec57982_10032_1_913 ec57982_10032_1_338

@[reducible] noncomputable def ec57982_10032_1_1143 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_130

@[reducible] noncomputable def ec57982_10032_1_1144 :
    Nat :=
  ec57982_10032_1_773 ec57982_10032_1_659

@[reducible] noncomputable def ec57982_10032_1_1145 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_130

@[reducible] noncomputable def ec57982_10032_1_1146 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1076

@[reducible] noncomputable def ec57982_10032_1_1147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec57982_10032_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12582916) ec57982_10032_1_43 ec57982_10032_1_756 ec57982_10032_1_458

@[reducible] noncomputable def ec57982_10032_1_1148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_1101

@[reducible] noncomputable def ec57982_10032_1_1149 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1095

@[reducible] noncomputable def ec57982_10032_1_1150 :
    Nat :=
  ec57982_10032_1_1114 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_1151 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 227278054087550284647628799)) ec57982_10032_1_1094

@[reducible] noncomputable def ec57982_10032_1_1153 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1093

@[reducible] noncomputable def ec57982_10032_1_1154 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99034447552663946703113551871)) ec57982_10032_1_1099

@[reducible] noncomputable def ec57982_10032_1_1156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_10032_1_1148

@[reducible] noncomputable def ec57982_10032_1_1158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_10032_1_1148

@[reducible] noncomputable def ec57982_10032_1_1160 :
    Nat :=
  ec57982_10032_1_774 ec57982_10032_1_693

@[reducible] noncomputable def ec57982_10032_1_1161 :
    Nat :=
  ec57982_10032_1_811 ec57982_10032_1_653

@[reducible] noncomputable def ec57982_10032_1_1162 :
    Nat :=
  ec57982_10032_1_1156 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_1163 :
    Nat :=
  ec57982_10032_1_1158 (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_1164 :
    Nat :=
  ec57982_10032_1_775 ec57982_10032_1_725

@[reducible] noncomputable def ec57982_10032_1_1165 :
    Nat :=
  ec57982_10032_1_810 ec57982_10032_1_653

@[reducible] noncomputable def ec57982_10032_1_1166 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_187

@[reducible] noncomputable def ec57982_10032_1_1167 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec57982_10032_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec57982_10032_1_34 ec57982_10032_1_802 ec57982_10032_1_493

@[reducible] noncomputable def ec57982_10032_1_1168 :
    Nat :=
  ec57982_10032_1_773 ec57982_10032_1_693

@[reducible] noncomputable def ec57982_10032_1_1169 :
    Nat :=
  ec57982_10032_1_769 ec57982_10032_1_719

@[reducible] noncomputable def ec57982_10032_1_1170 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec57982_10032_1_1150

@[reducible] noncomputable def ec57982_10032_1_1171 :
    Nat :=
  ec57982_10032_1_765 ec57982_10032_1_717

@[reducible] noncomputable def ec57982_10032_1_1172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec57982_10032_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec57982_10032_1_58 ec57982_10032_1_802 ec57982_10032_1_433

@[reducible] noncomputable def ec57982_10032_1_1173 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_40) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) ec57982_10032_1_40 ec57982_10032_1_802 ec57982_10032_1_453

@[reducible] noncomputable def ec57982_10032_1_1175 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_10032_1_1120

@[reducible] noncomputable def ec57982_10032_1_1176 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_183

@[reducible] noncomputable def ec57982_10032_1_1177 :
    Nat :=
  ec57982_10032_1_766 ec57982_10032_1_719

@[reducible] noncomputable def ec57982_10032_1_1178 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_52

@[reducible] noncomputable def ec57982_10032_1_1179 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_1127

@[reducible] noncomputable def ec57982_10032_1_1180 :
    Nat :=
  ec57982_10032_1_768 ec57982_10032_1_717

@[reducible] noncomputable def ec57982_10032_1_1181 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec57982_10032_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) ec57982_10032_1_69 ec57982_10032_1_802 ec57982_10032_1_461

@[reducible] noncomputable def ec57982_10032_1_1182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) ec57982_10032_1_9 ec57982_10032_1_802 ec57982_10032_1_485

@[reducible] noncomputable def ec57982_10032_1_1183 :
    Nat :=
  ec57982_10032_1_771 ec57982_10032_1_725

@[reducible] noncomputable def ec57982_10032_1_1184 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1129

@[reducible] noncomputable def ec57982_10032_1_1185 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_187

@[reducible] noncomputable def ec57982_10032_1_1186 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_52

@[reducible] noncomputable def ec57982_10032_1_1187 :
    Nat :=
  Nat.mul (nat_lit 70) ec57982_10032_1_1127

@[reducible] noncomputable def ec57982_10032_1_1188 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) ec57982_10032_1_1 ec57982_10032_1_802 ec57982_10032_1_426

@[reducible] noncomputable def ec57982_10032_1_1189 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_183

@[reducible] noncomputable def ec57982_10032_1_1190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_52 ec57982_10032_1_802 ec57982_10032_1_422

@[reducible] noncomputable def ec57982_10032_1_1191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) ec57982_10032_1_32 ec57982_10032_1_802 ec57982_10032_1_428

@[reducible] noncomputable def ec57982_10032_1_1192 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_1123

@[reducible] noncomputable def ec57982_10032_1_1193 :
    Nat :=
  ec57982_10032_1_31 ec57982_10032_1_1132

@[reducible] noncomputable def ec57982_10032_1_1197 :
    Nat :=
  Nat.add ec57982_10032_1_639 ec57982_10032_1_836

@[reducible] noncomputable def ec57982_10032_1_1198 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_95

@[reducible] noncomputable def ec57982_10032_1_1199 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1189

@[reducible] noncomputable def ec57982_10032_1_1200 :
    Nat :=
  Nat.add ec57982_10032_1_580 ec57982_10032_1_890

@[reducible] noncomputable def ec57982_10032_1_1201 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_1162

@[reducible] noncomputable def ec57982_10032_1_1202 :
    Nat :=
  Nat.add ec57982_10032_1_674 ec57982_10032_1_827

@[reducible] noncomputable def ec57982_10032_1_1203 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_1162

@[reducible] noncomputable def ec57982_10032_1_1204 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_319

@[reducible] noncomputable def ec57982_10032_1_1205 :
    Nat :=
  Nat.mul (nat_lit 1) ec57982_10032_1_1186

@[reducible] noncomputable def ec57982_10032_1_1206 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_10032_1_1163

@[reducible] noncomputable def ec57982_10032_1_1207 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_1178

@[reducible] noncomputable def ec57982_10032_1_1208 :
    Nat :=
  Nat.mul (nat_lit 595) ec57982_10032_1_1186

@[reducible] noncomputable def ec57982_10032_1_1209 :
    Nat :=
  ec57982_10032_1_810 ec57982_10032_1_704

@[reducible] noncomputable def ec57982_10032_1_1210 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_319

@[reducible] noncomputable def ec57982_10032_1_1211 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_10032_1_1165

@[reducible] noncomputable def ec57982_10032_1_1212 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_344

@[reducible] noncomputable def ec57982_10032_1_1214 :
    Nat :=
  Nat.mul (nat_lit 7) ec57982_10032_1_1186

@[reducible] noncomputable def ec57982_10032_1_1215 :
    Nat :=
  Nat.add ec57982_10032_1_640 ec57982_10032_1_818

@[reducible] noncomputable def ec57982_10032_1_1216 :
    Nat :=
  ec57982_10032_1_811 ec57982_10032_1_704

@[reducible] noncomputable def ec57982_10032_1_1217 :
    Nat :=
  Nat.add ec57982_10032_1_654 ec57982_10032_1_843

@[reducible] noncomputable def ec57982_10032_1_1218 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_1166

@[reducible] noncomputable def ec57982_10032_1_1219 :
    Nat :=
  Nat.add ec57982_10032_1_691 ec57982_10032_1_798

@[reducible] noncomputable def ec57982_10032_1_1220 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_60

@[reducible] noncomputable def ec57982_10032_1_1221 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_95

@[reducible] noncomputable def ec57982_10032_1_1222 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_344

@[reducible] noncomputable def ec57982_10032_1_1223 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_60

@[reducible] noncomputable def ec57982_10032_1_1225 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6431483976844021680441610239)) ec57982_10032_1_1179

@[reducible] noncomputable def ec57982_10032_1_1226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 583888) ec57982_10032_1_201 ec57982_10032_1_1027

@[reducible] noncomputable def ec57982_10032_1_1228 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456790016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456790016) ec57982_10032_1_36) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456790016) ec57982_10032_1_36 (ec57982_10032_1_859 C) ec57982_10032_1_501

@[reducible] noncomputable def ec57982_10032_1_1229 :
    Nat :=
  Nat.add ec57982_10032_1_636 ec57982_10032_1_905

@[reducible] noncomputable def ec57982_10032_1_1231 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec57982_10032_1_47) :=
  fun (C : Nat) ↦ ec57982_10032_1_103 (ec57982_10032_1_859 C) ec57982_10032_1_478

@[reducible] noncomputable def ec57982_10032_1_1233 :
    Nat :=
  Nat.add ec57982_10032_1_753 ec57982_10032_1_780

@[reducible] noncomputable def ec57982_10032_1_1234 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_222

@[reducible] noncomputable def ec57982_10032_1_1235 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_526

@[reducible] noncomputable def ec57982_10032_1_1236 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_526

@[reducible] noncomputable def ec57982_10032_1_1237 :
    Nat :=
  ec57982_10032_1_810 ec57982_10032_1_746

@[reducible] noncomputable def ec57982_10032_1_1238 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_96

@[reducible] noncomputable def ec57982_10032_1_1241 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_520

@[reducible] noncomputable def ec57982_10032_1_1242 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_222

@[reducible] noncomputable def ec57982_10032_1_1244 :
    Nat :=
  ec57982_10032_1_811 ec57982_10032_1_746

@[reducible] noncomputable def ec57982_10032_1_1245 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_520

@[reducible] noncomputable def ec57982_10032_1_1246 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_96

@[reducible] noncomputable def ec57982_10032_1_1248 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 540427832052940799)) ec57982_10032_1_1201

@[reducible] noncomputable def ec57982_10032_1_1249 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_383

@[reducible] noncomputable def ec57982_10032_1_1250 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_179

@[reducible] noncomputable def ec57982_10032_1_1251 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_588

@[reducible] noncomputable def ec57982_10032_1_1252 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_383

@[reducible] noncomputable def ec57982_10032_1_1253 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_589

@[reducible] noncomputable def ec57982_10032_1_1254 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_179

@[reducible] noncomputable def ec57982_10032_1_1255 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_589

@[reducible] noncomputable def ec57982_10032_1_1256 :
    Nat :=
  Nat.mul (nat_lit 100) ec57982_10032_1_1245

@[reducible] noncomputable def ec57982_10032_1_1257 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_588

@[reducible] noncomputable def ec57982_10032_1_1258 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_1238

@[reducible] noncomputable def ec57982_10032_1_1261 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec57982_10032_1_1233

@[reducible] noncomputable def ec57982_10032_1_1262 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19410000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19410000) ec57982_10032_1_219) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19410000) ec57982_10032_1_219 ec57982_10032_1_76 ec57982_10032_1_1016

@[reducible] noncomputable def ec57982_10032_1_1263 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 680) ec57982_10032_1_131 ec57982_10032_1_1181

@[reducible] noncomputable def ec57982_10032_1_1267 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1253

@[reducible] noncomputable def ec57982_10032_1_1268 :
    Nat :=
  Nat.add ec57982_10032_1_912 ec57982_10032_1_745

@[reducible] noncomputable def ec57982_10032_1_1269 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_324

@[reducible] noncomputable def ec57982_10032_1_1271 :
    Nat :=
  Nat.add ec57982_10032_1_779 ec57982_10032_1_856

@[reducible] noncomputable def ec57982_10032_1_1272 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_537

@[reducible] noncomputable def ec57982_10032_1_1273 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_643

@[reducible] noncomputable def ec57982_10032_1_1274 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_643

@[reducible] noncomputable def ec57982_10032_1_1275 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_324

@[reducible] noncomputable def ec57982_10032_1_1276 :
    Nat :=
  ec57982_10032_1_1108 ec57982_10032_1_438

@[reducible] noncomputable def ec57982_10032_1_1277 :
    Nat :=
  Nat.add ec57982_10032_1_826 ec57982_10032_1_807

@[reducible] noncomputable def ec57982_10032_1_1278 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_680

@[reducible] noncomputable def ec57982_10032_1_1279 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_537

@[reducible] noncomputable def ec57982_10032_1_1280 :
    Nat :=
  Nat.add ec57982_10032_1_763 ec57982_10032_1_912

@[reducible] noncomputable def ec57982_10032_1_1281 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_680

@[reducible] noncomputable def ec57982_10032_1_1283 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec57982_10032_1_47) :=
  ec57982_10032_1_103 ec57982_10032_1_1012 ec57982_10032_1_478

@[reducible] noncomputable def ec57982_10032_1_1284 :
    Nat → Nat :=
  Nat.add ec57982_10032_1_1277

@[reducible] noncomputable def ec57982_10032_1_1285 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_701

@[reducible] noncomputable def ec57982_10032_1_1286 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_611

@[reducible] noncomputable def ec57982_10032_1_1287 :
    Nat :=
  Nat.add ec57982_10032_1_888 ec57982_10032_1_777

@[reducible] noncomputable def ec57982_10032_1_1288 :
    Nat :=
  Nat.add ec57982_10032_1_993 ec57982_10032_1_698

@[reducible] noncomputable def ec57982_10032_1_1289 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_509

@[reducible] noncomputable def ec57982_10032_1_1291 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_701

@[reducible] noncomputable def ec57982_10032_1_1292 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_611

@[reducible] noncomputable def ec57982_10032_1_1293 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_509

@[reducible] noncomputable def ec57982_10032_1_1294 :
    Nat :=
  Nat.add ec57982_10032_1_471 ec57982_10032_1_1118

@[reducible] noncomputable def ec57982_10032_1_1295 :
    Nat :=
  ec57982_10032_1_1108 ec57982_10032_1_550

@[reducible] noncomputable def ec57982_10032_1_1296 :
    Nat :=
  Nat.add ec57982_10032_1_822 ec57982_10032_1_829

@[reducible] noncomputable def ec57982_10032_1_1297 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_720

@[reducible] noncomputable def ec57982_10032_1_1299 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1273

@[reducible] noncomputable def ec57982_10032_1_1300 :
    Nat :=
  Nat.add ec57982_10032_1_1070 ec57982_10032_1_578

@[reducible] noncomputable def ec57982_10032_1_1301 :
    Nat :=
  Nat.add ec57982_10032_1_1084 ec57982_10032_1_603

@[reducible] noncomputable def ec57982_10032_1_1303 :
    Nat :=
  Nat.add ec57982_10032_1_813 ec57982_10032_1_846

@[reducible] noncomputable def ec57982_10032_1_1304 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ ec57982_10032_1_240 (ec57982_10032_1_1231 C)

@[reducible] noncomputable def ec57982_10032_1_1305 :
    Nat :=
  Nat.add ec57982_10032_1_984 ec57982_10032_1_697

@[reducible] noncomputable def ec57982_10032_1_1306 :
    Nat :=
  Nat.add ec57982_10032_1_590 ec57982_10032_1_1077

@[reducible] noncomputable def ec57982_10032_1_1307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec57982_10032_1_112) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec57982_10032_1_112 ec57982_10032_1_73 ec57982_10032_1_1172

@[reducible] noncomputable def ec57982_10032_1_1309 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 327674)) ec57982_10032_1_1280

@[reducible] noncomputable def ec57982_10032_1_1310 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_1271

@[reducible] noncomputable def ec57982_10032_1_1311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec57982_10032_1_122) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec57982_10032_1_122 ec57982_10032_1_72 ec57982_10032_1_1167

@[reducible] noncomputable def ec57982_10032_1_1312 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_605

@[reducible] noncomputable def ec57982_10032_1_1313 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1293

@[reducible] noncomputable def ec57982_10032_1_1314 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_605

@[reducible] noncomputable def ec57982_10032_1_1315 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_755

@[reducible] noncomputable def ec57982_10032_1_1316 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_638

@[reducible] noncomputable def ec57982_10032_1_1317 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_748

@[reducible] noncomputable def ec57982_10032_1_1318 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1291

@[reducible] noncomputable def ec57982_10032_1_1319 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_748

@[reducible] noncomputable def ec57982_10032_1_1320 :
    Nat :=
  Nat.add ec57982_10032_1_891 ec57982_10032_1_839

@[reducible] noncomputable def ec57982_10032_1_1321 :
    Nat :=
  Nat.add ec57982_10032_1_785 ec57982_10032_1_944

@[reducible] noncomputable def ec57982_10032_1_1322 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_638

@[reducible] noncomputable def ec57982_10032_1_1323 :
    Nat :=
  Nat.add ec57982_10032_1_1135 ec57982_10032_1_579

@[reducible] noncomputable def ec57982_10032_1_1324 :
    Nat :=
  Nat.add ec57982_10032_1_961 ec57982_10032_1_787

@[reducible] noncomputable def ec57982_10032_1_1325 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_755

@[reducible] noncomputable def ec57982_10032_1_1326 :
    Nat :=
  Nat.add ec57982_10032_1_837 ec57982_10032_1_875

@[reducible] noncomputable def ec57982_10032_1_1327 :
    Nat :=
  Nat.mul (nat_lit 163) ec57982_10032_1_1286

@[reducible] noncomputable def ec57982_10032_1_1328 :
    Nat :=
  Nat.add ec57982_10032_1_848 ec57982_10032_1_910

@[reducible] noncomputable def ec57982_10032_1_1329 :
    Nat :=
  ec57982_10032_1_635 ec57982_10032_1_1140

@[reducible] noncomputable def ec57982_10032_1_1330 :
    Nat :=
  ec57982_10032_1_44 ec57982_10032_1_1300

@[reducible] noncomputable def ec57982_10032_1_1331 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4194308) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4194308) ec57982_10032_1_47) :=
  fun (threshold : Real) ↦ ec57982_10032_1_103 (ec57982_10032_1_1109 threshold) ec57982_10032_1_478

@[reducible] noncomputable def ec57982_10032_1_1332 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 450359962737049599)) ec57982_10032_1_1303

@[reducible] noncomputable def ec57982_10032_1_1333 :
    Nat :=
  ec57982_10032_1_45 ec57982_10032_1_1305

@[reducible] noncomputable def ec57982_10032_1_1334 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec57982_10032_1_1306

@[reducible] noncomputable def ec57982_10032_1_1335 :
    Nat :=
  Nat.add ec57982_10032_1_1115 ec57982_10032_1_684

@[reducible] noncomputable def ec57982_10032_1_1336 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_712

@[reducible] noncomputable def ec57982_10032_1_1337 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_800

@[reducible] noncomputable def ec57982_10032_1_1338 :
    Nat :=
  Nat.add ec57982_10032_1_982 ec57982_10032_1_793

@[reducible] noncomputable def ec57982_10032_1_1339 :
    Nat :=
  Nat.add ec57982_10032_1_892 ec57982_10032_1_868

@[reducible] noncomputable def ec57982_10032_1_1340 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_675

@[reducible] noncomputable def ec57982_10032_1_1341 :
    Nat :=
  Nat.add ec57982_10032_1_937 ec57982_10032_1_824

@[reducible] noncomputable def ec57982_10032_1_1342 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_792

@[reducible] noncomputable def ec57982_10032_1_1343 :
    Nat :=
  Nat.add ec57982_10032_1_844 ec57982_10032_1_935

@[reducible] noncomputable def ec57982_10032_1_1344 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_712

@[reducible] noncomputable def ec57982_10032_1_1345 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5456790016) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5456790016) ec57982_10032_1_101) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5456790016) ec57982_10032_1_101 ec57982_10032_1_75 (ec57982_10032_1_1228 C)

@[reducible] noncomputable def ec57982_10032_1_1346 :
    Nat :=
  ec57982_10032_1_687 ec57982_10032_1_1141

@[reducible] noncomputable def ec57982_10032_1_1347 :
    Nat :=
  Nat.add ec57982_10032_1_1113 ec57982_10032_1_686

@[reducible] noncomputable def ec57982_10032_1_1348 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_675

@[reducible] noncomputable def ec57982_10032_1_1349 :
    Nat :=
  Nat.add ec57982_10032_1_805 ec57982_10032_1_980

@[reducible] noncomputable def ec57982_10032_1_1350 :
    Nat :=
  Nat.mul (nat_lit 60) ec57982_10032_1_1325

@[reducible] noncomputable def ec57982_10032_1_1351 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1314

@[reducible] noncomputable def ec57982_10032_1_1352 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_800

@[reducible] noncomputable def ec57982_10032_1_1353 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_792

@[reducible] noncomputable def ec57982_10032_1_1354 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1326

@[reducible] noncomputable def ec57982_10032_1_1355 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 32)) ec57982_10032_1_1320

@[reducible] noncomputable def ec57982_10032_1_1356 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec57982_10032_1_126) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec57982_10032_1_126 ec57982_10032_1_802 ec57982_10032_1_860

@[reducible] noncomputable def ec57982_10032_1_1357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 384371280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) ec57982_10032_1_115) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 384371280) ec57982_10032_1_115 ec57982_10032_1_802 ec57982_10032_1_862

@[reducible] noncomputable def ec57982_10032_1_1358 :
    Nat :=
  ec57982_10032_1_42 ec57982_10032_1_1321

@[reducible] noncomputable def ec57982_10032_1_1359 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 319999)) ec57982_10032_1_1323

@[reducible] noncomputable def ec57982_10032_1_1360 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_834

@[reducible] noncomputable def ec57982_10032_1_1361 :
    Nat :=
  Nat.add ec57982_10032_1_845 ec57982_10032_1_997

@[reducible] noncomputable def ec57982_10032_1_1362 :
    Nat :=
  Nat.add ec57982_10032_1_873 ec57982_10032_1_955

@[reducible] noncomputable def ec57982_10032_1_1364 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_854

@[reducible] noncomputable def ec57982_10032_1_1365 :
    Nat :=
  Nat.add ec57982_10032_1_734 ec57982_10032_1_1110

@[reducible] noncomputable def ec57982_10032_1_1366 :
    Nat :=
  Nat.add ec57982_10032_1_878 ec57982_10032_1_936

@[reducible] noncomputable def ec57982_10032_1_1367 :
    Nat :=
  Nat.mul (nat_lit 15) ec57982_10032_1_1344

@[reducible] noncomputable def ec57982_10032_1_1368 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_702

@[reducible] noncomputable def ec57982_10032_1_1369 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_702

@[reducible] noncomputable def ec57982_10032_1_1370 :
    Nat :=
  Nat.add ec57982_10032_1_874 ec57982_10032_1_951

@[reducible] noncomputable def ec57982_10032_1_1371 :
    Nat :=
  Nat.add ec57982_10032_1_732 ec57982_10032_1_1112

@[reducible] noncomputable def ec57982_10032_1_1372 :
    Nat :=
  Nat.add ec57982_10032_1_975 ec57982_10032_1_824

@[reducible] noncomputable def ec57982_10032_1_1374 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_834

@[reducible] noncomputable def ec57982_10032_1_1375 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec57982_10032_1_240 ec57982_10032_1_1283

@[reducible] noncomputable def ec57982_10032_1_1377 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_764

@[reducible] noncomputable def ec57982_10032_1_1378 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_764

@[reducible] noncomputable def ec57982_10032_1_1379 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_854

@[reducible] noncomputable def ec57982_10032_1_1380 :
    Nat :=
  Nat.add ec57982_10032_1_925 ec57982_10032_1_931

@[reducible] noncomputable def ec57982_10032_1_1381 :
    Nat :=
  ec57982_10032_1_30 ec57982_10032_1_1339

@[reducible] noncomputable def ec57982_10032_1_1382 :
    Nat :=
  Nat.add ec57982_10032_1_920 ec57982_10032_1_942

@[reducible] noncomputable def ec57982_10032_1_1383 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 499)) ec57982_10032_1_1349

@[reducible] noncomputable def ec57982_10032_1_1384 :
    Nat :=
  Nat.add ec57982_10032_1_916 ec57982_10032_1_940

@[reducible] noncomputable def ec57982_10032_1_1385 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_907

@[reducible] noncomputable def ec57982_10032_1_1386 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_906

@[reducible] noncomputable def ec57982_10032_1_1388 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_799

@[reducible] noncomputable def ec57982_10032_1_1389 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_799

@[reducible] noncomputable def ec57982_10032_1_1390 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_907

@[reducible] noncomputable def ec57982_10032_1_1391 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_751

@[reducible] noncomputable def ec57982_10032_1_1392 :
    Nat :=
  Nat.add ec57982_10032_1_941 ec57982_10032_1_939

@[reducible] noncomputable def ec57982_10032_1_1394 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19410000) ec57982_10032_1_329 ec57982_10032_1_1262

@[reducible] noncomputable def ec57982_10032_1_1396 :
    Nat :=
  Nat.mul (nat_lit 60) ec57982_10032_1_1364

@[reducible] noncomputable def ec57982_10032_1_1398 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_751

@[reducible] noncomputable def ec57982_10032_1_1399 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_906

@[reducible] noncomputable def ec57982_10032_1_1400 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2928672767)) ec57982_10032_1_1362

@[reducible] noncomputable def ec57982_10032_1_1402 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 299)) ec57982_10032_1_1361

@[reducible] noncomputable def ec57982_10032_1_1407 :
    Nat :=
  Nat.add ec57982_10032_1_1004 ec57982_10032_1_952

@[reducible] noncomputable def ec57982_10032_1_1409 :
    Nat :=
  ec57982_10032_1_1011 ec57982_10032_1_949

@[reducible] noncomputable def ec57982_10032_1_1410 :
    Nat :=
  Nat.add ec57982_10032_1_1031 ec57982_10032_1_911

@[reducible] noncomputable def ec57982_10032_1_1413 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (threshold : Real) ↦ ec57982_10032_1_240 (ec57982_10032_1_1331 threshold)

@[reducible] noncomputable def ec57982_10032_1_1415 :
    Nat :=
  Nat.add ec57982_10032_1_945 ec57982_10032_1_1003

@[reducible] noncomputable def ec57982_10032_1_1416 :
    Nat :=
  Nat.mul (nat_lit 256) ec57982_10032_1_1389

@[reducible] noncomputable def ec57982_10032_1_1417 :
    Nat :=
  ec57982_10032_1_1009 ec57982_10032_1_949

@[reducible] noncomputable def ec57982_10032_1_1419 :
    Nat :=
  Nat.add ec57982_10032_1_893 ec57982_10032_1_1051

@[reducible] noncomputable def ec57982_10032_1_1420 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec57982_10032_1_170 ec57982_10032_1_1307

@[reducible] noncomputable def ec57982_10032_1_1421 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_782

@[reducible] noncomputable def ec57982_10032_1_1422 :
    Nat :=
  Nat.add ec57982_10032_1_1023 ec57982_10032_1_899

@[reducible] noncomputable def ec57982_10032_1_1425 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_849

@[reducible] noncomputable def ec57982_10032_1_1426 :
    Nat :=
  ec57982_10032_1_1010 ec57982_10032_1_943

@[reducible] noncomputable def ec57982_10032_1_1427 :
    Nat :=
  Nat.add ec57982_10032_1_1042 ec57982_10032_1_866

@[reducible] noncomputable def ec57982_10032_1_1428 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_782

@[reducible] noncomputable def ec57982_10032_1_1430 :
    Nat :=
  Nat.add ec57982_10032_1_986 ec57982_10032_1_928

@[reducible] noncomputable def ec57982_10032_1_1434 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_849

@[reducible] noncomputable def ec57982_10032_1_1435 :
    Nat :=
  ec57982_10032_1_1007 ec57982_10032_1_943

@[reducible] noncomputable def ec57982_10032_1_1436 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec57982_10032_1_202 ec57982_10032_1_1311

@[reducible] noncomputable def ec57982_10032_1_1437 :
    Nat :=
  Nat.mul (nat_lit 4) ec57982_10032_1_1388

@[reducible] noncomputable def ec57982_10032_1_1438 :
    Nat :=
  Nat.add ec57982_10032_1_959 ec57982_10032_1_979

@[reducible] noncomputable def ec57982_10032_1_1439 :
    Nat :=
  ec57982_10032_1_1058 ec57982_10032_1_902

@[reducible] noncomputable def ec57982_10032_1_1445 :
    Nat :=
  Nat.add ec57982_10032_1_1168 ec57982_10032_1_778

@[reducible] noncomputable def ec57982_10032_1_1446 :
    Nat :=
  Nat.add ec57982_10032_1_872 ec57982_10032_1_1083

@[reducible] noncomputable def ec57982_10032_1_1447 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_851

@[reducible] noncomputable def ec57982_10032_1_1448 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_1435

@[reducible] noncomputable def ec57982_10032_1_1450 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_883

@[reducible] noncomputable def ec57982_10032_1_1451 :
    Nat :=
  Nat.add ec57982_10032_1_869 ec57982_10032_1_1069

@[reducible] noncomputable def ec57982_10032_1_1452 :
    Nat :=
  Nat.add ec57982_10032_1_880 ec57982_10032_1_1071

@[reducible] noncomputable def ec57982_10032_1_1453 :
    Nat :=
  Nat.add ec57982_10032_1_1025 ec57982_10032_1_953

@[reducible] noncomputable def ec57982_10032_1_1454 :
    Nat :=
  Nat.mul (nat_lit 4) ec57982_10032_1_1425

@[reducible] noncomputable def ec57982_10032_1_1455 :
    Nat :=
  Nat.add ec57982_10032_1_1049 ec57982_10032_1_950

@[reducible] noncomputable def ec57982_10032_1_1456 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57982_10032_1_1417

@[reducible] noncomputable def ec57982_10032_1_1457 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_883

@[reducible] noncomputable def ec57982_10032_1_1458 :
    Nat :=
  ec57982_10032_1_1058 ec57982_10032_1_933

@[reducible] noncomputable def ec57982_10032_1_1459 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_851

@[reducible] noncomputable def ec57982_10032_1_1460 :
    Nat :=
  Nat.add ec57982_10032_1_1164 ec57982_10032_1_784

@[reducible] noncomputable def ec57982_10032_1_1461 :
    Nat :=
  Nat.add ec57982_10032_1_1035 ec57982_10032_1_946

@[reducible] noncomputable def ec57982_10032_1_1462 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5456790016) ec57982_10032_1_189 (ec57982_10032_1_1345 C)

@[reducible] noncomputable def ec57982_10032_1_1464 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 832) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 832) ec57982_10032_1_172) :=
  fun (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 832) ec57982_10032_1_172 (ec57982_10032_1_690 C) (ec57982_10032_1_1136 C)

@[reducible] noncomputable def ec57982_10032_1_1466 :
    Nat :=
  ec57982_10032_1_68 ec57982_10032_1_1438

@[reducible] noncomputable def ec57982_10032_1_1468 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_1430

@[reducible] noncomputable def ec57982_10032_1_1470 :
    Nat :=
  ec57982_10032_1_11 ec57982_10032_1_1415

@[reducible] noncomputable def ec57982_10032_1_1471 :
    Nat :=
  ec57982_10032_1_30 ec57982_10032_1_1419

@[reducible] noncomputable def ec57982_10032_1_1472 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_958

@[reducible] noncomputable def ec57982_10032_1_1474 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_896

@[reducible] noncomputable def ec57982_10032_1_1476 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_958

@[reducible] noncomputable def ec57982_10032_1_1478 :
    Nat :=
  Nat.add ec57982_10032_1_1105 ec57982_10032_1_960

@[reducible] noncomputable def ec57982_10032_1_1479 :
    Nat :=
  Nat.add ec57982_10032_1_1106 ec57982_10032_1_963

@[reducible] noncomputable def ec57982_10032_1_1480 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_896

@[reducible] noncomputable def ec57982_10032_1_1481 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1461

@[reducible] noncomputable def ec57982_10032_1_1482 :
    Nat :=
  ec57982_10032_1_16 ec57982_10032_1_1446

@[reducible] noncomputable def ec57982_10032_1_1483 :
    Nat :=
  ec57982_10032_1_48 ec57982_10032_1_1448

@[reducible] noncomputable def ec57982_10032_1_1484 :
    Nat :=
  ec57982_10032_1_71 ec57982_10032_1_1451

@[reducible] noncomputable def ec57982_10032_1_1485 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 234881023)) ec57982_10032_1_1452

@[reducible] noncomputable def ec57982_10032_1_1486 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1455

@[reducible] noncomputable def ec57982_10032_1_1487 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_932

@[reducible] noncomputable def ec57982_10032_1_1488 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_994

@[reducible] noncomputable def ec57982_10032_1_1489 :
    Nat :=
  ec57982_10032_1_735 ec57982_10032_1_1276

@[reducible] noncomputable def ec57982_10032_1_1490 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57982_10032_1_1472

@[reducible] noncomputable def ec57982_10032_1_1491 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_10032_1_1474

@[reducible] noncomputable def ec57982_10032_1_1492 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_932

@[reducible] noncomputable def ec57982_10032_1_1493 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec57982_10032_1_109) :=
  ec57982_10032_1_200 ec57982_10032_1_788 ec57982_10032_1_1147

@[reducible] noncomputable def ec57982_10032_1_1494 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_994

@[reducible] noncomputable def ec57982_10032_1_1495 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec57982_10032_1_1478

@[reducible] noncomputable def ec57982_10032_1_1496 :
    Nat :=
  Nat.add ec57982_10032_1_977 ec57982_10032_1_1130

@[reducible] noncomputable def ec57982_10032_1_1497 :
    Nat :=
  ec57982_10032_1_687 ec57982_10032_1_1329

@[reducible] noncomputable def ec57982_10032_1_1498 :
    Nat :=
  Nat.add ec57982_10032_1_1074 ec57982_10032_1_1024

@[reducible] noncomputable def ec57982_10032_1_1499 :
    Nat :=
  ec57982_10032_1_1114 ec57982_10032_1_1018

@[reducible] noncomputable def ec57982_10032_1_1500 :
    Nat :=
  ec57982_10032_1_735 ec57982_10032_1_1295

@[reducible] noncomputable def ec57982_10032_1_1501 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_976

@[reducible] noncomputable def ec57982_10032_1_1502 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_976

@[reducible] noncomputable def ec57982_10032_1_1503 :
    Nat :=
  ec57982_10032_1_1116 ec57982_10032_1_1018

@[reducible] noncomputable def ec57982_10032_1_1504 :
    Nat :=
  ec57982_10032_1_46 ec57982_10032_1_1491

@[reducible] noncomputable def ec57982_10032_1_1505 :
    Nat :=
  Nat.add ec57982_10032_1_1063 ec57982_10032_1_1107

@[reducible] noncomputable def ec57982_10032_1_1506 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_10032_1_1503

@[reducible] noncomputable def ec57982_10032_1_1507 :
    Nat :=
  Nat.add ec57982_10032_1_1103 ec57982_10032_1_1097

@[reducible] noncomputable def ec57982_10032_1_1508 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_1038

@[reducible] noncomputable def ec57982_10032_1_1509 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_1038

@[reducible] noncomputable def ec57982_10032_1_1510 :
    Nat :=
  Nat.add ec57982_10032_1_809 ec57982_10032_1_1261

@[reducible] noncomputable def ec57982_10032_1_1511 :
    Nat :=
  Nat.add ec57982_10032_1_739 ec57982_10032_1_1287

@[reducible] noncomputable def ec57982_10032_1_1512 :
    Nat :=
  Nat.add ec57982_10032_1_682 ec57982_10032_1_1330

@[reducible] noncomputable def ec57982_10032_1_1513 :
    Nat :=
  Nat.add ec57982_10032_1_971 ec57982_10032_1_1202

@[reducible] noncomputable def ec57982_10032_1_1514 :
    Nat :=
  Nat.add ec57982_10032_1_970 ec57982_10032_1_1197

@[reducible] noncomputable def ec57982_10032_1_1515 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1498

@[reducible] noncomputable def ec57982_10032_1_1516 :
    Nat :=
  Nat.add ec57982_10032_1_1029 ec57982_10032_1_1175

@[reducible] noncomputable def ec57982_10032_1_1517 :
    Nat :=
  ec57982_10032_1_1156 ec57982_10032_1_1101

@[reducible] noncomputable def ec57982_10032_1_1518 :
    Nat :=
  ec57982_10032_1_1158 ec57982_10032_1_1101

@[reducible] noncomputable def ec57982_10032_1_1519 :
    Nat :=
  Nat.add ec57982_10032_1_1080 ec57982_10032_1_1144

@[reducible] noncomputable def ec57982_10032_1_1520 :
    Nat :=
  Nat.add ec57982_10032_1_1143 ec57982_10032_1_1102

@[reducible] noncomputable def ec57982_10032_1_1521 :
    Nat :=
  Nat.add ec57982_10032_1_1119 ec57982_10032_1_1104

@[reducible] noncomputable def ec57982_10032_1_1522 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_1511

@[reducible] noncomputable def ec57982_10032_1_1523 :
    Nat :=
  ec57982_10032_1_1284 ec57982_10032_1_865

@[reducible] noncomputable def ec57982_10032_1_1524 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 49517601571415210995963920383)) ec57982_10032_1_1507

@[reducible] noncomputable def ec57982_10032_1_1525 :
    Nat :=
  Nat.add ec57982_10032_1_1169 ec57982_10032_1_1072

@[reducible] noncomputable def ec57982_10032_1_1526 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 832) ec57982_10032_1_397 (ec57982_10032_1_1464 C)

@[reducible] noncomputable def ec57982_10032_1_1528 :
    Nat :=
  Nat.mul (nat_lit 60) ec57982_10032_1_1518

@[reducible] noncomputable def ec57982_10032_1_1530 :
    Nat :=
  Nat.add ec57982_10032_1_1082 ec57982_10032_1_1183

@[reducible] noncomputable def ec57982_10032_1_1532 :
    Nat :=
  Nat.add ec57982_10032_1_1091 ec57982_10032_1_1176

@[reducible] noncomputable def ec57982_10032_1_1533 :
    Nat :=
  Nat.add ec57982_10032_1_1092 ec57982_10032_1_1171

@[reducible] noncomputable def ec57982_10032_1_1535 :
    Nat :=
  Nat.add ec57982_10032_1_1160 ec57982_10032_1_1085

@[reducible] noncomputable def ec57982_10032_1_1536 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16)) ec57982_10032_1_1519

@[reducible] noncomputable def ec57982_10032_1_1540 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_91) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) ec57982_10032_1_91 ec57982_10032_1_1012 ec57982_10032_1_1124

@[reducible] noncomputable def ec57982_10032_1_1542 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1516

@[reducible] noncomputable def ec57982_10032_1_1546 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12582916) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12582916) ec57982_10032_1_109) :=
  ec57982_10032_1_200 ec57982_10032_1_1012 ec57982_10032_1_1147

@[reducible] noncomputable def ec57982_10032_1_1549 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec57982_10032_1_371 ec57982_10032_1_1493

@[reducible] noncomputable def ec57982_10032_1_1550 :
    Nat :=
  Nat.add ec57982_10032_1_1145 ec57982_10032_1_1185

@[reducible] noncomputable def ec57982_10032_1_1553 :
    Nat :=
  Nat.add ec57982_10032_1_1338 ec57982_10032_1_783

@[reducible] noncomputable def ec57982_10032_1_1554 :
    Nat :=
  Nat.add ec57982_10032_1_1122 ec57982_10032_1_1180

@[reducible] noncomputable def ec57982_10032_1_1555 :
    Nat :=
  Nat.add ec57982_10032_1_791 ec57982_10032_1_1343

@[reducible] noncomputable def ec57982_10032_1_1558 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1525

@[reducible] noncomputable def ec57982_10032_1_1559 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12320767)) ec57982_10032_1_1532

@[reducible] noncomputable def ec57982_10032_1_1560 :
    Nat :=
  ec57982_10032_1_42 ec57982_10032_1_1535

@[reducible] noncomputable def ec57982_10032_1_1561 :
    Nat :=
  Nat.add ec57982_10032_1_954 ec57982_10032_1_1288

@[reducible] noncomputable def ec57982_10032_1_1563 :
    Nat :=
  Nat.add ec57982_10032_1_1125 ec57982_10032_1_1210

@[reducible] noncomputable def ec57982_10032_1_1564 :
    Nat :=
  Nat.add ec57982_10032_1_1211 ec57982_10032_1_1131

@[reducible] noncomputable def ec57982_10032_1_1565 :
    Nat :=
  Nat.add ec57982_10032_1_1241 ec57982_10032_1_1102

@[reducible] noncomputable def ec57982_10032_1_1566 :
    Nat :=
  Nat.add ec57982_10032_1_1237 ec57982_10032_1_1098

@[reducible] noncomputable def ec57982_10032_1_1567 :
    Nat :=
  Nat.add ec57982_10032_1_978 ec57982_10032_1_1268

@[reducible] noncomputable def ec57982_10032_1_1568 :
    Nat :=
  ec57982_10032_1_56 ec57982_10032_1_1553

@[reducible] noncomputable def ec57982_10032_1_1569 :
    Nat :=
  ec57982_10032_1_2 ec57982_10032_1_1550

@[reducible] noncomputable def ec57982_10032_1_1570 :
    Nat :=
  ec57982_10032_1_56 ec57982_10032_1_1555

@[reducible] noncomputable def ec57982_10032_1_1571 :
    Nat :=
  Nat.add ec57982_10032_1_1207 ec57982_10032_1_1187

@[reducible] noncomputable def ec57982_10032_1_1572 :
    Nat :=
  Nat.add ec57982_10032_1_1255 ec57982_10032_1_1102

@[reducible] noncomputable def ec57982_10032_1_1573 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20919091199)) ec57982_10032_1_1564

@[reducible] noncomputable def ec57982_10032_1_1574 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 47223664828696452136958)) ec57982_10032_1_1563

@[reducible] noncomputable def ec57982_10032_1_1575 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4)) ec57982_10032_1_1567

@[reducible] noncomputable def ec57982_10032_1_1576 :
    Nat :=
  ec57982_10032_1_68 ec57982_10032_1_1566

@[reducible] noncomputable def ec57982_10032_1_1577 :
    Nat :=
  Nat.add ec57982_10032_1_1328 ec57982_10032_1_981

@[reducible] noncomputable def ec57982_10032_1_1578 :
    Nat :=
  Nat.add ec57982_10032_1_1192 ec57982_10032_1_1236

@[reducible] noncomputable def ec57982_10032_1_1579 :
    Nat :=
  Nat.add ec57982_10032_1_1218 ec57982_10032_1_1210

@[reducible] noncomputable def ec57982_10032_1_1580 :
    Nat :=
  Nat.add ec57982_10032_1_1047 ec57982_10032_1_1296

@[reducible] noncomputable def ec57982_10032_1_1581 :
    Nat :=
  Nat.add ec57982_10032_1_1026 ec57982_10032_1_1301

@[reducible] noncomputable def ec57982_10032_1_1582 :
    Nat :=
  Nat.add ec57982_10032_1_921 ec57982_10032_1_1355

@[reducible] noncomputable def ec57982_10032_1_1583 :
    Nat :=
  Nat.add ec57982_10032_1_1198 ec57982_10032_1_1214

@[reducible] noncomputable def ec57982_10032_1_1584 :
    Nat :=
  Nat.add ec57982_10032_1_1334 ec57982_10032_1_1000

@[reducible] noncomputable def ec57982_10032_1_1585 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11126783)) ec57982_10032_1_1571

@[reducible] noncomputable def ec57982_10032_1_1587 :
    Nat :=
  Nat.add ec57982_10032_1_1206 ec57982_10032_1_1246

@[reducible] noncomputable def ec57982_10032_1_1589 :
    Nat :=
  Nat.add ec57982_10032_1_1216 ec57982_10032_1_1244

@[reducible] noncomputable def ec57982_10032_1_1592 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec57982_10032_1_371 ec57982_10032_1_1546

@[reducible] noncomputable def ec57982_10032_1_1595 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1580

@[reducible] noncomputable def ec57982_10032_1_1596 :
    Nat :=
  ec57982_10032_1_56 ec57982_10032_1_1577

@[reducible] noncomputable def ec57982_10032_1_1597 :
    Nat :=
  Nat.add ec57982_10032_1_1019 ec57982_10032_1_1341

@[reducible] noncomputable def ec57982_10032_1_1598 :
    Nat :=
  Nat.add ec57982_10032_1_1065 ec57982_10032_1_1333

@[reducible] noncomputable def ec57982_10032_1_1600 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 270215977642229759)) ec57982_10032_1_1587

@[reducible] noncomputable def ec57982_10032_1_1601 :
    Nat :=
  Nat.add ec57982_10032_1_1453 ec57982_10032_1_867

@[reducible] noncomputable def ec57982_10032_1_1602 :
    Nat :=
  Nat.add ec57982_10032_1_1078 ec57982_10032_1_1353

@[reducible] noncomputable def ec57982_10032_1_1603 :
    Nat :=
  Nat.add ec57982_10032_1_1170 ec57982_10032_1_1292

@[reducible] noncomputable def ec57982_10032_1_1604 :
    Nat :=
  Nat.add ec57982_10032_1_966 ec57982_10032_1_1400

@[reducible] noncomputable def ec57982_10032_1_1605 :
    Nat :=
  Nat.add ec57982_10032_1_1235 ec57982_10032_1_1257

@[reducible] noncomputable def ec57982_10032_1_1606 :
    Nat :=
  Nat.add ec57982_10032_1_889 ec57982_10032_1_1458

@[reducible] noncomputable def ec57982_10032_1_1607 :
    Nat :=
  Nat.add ec57982_10032_1_1204 ec57982_10032_1_1274

@[reducible] noncomputable def ec57982_10032_1_1608 :
    Nat :=
  Nat.add ec57982_10032_1_1269 ec57982_10032_1_1203

@[reducible] noncomputable def ec57982_10032_1_1609 :
    Nat :=
  Nat.add ec57982_10032_1_1272 ec57982_10032_1_1205

@[reducible] noncomputable def ec57982_10032_1_1610 :
    Nat :=
  Nat.add ec57982_10032_1_1212 ec57982_10032_1_1281

@[reducible] noncomputable def ec57982_10032_1_1611 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1597

@[reducible] noncomputable def ec57982_10032_1_1612 :
    Nat :=
  Nat.add ec57982_10032_1_1366 ec57982_10032_1_1088

@[reducible] noncomputable def ec57982_10032_1_1614 :
    Nat :=
  Nat.add ec57982_10032_1_1258 ec57982_10032_1_1254

@[reducible] noncomputable def ec57982_10032_1_1615 :
    Nat :=
  Nat.add ec57982_10032_1_1289 ec57982_10032_1_1203

@[reducible] noncomputable def ec57982_10032_1_1616 :
    Nat :=
  Nat.add ec57982_10032_1_1087 ec57982_10032_1_1372

@[reducible] noncomputable def ec57982_10032_1_1617 :
    Nat :=
  Nat.add ec57982_10032_1_1219 ec57982_10032_1_1310

@[reducible] noncomputable def ec57982_10032_1_1618 :
    Nat :=
  ec57982_10032_1_31 ec57982_10032_1_1602

@[reducible] noncomputable def ec57982_10032_1_1619 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_1601

@[reducible] noncomputable def ec57982_10032_1_1620 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 47223664828696452136959)) ec57982_10032_1_1607

@[reducible] noncomputable def ec57982_10032_1_1621 :
    Nat :=
  ec57982_10032_1_11 ec57982_10032_1_1606

@[reducible] noncomputable def ec57982_10032_1_1622 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 348651444)) ec57982_10032_1_1603

@[reducible] noncomputable def ec57982_10032_1_1623 :
    Nat :=
  Nat.add ec57982_10032_1_1342 ec57982_10032_1_1189

@[reducible] noncomputable def ec57982_10032_1_1624 :
    Nat :=
  Nat.add ec57982_10032_1_1123 ec57982_10032_1_1360

@[reducible] noncomputable def ec57982_10032_1_1625 :
    Nat :=
  Nat.add ec57982_10032_1_1153 ec57982_10032_1_1359

@[reducible] noncomputable def ec57982_10032_1_1626 :
    Nat :=
  Nat.add ec57982_10032_1_1390 ec57982_10032_1_1104

@[reducible] noncomputable def ec57982_10032_1_1628 :
    Nat :=
  Nat.add ec57982_10032_1_1234 ec57982_10032_1_1292

@[reducible] noncomputable def ec57982_10032_1_1629 :
    Nat :=
  ec57982_10032_1_67 ec57982_10032_1_1614

@[reducible] noncomputable def ec57982_10032_1_1630 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6553599)) ec57982_10032_1_1616

@[reducible] noncomputable def ec57982_10032_1_1631 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1612

@[reducible] noncomputable def ec57982_10032_1_1632 :
    Nat :=
  Nat.add ec57982_10032_1_1096 ec57982_10032_1_1422

@[reducible] noncomputable def ec57982_10032_1_1633 :
    Nat :=
  Nat.add ec57982_10032_1_1370 ec57982_10032_1_1177

@[reducible] noncomputable def ec57982_10032_1_1634 :
    Nat :=
  Nat.add ec57982_10032_1_1223 ec57982_10032_1_1348

@[reducible] noncomputable def ec57982_10032_1_1636 :
    Nat :=
  ec57982_10032_1_61 ec57982_10032_1_1628

@[reducible] noncomputable def ec57982_10032_1_1637 :
    Nat :=
  Nat.add ec57982_10032_1_865 ec57982_10032_1_1515

@[reducible] noncomputable def ec57982_10032_1_1638 :
    Nat :=
  Nat.add ec57982_10032_1_1278 ec57982_10032_1_1297

@[reducible] noncomputable def ec57982_10032_1_1639 :
    Nat :=
  Nat.add ec57982_10032_1_1316 ec57982_10032_1_1252

@[reducible] noncomputable def ec57982_10032_1_1640 :
    Nat :=
  Nat.add ec57982_10032_1_1250 ec57982_10032_1_1312

@[reducible] noncomputable def ec57982_10032_1_1641 :
    Nat :=
  Nat.add ec57982_10032_1_1256 ec57982_10032_1_1319

@[reducible] noncomputable def ec57982_10032_1_1642 :
    Nat :=
  Nat.add ec57982_10032_1_1146 ec57982_10032_1_1410

@[reducible] noncomputable def ec57982_10032_1_1643 :
    Nat :=
  Nat.add ec57982_10032_1_1149 ec57982_10032_1_1439

@[reducible] noncomputable def ec57982_10032_1_1644 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1632

@[reducible] noncomputable def ec57982_10032_1_1645 :
    Nat :=
  ec57982_10032_1_6 ec57982_10032_1_1633

@[reducible] noncomputable def ec57982_10032_1_1646 :
    Nat :=
  Nat.add ec57982_10032_1_1460 ec57982_10032_1_1121

@[reducible] noncomputable def ec57982_10032_1_1647 :
    Nat :=
  Nat.add ec57982_10032_1_1434 ec57982_10032_1_1186

@[reducible] noncomputable def ec57982_10032_1_1648 :
    Nat :=
  Nat.add ec57982_10032_1_1184 ec57982_10032_1_1427

@[reducible] noncomputable def ec57982_10032_1_1649 :
    Nat :=
  Nat.add ec57982_10032_1_1350 ec57982_10032_1_1251

@[reducible] noncomputable def ec57982_10032_1_1650 :
    Nat :=
  Nat.add ec57982_10032_1_1126 ec57982_10032_1_1445

@[reducible] noncomputable def ec57982_10032_1_1651 :
    Nat :=
  ec57982_10032_1_67 ec57982_10032_1_1640

@[reducible] noncomputable def ec57982_10032_1_1652 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3583)) ec57982_10032_1_1643

@[reducible] noncomputable def ec57982_10032_1_1653 :
    Nat :=
  ec57982_10032_1_38 ec57982_10032_1_1641

@[reducible] noncomputable def ec57982_10032_1_1654 :
    Nat :=
  ec57982_10032_1_50 ec57982_10032_1_1639

@[reducible] noncomputable def ec57982_10032_1_1655 :
    Nat :=
  ec57982_10032_1_42 ec57982_10032_1_1642

@[reducible] noncomputable def ec57982_10032_1_1656 :
    Nat :=
  Nat.add ec57982_10032_1_1416 ec57982_10032_1_1208

@[reducible] noncomputable def ec57982_10032_1_1657 :
    Nat :=
  Nat.add ec57982_10032_1_1421 ec57982_10032_1_1220

@[reducible] noncomputable def ec57982_10032_1_1658 :
    Nat :=
  Nat.add ec57982_10032_1_990 ec57982_10032_1_1512

@[reducible] noncomputable def ec57982_10032_1_1659 :
    Nat :=
  Nat.add ec57982_10032_1_1245 ec57982_10032_1_1399

@[reducible] noncomputable def ec57982_10032_1_1660 :
    Nat :=
  ec57982_10032_1_42 ec57982_10032_1_1650

@[reducible] noncomputable def ec57982_10032_1_1661 :
    Nat :=
  Nat.add ec57982_10032_1_1533 ec57982_10032_1_917

@[reducible] noncomputable def ec57982_10032_1_1662 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 157286399)) ec57982_10032_1_1647

@[reducible] noncomputable def ec57982_10032_1_1663 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 319199)) ec57982_10032_1_1648

@[reducible] noncomputable def ec57982_10032_1_1664 :
    Nat :=
  Nat.add ec57982_10032_1_1275 ec57982_10032_1_1369

@[reducible] noncomputable def ec57982_10032_1_1665 :
    Nat :=
  Nat.add ec57982_10032_1_1479 ec57982_10032_1_1161

@[reducible] noncomputable def ec57982_10032_1_1666 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 614399)) ec57982_10032_1_1656

@[reducible] noncomputable def ec57982_10032_1_1667 :
    Nat :=
  Nat.add ec57982_10032_1_972 ec57982_10032_1_1530

@[reducible] noncomputable def ec57982_10032_1_1668 :
    Nat :=
  Nat.add ec57982_10032_1_1317 ec57982_10032_1_1337

@[reducible] noncomputable def ec57982_10032_1_1669 :
    Nat :=
  Nat.add ec57982_10032_1_1336 ec57982_10032_1_1322

@[reducible] noncomputable def ec57982_10032_1_1670 :
    Nat :=
  ec57982_10032_1_16 ec57982_10032_1_1665

@[reducible] noncomputable def ec57982_10032_1_1672 :
    Nat :=
  Nat.add ec57982_10032_1_968 ec57982_10032_1_1560

@[reducible] noncomputable def ec57982_10032_1_1673 :
    Nat :=
  Nat.add ec57982_10032_1_1327 ec57982_10032_1_1367

@[reducible] noncomputable def ec57982_10032_1_1674 :
    Nat :=
  ec57982_10032_1_50 ec57982_10032_1_1669

@[reducible] noncomputable def ec57982_10032_1_1675 :
    Nat :=
  Nat.add ec57982_10032_1_1490 ec57982_10032_1_1242

@[reducible] noncomputable def ec57982_10032_1_1676 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2621439)) ec57982_10032_1_1673

@[reducible] noncomputable def ec57982_10032_1_1677 :
    Nat :=
  Nat.add ec57982_10032_1_1396 ec57982_10032_1_1352

@[reducible] noncomputable def ec57982_10032_1_1678 :
    Nat :=
  Nat.add ec57982_10032_1_1554 ec57982_10032_1_1081

@[reducible] noncomputable def ec57982_10032_1_1679 :
    Nat :=
  ec57982_10032_1_61 ec57982_10032_1_1675

@[reducible] noncomputable def ec57982_10032_1_1680 :
    Nat :=
  Nat.add ec57982_10032_1_1385 ec57982_10032_1_1374

@[reducible] noncomputable def ec57982_10032_1_1681 :
    Nat :=
  Nat.add ec57982_10032_1_1199 ec57982_10032_1_1521

@[reducible] noncomputable def ec57982_10032_1_1683 :
    Nat :=
  Nat.add ec57982_10032_1_1368 ec57982_10032_1_1398

@[reducible] noncomputable def ec57982_10032_1_1684 :
    Nat :=
  Nat.add ec57982_10032_1_1476 ec57982_10032_1_1292

@[reducible] noncomputable def ec57982_10032_1_1685 :
    Nat :=
  Nat.add ec57982_10032_1_1324 ec57982_10032_1_1468

@[reducible] noncomputable def ec57982_10032_1_1686 :
    Nat :=
  ec57982_10032_1_38 ec57982_10032_1_1677

@[reducible] noncomputable def ec57982_10032_1_1687 :
    Nat :=
  Nat.add ec57982_10032_1_974 ec57982_10032_1_1589

@[reducible] noncomputable def ec57982_10032_1_1688 :
    Nat :=
  Nat.add ec57982_10032_1_1471 ec57982_10032_1_1332

@[reducible] noncomputable def ec57982_10032_1_1689 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_1680

@[reducible] noncomputable def ec57982_10032_1_1690 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 159)) ec57982_10032_1_1681

@[reducible] noncomputable def ec57982_10032_1_1691 :
    Nat :=
  Nat.add ec57982_10032_1_1426 ec57982_10032_1_1386

@[reducible] noncomputable def ec57982_10032_1_1692 :
    Nat :=
  Nat.add ec57982_10032_1_1154 ec57982_10032_1_1569

@[reducible] noncomputable def ec57982_10032_1_1693 :
    Nat :=
  Nat.add ec57982_10032_1_1358 ec57982_10032_1_1470

@[reducible] noncomputable def ec57982_10032_1_1694 :
    Nat :=
  ec57982_10032_1_68 ec57982_10032_1_1687

@[reducible] noncomputable def ec57982_10032_1_1695 :
    Nat :=
  Nat.add ec57982_10032_1_1480 ec57982_10032_1_1368

@[reducible] noncomputable def ec57982_10032_1_1696 :
    Nat :=
  ec57982_10032_1_48 ec57982_10032_1_1691

@[reducible] noncomputable def ec57982_10032_1_1697 :
    Nat :=
  Nat.add ec57982_10032_1_1486 ec57982_10032_1_1383

@[reducible] noncomputable def ec57982_10032_1_1698 :
    Nat :=
  Nat.add ec57982_10032_1_1488 ec57982_10032_1_1378

@[reducible] noncomputable def ec57982_10032_1_1699 :
    Nat :=
  Nat.add ec57982_10032_1_1450 ec57982_10032_1_1437

@[reducible] noncomputable def ec57982_10032_1_1700 :
    Nat :=
  Nat.add ec57982_10032_1_1447 ec57982_10032_1_1428

@[reducible] noncomputable def ec57982_10032_1_1701 :
    Nat :=
  ec57982_10032_1_46 ec57982_10032_1_1695

@[reducible] noncomputable def ec57982_10032_1_1702 :
    Nat :=
  Nat.add ec57982_10032_1_1391 ec57982_10032_1_1492

@[reducible] noncomputable def ec57982_10032_1_1703 :
    Nat :=
  Nat.add ec57982_10032_1_1454 ec57982_10032_1_1457

@[reducible] noncomputable def ec57982_10032_1_1704 :
    Nat :=
  Nat.add ec57982_10032_1_1318 ec57982_10032_1_1520

@[reducible] noncomputable def ec57982_10032_1_1705 :
    Nat :=
  Nat.add ec57982_10032_1_1496 ec57982_10032_1_1381

@[reducible] noncomputable def ec57982_10032_1_1706 :
    Nat :=
  ec57982_10032_1_50 ec57982_10032_1_1699

@[reducible] noncomputable def ec57982_10032_1_1707 :
    Nat :=
  Nat.add ec57982_10032_1_1267 ec57982_10032_1_1565

@[reducible] noncomputable def ec57982_10032_1_1708 :
    Nat :=
  Nat.add ec57982_10032_1_1515 ec57982_10032_1_1354

@[reducible] noncomputable def ec57982_10032_1_1709 :
    Nat :=
  ec57982_10032_1_2 ec57982_10032_1_1704

@[reducible] noncomputable def ec57982_10032_1_1711 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 10995116277759)) ec57982_10032_1_1707

@[reducible] noncomputable def ec57982_10032_1_1713 :
    Nat :=
  Nat.add ec57982_10032_1_1299 ec57982_10032_1_1572

@[reducible] noncomputable def ec57982_10032_1_1714 :
    Nat :=
  Nat.add ec57982_10032_1_1605 ec57982_10032_1_1222

@[reducible] noncomputable def ec57982_10032_1_1715 :
    Nat :=
  Nat.add ec57982_10032_1_1459 ec57982_10032_1_1509

@[reducible] noncomputable def ec57982_10032_1_1716 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 720575940379279359)) ec57982_10032_1_1713

@[reducible] noncomputable def ec57982_10032_1_1717 :
    Nat :=
  Nat.add ec57982_10032_1_1249 ec57982_10032_1_1609

@[reducible] noncomputable def ec57982_10032_1_1718 :
    Nat :=
  Nat.add ec57982_10032_1_1487 ec57982_10032_1_1501

@[reducible] noncomputable def ec57982_10032_1_1719 :
    Nat :=
  Nat.add ec57982_10032_1_1561 ec57982_10032_1_1392

@[reducible] noncomputable def ec57982_10032_1_1720 :
    Nat :=
  Nat.add ec57982_10032_1_1655 ec57982_10032_1_1117

@[reducible] noncomputable def ec57982_10032_1_1721 :
    Nat :=
  Nat.add ec57982_10032_1_1596 ec57982_10032_1_1309

@[reducible] noncomputable def ec57982_10032_1_1722 :
    Nat :=
  Nat.add ec57982_10032_1_1494 ec57982_10032_1_1506

@[reducible] noncomputable def ec57982_10032_1_1723 :
    Nat :=
  ec57982_10032_1_50 ec57982_10032_1_1717

@[reducible] noncomputable def ec57982_10032_1_1724 :
    Nat :=
  Nat.add ec57982_10032_1_1193 ec57982_10032_1_1638

@[reducible] noncomputable def ec57982_10032_1_1726 :
    Nat :=
  Nat.add ec57982_10032_1_1636 ec57982_10032_1_1225

@[reducible] noncomputable def ec57982_10032_1_1727 :
    Nat :=
  ec57982_10032_1_50 ec57982_10032_1_1722

@[reducible] noncomputable def ec57982_10032_1_1728 :
    Nat :=
  Nat.add ec57982_10032_1_1634 ec57982_10032_1_1248

@[reducible] noncomputable def ec57982_10032_1_1729 :
    Nat :=
  Nat.add ec57982_10032_1_1313 ec57982_10032_1_1608

@[reducible] noncomputable def ec57982_10032_1_1730 :
    Nat :=
  Nat.add ec57982_10032_1_1485 ec57982_10032_1_1536

@[reducible] noncomputable def ec57982_10032_1_1731 :
    Nat :=
  Nat.add ec57982_10032_1_1383 ec57982_10032_1_1595

@[reducible] noncomputable def ec57982_10032_1_1732 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_1729

@[reducible] noncomputable def ec57982_10032_1_1733 :
    Nat :=
  Nat.add ec57982_10032_1_1528 ec57982_10032_1_1508

@[reducible] noncomputable def ec57982_10032_1_1734 :
    Nat :=
  ec57982_10032_1_1284 ec57982_10032_1_1637

@[reducible] noncomputable def ec57982_10032_1_1735 :
    Nat :=
  Nat.add ec57982_10032_1_1624 ec57982_10032_1_1315

@[reducible] noncomputable def ec57982_10032_1_1736 :
    Nat :=
  Nat.add ec57982_10032_1_1351 ec57982_10032_1_1615

@[reducible] noncomputable def ec57982_10032_1_1737 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_1735

@[reducible] noncomputable def ec57982_10032_1_1738 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3932159)) ec57982_10032_1_1736

@[reducible] noncomputable def ec57982_10032_1_1740 :
    Nat :=
  Nat.add ec57982_10032_1_1354 ec57982_10032_1_1631

@[reducible] noncomputable def ec57982_10032_1_1741 :
    Nat :=
  Nat.add ec57982_10032_1_1568 ec57982_10032_1_1510

@[reducible] noncomputable def ec57982_10032_1_1742 :
    Nat :=
  Nat.add ec57982_10032_1_1499 ec57982_10032_1_1583

@[reducible] noncomputable def ec57982_10032_1_1743 :
    Nat :=
  Nat.add ec57982_10032_1_1407 ec57982_10032_1_1617

@[reducible] noncomputable def ec57982_10032_1_1744 :
    Nat :=
  Nat.add ec57982_10032_1_1623 ec57982_10032_1_1409

@[reducible] noncomputable def ec57982_10032_1_1745 :
    Nat :=
  Nat.add ec57982_10032_1_1558 ec57982_10032_1_1542

@[reducible] noncomputable def ec57982_10032_1_1746 :
    Nat :=
  ec57982_10032_1_39 ec57982_10032_1_1742

@[reducible] noncomputable def ec57982_10032_1_1747 :
    Nat :=
  Nat.add ec57982_10032_1_1456 ec57982_10032_1_1626

@[reducible] noncomputable def ec57982_10032_1_1748 :
    Nat :=
  Nat.add ec57982_10032_1_1668 ec57982_10032_1_1285

@[reducible] noncomputable def ec57982_10032_1_1749 :
    Nat :=
  Nat.add ec57982_10032_1_1221 ec57982_10032_1_1684

@[reducible] noncomputable def ec57982_10032_1_1750 :
    Nat :=
  ec57982_10032_1_31 ec57982_10032_1_1744

@[reducible] noncomputable def ec57982_10032_1_1752 :
    Nat :=
  Nat.add ec57982_10032_1_1402 ec57982_10032_1_1644

@[reducible] noncomputable def ec57982_10032_1_1753 :
    Nat :=
  Nat.add ec57982_10032_1_1659 ec57982_10032_1_1379

@[reducible] noncomputable def ec57982_10032_1_1754 :
    Nat :=
  ec57982_10032_1_39 ec57982_10032_1_1749

@[reducible] noncomputable def ec57982_10032_1_1755 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 27)) ec57982_10032_1_1747

@[reducible] noncomputable def ec57982_10032_1_1757 :
    Nat :=
  ec57982_10032_1_38 ec57982_10032_1_1748

@[reducible] noncomputable def ec57982_10032_1_1758 :
    Nat :=
  Nat.add ec57982_10032_1_1631 ec57982_10032_1_1486

@[reducible] noncomputable def ec57982_10032_1_1759 :
    Nat :=
  ec57982_10032_1_48 ec57982_10032_1_1753

@[reducible] noncomputable def ec57982_10032_1_1760 :
    Nat :=
  Nat.add ec57982_10032_1_1575 ec57982_10032_1_1570

@[reducible] noncomputable def ec57982_10032_1_1762 :
    Nat :=
  Nat.add ec57982_10032_1_1645 ec57982_10032_1_1481

@[reducible] noncomputable def ec57982_10032_1_1763 :
    Nat :=
  Nat.add ec57982_10032_1_1646 ec57982_10032_1_1484

@[reducible] noncomputable def ec57982_10032_1_1764 :
    Nat :=
  Nat.add ec57982_10032_1_1620 ec57982_10032_1_1524

@[reducible] noncomputable def ec57982_10032_1_1767 :
    Nat :=
  Nat.add ec57982_10032_1_1340 ec57982_10032_1_1683

@[reducible] noncomputable def ec57982_10032_1_1769 :
    Nat :=
  Nat.add ec57982_10032_1_1279 ec57982_10032_1_1698

@[reducible] noncomputable def ec57982_10032_1_1770 :
    Nat :=
  Nat.add ec57982_10032_1_1618 ec57982_10032_1_1559

@[reducible] noncomputable def ec57982_10032_1_1771 :
    Nat :=
  ec57982_10032_1_50 ec57982_10032_1_1769

@[reducible] noncomputable def ec57982_10032_1_1773 :
    Nat :=
  Nat.add ec57982_10032_1_1670 ec57982_10032_1_1495

@[reducible] noncomputable def ec57982_10032_1_1774 :
    Nat :=
  Nat.add ec57982_10032_1_1151 ec57982_10032_1_1724

@[reducible] noncomputable def ec57982_10032_1_1775 :
    Nat :=
  Nat.add ec57982_10032_1_1664 ec57982_10032_1_1517

@[reducible] noncomputable def ec57982_10032_1_1777 :
    Nat :=
  ec57982_10032_1_24 ec57982_10032_1_1775

@[reducible] noncomputable def ec57982_10032_1_1778 :
    Nat :=
  Nat.add ec57982_10032_1_1377 ec57982_10032_1_1703

@[reducible] noncomputable def ec57982_10032_1_1779 :
    Nat :=
  Nat.add ec57982_10032_1_1578 ec57982_10032_1_1649

@[reducible] noncomputable def ec57982_10032_1_1780 :
    Nat :=
  ec57982_10032_1_50 ec57982_10032_1_1778

@[reducible] noncomputable def ec57982_10032_1_1781 :
    Nat :=
  Nat.add ec57982_10032_1_1573 ec57982_10032_1_1663

@[reducible] noncomputable def ec57982_10032_1_1782 :
    Nat :=
  Nat.add ec57982_10032_1_1651 ec57982_10032_1_1600

@[reducible] noncomputable def ec57982_10032_1_1783 :
    Nat :=
  Nat.add ec57982_10032_1_1006 ec57982_10032_1_1752

@[reducible] noncomputable def ec57982_10032_1_1784 :
    Nat :=
  Nat.add ec57982_10032_1_1709 ec57982_10032_1_1483

@[reducible] noncomputable def ec57982_10032_1_1785 :
    Nat :=
  Nat.add ec57982_10032_1_1652 ec57982_10032_1_1621

@[reducible] noncomputable def ec57982_10032_1_1786 :
    Nat :=
  Nat.add ec57982_10032_1_1585 ec57982_10032_1_1674

@[reducible] noncomputable def ec57982_10032_1_1787 :
    Nat :=
  Nat.add ec57982_10032_1_1523 ec57982_10032_1_1708

@[reducible] noncomputable def ec57982_10032_1_1788 :
    Nat :=
  Nat.add ec57982_10032_1_1579 ec57982_10032_1_1692

@[reducible] noncomputable def ec57982_10032_1_1789 :
    Nat :=
  Nat.add ec57982_10032_1_1715 ec57982_10032_1_1502

@[reducible] noncomputable def ec57982_10032_1_1790 :
    Nat :=
  Nat.add ec57982_10032_1_1694 ec57982_10032_1_1576

@[reducible] noncomputable def ec57982_10032_1_1791 :
    Nat :=
  Nat.add ec57982_10032_1_1696 ec57982_10032_1_1574

@[reducible] noncomputable def ec57982_10032_1_1792 :
    Nat :=
  Nat.add ec57982_10032_1_1630 ec57982_10032_1_1678

@[reducible] noncomputable def ec57982_10032_1_1793 :
    Nat :=
  Nat.add ec57982_10032_1_1666 ec57982_10032_1_1662

@[reducible] noncomputable def ec57982_10032_1_1795 :
    Nat :=
  Nat.add ec57982_10032_1_1522 ec57982_10032_1_1719

@[reducible] noncomputable def ec57982_10032_1_1797 :
    Nat :=
  Nat.add ec57982_10032_1_1653 ec57982_10032_1_1686

@[reducible] noncomputable def ec57982_10032_1_1798 :
    Nat :=
  Nat.add ec57982_10032_1_1738 ec57982_10032_1_1504

@[reducible] noncomputable def ec57982_10032_1_1799 :
    Nat :=
  Nat.add ec57982_10032_1_1661 ec57982_10032_1_1688

@[reducible] noncomputable def ec57982_10032_1_1800 :
    Nat :=
  Nat.add ec57982_10032_1_1667 ec57982_10032_1_1685

@[reducible] noncomputable def ec57982_10032_1_1801 :
    Nat :=
  Nat.add ec57982_10032_1_1657 ec57982_10032_1_1700

@[reducible] noncomputable def ec57982_10032_1_1802 :
    Nat :=
  Nat.add ec57982_10032_1_1672 ec57982_10032_1_1693

@[reducible] noncomputable def ec57982_10032_1_1803 :
    Nat :=
  Nat.add ec57982_10032_1_1689 ec57982_10032_1_1690

@[reducible] noncomputable def ec57982_10032_1_1804 :
    Nat :=
  Nat.add ec57982_10032_1_1582 ec57982_10032_1_1745

@[reducible] noncomputable def ec57982_10032_1_1805 :
    Nat :=
  Nat.add ec57982_10032_1_1706 ec57982_10032_1_1679

@[reducible] noncomputable def ec57982_10032_1_1806 :
    Nat :=
  Nat.add ec57982_10032_1_1629 ec57982_10032_1_1732

@[reducible] noncomputable def ec57982_10032_1_1807 :
    Nat :=
  Nat.add ec57982_10032_1_1482 ec57982_10032_1_1773

@[reducible] noncomputable def ec57982_10032_1_1809 :
    Nat :=
  Nat.add ec57982_10032_1_1660 ec57982_10032_1_1730

@[reducible] noncomputable def ec57982_10032_1_1810 :
    Nat :=
  Nat.add ec57982_10032_1_1610 ec57982_10032_1_1750

@[reducible] noncomputable def ec57982_10032_1_1812 :
    Nat :=
  Nat.add ec57982_10032_1_1701 ec57982_10032_1_1702

@[reducible] noncomputable def ec57982_10032_1_1813 :
    Nat :=
  Nat.add ec57982_10032_1_1622 ec57982_10032_1_1754

@[reducible] noncomputable def ec57982_10032_1_1814 :
    Nat :=
  Nat.add ec57982_10032_1_1619 ec57982_10032_1_1763

@[reducible] noncomputable def ec57982_10032_1_1817 :
    Nat :=
  Nat.add ec57982_10032_1_1711 ec57982_10032_1_1716

@[reducible] noncomputable def ec57982_10032_1_1818 :
    Nat :=
  Nat.add ec57982_10032_1_1466 ec57982_10032_1_1790

@[reducible] noncomputable def ec57982_10032_1_1819 :
    Nat :=
  Nat.add ec57982_10032_1_1740 ec57982_10032_1_1697

@[reducible] noncomputable def ec57982_10032_1_1820 :
    Nat :=
  Nat.add ec57982_10032_1_1654 ec57982_10032_1_1771

@[reducible] noncomputable def ec57982_10032_1_1822 :
    Nat :=
  Nat.add ec57982_10032_1_1718 ec57982_10032_1_1733

@[reducible] noncomputable def ec57982_10032_1_1823 :
    Nat :=
  Nat.add ec57982_10032_1_1755 ec57982_10032_1_1714

@[reducible] noncomputable def ec57982_10032_1_1824 :
    Nat :=
  Nat.add ec57982_10032_1_1723 ec57982_10032_1_1746

@[reducible] noncomputable def ec57982_10032_1_1825 :
    Nat :=
  Nat.add ec57982_10032_1_1611 ec57982_10032_1_1792

@[reducible] noncomputable def ec57982_10032_1_1826 :
    Nat :=
  Nat.add ec57982_10032_1_1760 ec57982_10032_1_1721

@[reducible] noncomputable def ec57982_10032_1_1827 :
    Nat :=
  Nat.add ec57982_10032_1_1758 ec57982_10032_1_1731

@[reducible] noncomputable def ec57982_10032_1_1829 :
    Nat :=
  Nat.add ec57982_10032_1_1759 ec57982_10032_1_1757

@[reducible] noncomputable def ec57982_10032_1_1832 :
    Nat :=
  Nat.add ec57982_10032_1_1727 ec57982_10032_1_1780

@[reducible] noncomputable def ec57982_10032_1_1833 :
    Nat :=
  Nat.add ec57982_10032_1_1728 ec57982_10032_1_1782

@[reducible] noncomputable def ec57982_10032_1_1834 :
    Nat :=
  Nat.add ec57982_10032_1_1726 ec57982_10032_1_1786

@[reducible] noncomputable def ec57982_10032_1_1835 :
    Nat :=
  Nat.add ec57982_10032_1_1762 ec57982_10032_1_1783

@[reducible] noncomputable def ec57982_10032_1_1836 :
    Nat :=
  Nat.add ec57982_10032_1_1604 ec57982_10032_1_1818

@[reducible] noncomputable def ec57982_10032_1_1838 :
    Nat :=
  Nat.add ec57982_10032_1_1767 ec57982_10032_1_1789

@[reducible] noncomputable def ec57982_10032_1_1839 :
    Nat :=
  Nat.add ec57982_10032_1_1764 ec57982_10032_1_1797

@[reducible] noncomputable def ec57982_10032_1_1841 :
    Nat :=
  Nat.add ec57982_10032_1_1720 ec57982_10032_1_1814

@[reducible] noncomputable def ec57982_10032_1_1842 :
    Nat :=
  Nat.add ec57982_10032_1_1676 ec57982_10032_1_1824

@[reducible] noncomputable def ec57982_10032_1_1844 :
    Nat :=
  Nat.add ec57982_10032_1_1810 ec57982_10032_1_1770

@[reducible] noncomputable def ec57982_10032_1_1845 :
    Nat :=
  Nat.add ec57982_10032_1_1779 ec57982_10032_1_1803

@[reducible] noncomputable def ec57982_10032_1_1846 :
    Nat :=
  Nat.add ec57982_10032_1_1705 ec57982_10032_1_1825

@[reducible] noncomputable def ec57982_10032_1_1847 :
    Nat :=
  Nat.add ec57982_10032_1_1781 ec57982_10032_1_1807

@[reducible] noncomputable def ec57982_10032_1_1848 :
    Nat :=
  Nat.add ec57982_10032_1_1785 ec57982_10032_1_1809

@[reducible] noncomputable def ec57982_10032_1_1849 :
    Nat :=
  Nat.add ec57982_10032_1_1737 ec57982_10032_1_1823

@[reducible] noncomputable def ec57982_10032_1_1850 :
    Nat :=
  Nat.add ec57982_10032_1_1791 ec57982_10032_1_1817

@[reducible] noncomputable def ec57982_10032_1_1851 :
    Nat :=
  Nat.add ec57982_10032_1_1801 ec57982_10032_1_1812

@[reducible] noncomputable def ec57982_10032_1_1853 :
    Nat :=
  Nat.add ec57982_10032_1_1805 ec57982_10032_1_1820

@[reducible] noncomputable def ec57982_10032_1_1854 :
    Nat :=
  Nat.add ec57982_10032_1_1784 ec57982_10032_1_1829

@[reducible] noncomputable def ec57982_10032_1_1855 :
    Nat :=
  Nat.add ec57982_10032_1_1822 ec57982_10032_1_1806

@[reducible] noncomputable def ec57982_10032_1_1856 :
    Nat :=
  Nat.add ec57982_10032_1_1832 ec57982_10032_1_1793

@[reducible] noncomputable def ec57982_10032_1_1857 :
    Nat :=
  Nat.add ec57982_10032_1_1777 ec57982_10032_1_1838

@[reducible] noncomputable def ec57982_10032_1_1858 :
    Nat :=
  Nat.add ec57982_10032_1_1788 ec57982_10032_1_1839

@[reducible] noncomputable def ec57982_10032_1_1859 :
    Nat :=
  Nat.add ec57982_10032_1_1774 ec57982_10032_1_1845

@[reducible] noncomputable def ec57982_10032_1_1860 :
    Nat :=
  Nat.add ec57982_10032_1_1813 ec57982_10032_1_1842

@[reducible] noncomputable def ec57982_10032_1_1861 :
    Nat :=
  Nat.add ec57982_10032_1_1798 ec57982_10032_1_1857

@[reducible] noncomputable def ec57982_10032_1_1862 :
    Nat :=
  Nat.add ec57982_10032_1_1833 ec57982_10032_1_1851

@[reducible] noncomputable def ec57982_10032_1_1863 :
    Nat :=
  Nat.add ec57982_10032_1_1849 ec57982_10032_1_1844

@[reducible] noncomputable def ec57982_10032_1_1864 :
    Nat :=
  Nat.add ec57982_10032_1_1834 ec57982_10032_1_1856

@[reducible] noncomputable def ec57982_10032_1_1865 :
    Nat :=
  Nat.add ec57982_10032_1_1850 ec57982_10032_1_1854

@[reducible] noncomputable def ec57982_10032_1_1867 :
    Nat :=
  Nat.add ec57982_10032_1_1853 ec57982_10032_1_1860

@[reducible] noncomputable def ec57982_10032_1_1869 :
    Nat :=
  Nat.add ec57982_10032_1_1855 ec57982_10032_1_1861

@[reducible] noncomputable def ec57982_10032_1_1887 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_19) :=
  fun (m : Nat) ↦ ec57982_10032_1_134 (ec57982_10032_1_57 m) ec57982_10032_1_481

@[reducible] noncomputable def ec57982_10032_1_1919 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) ec57982_10032_1_25) :=
  fun (m : Nat) ↦ ec57982_10032_1_89 (ec57982_10032_1_1893 m) ec57982_10032_1_436

@[reducible] noncomputable def ec57982_10032_1_1925 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388616) ec57982_10032_1_28) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388616) ec57982_10032_1_28 (ec57982_10032_1_57 m) ec57982_10032_1_427

@[reducible] noncomputable def ec57982_10032_1_1930 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec57982_10032_1_22) :=
  fun (m : Nat) ↦ ec57982_10032_1_92 (ec57982_10032_1_1892 m) ec57982_10032_1_491

@[reducible] noncomputable def ec57982_10032_1_1934 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec57982_10032_1_22) :=
  fun (m : Nat) ↦ ec57982_10032_1_92 (ec57982_10032_1_1893 m) ec57982_10032_1_491

@[reducible] noncomputable def ec57982_10032_1_1945 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_110) :=
  fun (m : Nat) ↦ ec57982_10032_1_188 ec57982_10032_1_261 (ec57982_10032_1_1887 m)

@[reducible] noncomputable def ec57982_10032_1_1946 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) ec57982_10032_1_25) :=
  fun (m : Nat) ↦ ec57982_10032_1_89 (ec57982_10032_1_1892 m) ec57982_10032_1_436

@[reducible] noncomputable def ec57982_10032_1_1958 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (m : Nat) ↦ ec57982_10032_1_17 (ec57982_10032_1_1893 m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec57982_10032_1_1962 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec57982_10032_1_354 (ec57982_10032_1_1945 m)

@[reducible] noncomputable def ec57982_10032_1_1982 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec57982_10032_1_26) :=
  fun (m : Nat) ↦ ec57982_10032_1_80 (ec57982_10032_1_1936 m) ec57982_10032_1_469

@[reducible] noncomputable def ec57982_10032_1_1999 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec57982_10032_1_26) :=
  fun (m : Nat) ↦ ec57982_10032_1_80 (ec57982_10032_1_1918 m) ec57982_10032_1_469

@[reducible] noncomputable def ec57982_10032_1_2007 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_196) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) ec57982_10032_1_196 (ec57982_10032_1_1892 m) ec57982_10032_1_1540

@[reducible] noncomputable def ec57982_10032_1_2011 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_121) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_121 (ec57982_10032_1_1893 m) ec57982_10032_1_864

@[reducible] noncomputable def ec57982_10032_1_2030 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829630672900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829630672900) ec57982_10032_1_66) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829630672900) ec57982_10032_1_66 (ec57982_10032_1_1901 C m) ec57982_10032_1_467

@[reducible] noncomputable def ec57982_10032_1_2039 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8388616) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8388616) ec57982_10032_1_127) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8388616) ec57982_10032_1_127 ec57982_10032_1_788 (ec57982_10032_1_1925 m)

@[reducible] noncomputable def ec57982_10032_1_2040 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_93) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) ec57982_10032_1_93 (ec57982_10032_1_1915 C m) ec57982_10032_1_1191

@[reducible] noncomputable def ec57982_10032_1_2043 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) (ec57982_10032_1_1915 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec57982_10032_1_2045 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) ec57982_10032_1_37) :=
  fun (C m : Nat) ↦ ec57982_10032_1_97 (ec57982_10032_1_2026 C m) ec57982_10032_1_456

@[reducible] noncomputable def ec57982_10032_1_2046 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_102) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) ec57982_10032_1_102 (ec57982_10032_1_1975 C m) ec57982_10032_1_1182

@[reducible] noncomputable def ec57982_10032_1_2050 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_135) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) ec57982_10032_1_135 (ec57982_10032_1_1957 C m) ec57982_10032_1_1188

@[reducible] noncomputable def ec57982_10032_1_2051 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) ec57982_10032_1_37) :=
  fun (C m : Nat) ↦ ec57982_10032_1_97 (ec57982_10032_1_2019 C m) ec57982_10032_1_456

@[reducible] noncomputable def ec57982_10032_1_2053 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_12) :=
  fun (C m : Nat) ↦ ec57982_10032_1_79 (ec57982_10032_1_2026 C m) ec57982_10032_1_498

@[reducible] noncomputable def ec57982_10032_1_2056 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829630672900) ec57982_10032_1_86 (ec57982_10032_1_2030 C m)

@[reducible] noncomputable def ec57982_10032_1_2057 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_5 (ec57982_10032_1_2019 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 36028522136862732))

@[reducible] noncomputable def ec57982_10032_1_2060 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_60) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_60 (ec57982_10032_1_1998 m) ec57982_10032_1_454

@[reducible] noncomputable def ec57982_10032_1_2061 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_95) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_95 (ec57982_10032_1_2000 C m) ec57982_10032_1_1190

@[reducible] noncomputable def ec57982_10032_1_2062 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 384371280) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 384371280) ec57982_10032_1_231) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 384371280) ec57982_10032_1_231 (ec57982_10032_1_2004 m) ec57982_10032_1_1357

@[reducible] noncomputable def ec57982_10032_1_2063 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_10 (ec57982_10032_1_2026 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 244))

@[reducible] noncomputable def ec57982_10032_1_2065 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 83888720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 83888720) ec57982_10032_1_226) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 83888720) ec57982_10032_1_226 (ec57982_10032_1_2004 m) ec57982_10032_1_1356

@[reducible] noncomputable def ec57982_10032_1_2066 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_0 (ec57982_10032_1_2026 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec57982_10032_1_2071 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) ec57982_10032_1_139) :=
  fun (m : Nat) ↦ ec57982_10032_1_208 (ec57982_10032_1_1941 m) (ec57982_10032_1_1919 m)

@[reducible] noncomputable def ec57982_10032_1_2072 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_88) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) ec57982_10032_1_88 (ec57982_10032_1_2028 C m) ec57982_10032_1_1173

@[reducible] noncomputable def ec57982_10032_1_2073 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec57982_10032_1_85) :=
  fun (m : Nat) ↦ ec57982_10032_1_213 (ec57982_10032_1_1918 m) (ec57982_10032_1_1934 m)

@[reducible] noncomputable def ec57982_10032_1_2075 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3602852213686272404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3602852213686272404) ec57982_10032_1_139) :=
  fun (m : Nat) ↦ ec57982_10032_1_208 (ec57982_10032_1_1929 m) (ec57982_10032_1_1946 m)

@[reducible] noncomputable def ec57982_10032_1_2079 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8388616) ec57982_10032_1_174 (ec57982_10032_1_2039 m)

@[reducible] noncomputable def ec57982_10032_1_2081 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522141319172) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522141319172) ec57982_10032_1_85) :=
  fun (m : Nat) ↦ ec57982_10032_1_213 (ec57982_10032_1_1936 m) (ec57982_10032_1_1930 m)

@[reducible] noncomputable def ec57982_10032_1_2095 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec57982_10032_1_8) :=
  fun (m : Nat) ↦ ec57982_10032_1_137 (ec57982_10032_1_1941 m) (ec57982_10032_1_1958 m)

@[reducible] noncomputable def ec57982_10032_1_2098 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_0 (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec57982_10032_1_2105 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec57982_10032_1_377 (ec57982_10032_1_2073 m)

@[reducible] noncomputable def ec57982_10032_1_2107 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_12) :=
  fun (C m : Nat) ↦ ec57982_10032_1_79 ec57982_10032_1_151 (ec57982_10032_1_2057 C m)

@[reducible] noncomputable def ec57982_10032_1_2109 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_10 (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 244))

@[reducible] noncomputable def ec57982_10032_1_2113 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec57982_10032_1_350 (ec57982_10032_1_2071 m)

@[reducible] noncomputable def ec57982_10032_1_2116 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec57982_10032_1_350 (ec57982_10032_1_2075 m)

@[reducible] noncomputable def ec57982_10032_1_2118 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec57982_10032_1_377 (ec57982_10032_1_2081 m)

@[reducible] noncomputable def ec57982_10032_1_2124 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 384371280) ec57982_10032_1_301 (ec57982_10032_1_2062 m)

@[reducible] noncomputable def ec57982_10032_1_2126 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec57982_10032_1_193 (ec57982_10032_1_2095 m)

@[reducible] noncomputable def ec57982_10032_1_2142 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 83888720) ec57982_10032_1_378 (ec57982_10032_1_2065 m)

@[reducible] noncomputable def ec57982_10032_1_2155 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) (nat_lit 1)) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) (nat_lit 1) (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17331160549995323849527321472))

@[reducible] noncomputable def ec57982_10032_1_2157 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_96) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_96 ec57982_10032_1_756 (ec57982_10032_1_2060 m)

@[reducible] noncomputable def ec57982_10032_1_2160 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) (nat_lit 1)) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) (nat_lit 1) (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2780))

@[reducible] noncomputable def ec57982_10032_1_2163 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) (nat_lit 1)) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) (nat_lit 1) (ec57982_10032_1_2052 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 154742504910672534370780508))

@[reducible] noncomputable def ec57982_10032_1_2172 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_183) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_183 (ec57982_10032_1_1918 m) (ec57982_10032_1_2011 m)

@[reducible] noncomputable def ec57982_10032_1_2176 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec57982_10032_1_106) :=
  fun (m : Nat) ↦ ec57982_10032_1_228 (ec57982_10032_1_2006 m) (ec57982_10032_1_1982 m)

@[reducible] noncomputable def ec57982_10032_1_2178 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_222) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_222 (ec57982_10032_1_859 C) (ec57982_10032_1_2061 C m)

@[reducible] noncomputable def ec57982_10032_1_2180 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 549756076036) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 549756076036) ec57982_10032_1_106) :=
  fun (m : Nat) ↦ ec57982_10032_1_228 (ec57982_10032_1_2004 m) (ec57982_10032_1_1999 m)

@[reducible] noncomputable def ec57982_10032_1_2181 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_372) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) ec57982_10032_1_372 (ec57982_10032_1_1936 m) (ec57982_10032_1_2007 m)

@[reducible] noncomputable def ec57982_10032_1_2187 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_130) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_130 (ec57982_10032_1_2099 C m) ec57982_10032_1_1139

@[reducible] noncomputable def ec57982_10032_1_2188 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec57982_10032_1_41) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec57982_10032_1_41 (ec57982_10032_1_2099 C m) ec57982_10032_1_452

@[reducible] noncomputable def ec57982_10032_1_2194 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec57982_10032_1_379 (ec57982_10032_1_2180 m)

@[reducible] noncomputable def ec57982_10032_1_2195 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (m : Nat) ↦ ec57982_10032_1_379 (ec57982_10032_1_2176 m)

@[reducible] noncomputable def ec57982_10032_1_2197 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635129348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635129348) ec57982_10032_1_51) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635129348) ec57982_10032_1_51 (ec57982_10032_1_2099 C m) ec57982_10032_1_500

@[reducible] noncomputable def ec57982_10032_1_2202 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_104) :=
  fun (C m : Nat) ↦ ec57982_10032_1_241 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2053 C m)

@[reducible] noncomputable def ec57982_10032_1_2205 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_184) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) ec57982_10032_1_184 (ec57982_10032_1_143 C) (ec57982_10032_1_2072 C m)

@[reducible] noncomputable def ec57982_10032_1_2208 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_19) :=
  fun (C m : Nat) ↦ ec57982_10032_1_134 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2066 C m)

@[reducible] noncomputable def ec57982_10032_1_2209 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_0 (ec57982_10032_1_2148 C m) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec57982_10032_1_2218 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_14) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) ec57982_10032_1_14 ec57982_10032_1_151 (ec57982_10032_1_2163 C m)

@[reducible] noncomputable def ec57982_10032_1_2220 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_179) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_179 ec57982_10032_1_1012 (ec57982_10032_1_2157 m)

@[reducible] noncomputable def ec57982_10032_1_2221 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) ec57982_10032_1_29) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635653632) ec57982_10032_1_29 (ec57982_10032_1_2151 C m) ec57982_10032_1_488

@[reducible] noncomputable def ec57982_10032_1_2224 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_27) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) ec57982_10032_1_27 ec57982_10032_1_151 (ec57982_10032_1_2155 C m)

@[reducible] noncomputable def ec57982_10032_1_2226 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5764563541898035212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) ec57982_10032_1_15) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5764563541898035212) ec57982_10032_1_15 (ec57982_10032_1_2148 C m) ec57982_10032_1_472

@[reducible] noncomputable def ec57982_10032_1_2231 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_211) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) ec57982_10032_1_211 (ec57982_10032_1_1957 C m) (ec57982_10032_1_2046 C m)

@[reducible] noncomputable def ec57982_10032_1_2232 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_104) :=
  fun (C m : Nat) ↦ ec57982_10032_1_241 (ec57982_10032_1_1935 C m) (ec57982_10032_1_2107 C m)

@[reducible] noncomputable def ec57982_10032_1_2240 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_187) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_187 threshold (ec57982_10032_1_2187 C m)

@[reducible] noncomputable def ec57982_10032_1_2241 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_194) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) ec57982_10032_1_194 (ec57982_10032_1_1995 m) (ec57982_10032_1_2050 C m)

@[reducible] noncomputable def ec57982_10032_1_2246 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) ec57982_10032_1_108) :=
  fun (C m : Nat) ↦ ec57982_10032_1_185 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2051 C m)

@[reducible] noncomputable def ec57982_10032_1_2247 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) ec57982_10032_1_108) :=
  fun (C m : Nat) ↦ ec57982_10032_1_185 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2045 C m)

@[reducible] noncomputable def ec57982_10032_1_2248 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_216) :=
  fun (C m : Nat) ↦ ec57982_10032_1_353 (ec57982_10032_1_1893 m) (ec57982_10032_1_2202 C m)

@[reducible] noncomputable def ec57982_10032_1_2258 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) ec57982_10032_1_23) :=
  fun (C m : Nat) ↦ ec57982_10032_1_107 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2063 C m)

@[reducible] noncomputable def ec57982_10032_1_2262 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) ec57982_10032_1_23) :=
  fun (C m : Nat) ↦ ec57982_10032_1_107 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2109 C m)

@[reducible] noncomputable def ec57982_10032_1_2265 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_110) :=
  fun (C m : Nat) ↦ ec57982_10032_1_188 (ec57982_10032_1_1893 m) (ec57982_10032_1_2208 C m)

@[reducible] noncomputable def ec57982_10032_1_2266 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_327 (ec57982_10032_1_2246 C m)

@[reducible] noncomputable def ec57982_10032_1_2270 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_489 (ec57982_10032_1_2248 C m)

@[reducible] noncomputable def ec57982_10032_1_2271 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_327 (ec57982_10032_1_2247 C m)

@[reducible] noncomputable def ec57982_10032_1_2273 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_168 (ec57982_10032_1_2262 C m)

@[reducible] noncomputable def ec57982_10032_1_2278 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_354 (ec57982_10032_1_2265 C m)

@[reducible] noncomputable def ec57982_10032_1_2280 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_168 (ec57982_10032_1_2258 C m)

@[reducible] noncomputable def ec57982_10032_1_2289 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_216) :=
  fun (C m : Nat) ↦ ec57982_10032_1_353 (ec57982_10032_1_1892 m) (ec57982_10032_1_2232 C m)

@[reducible] noncomputable def ec57982_10032_1_2291 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_19) :=
  fun (C m : Nat) ↦ ec57982_10032_1_134 (ec57982_10032_1_1941 m) (ec57982_10032_1_2209 C m)

@[reducible] noncomputable def ec57982_10032_1_2295 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_319) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_319 (ec57982_10032_1_1109 threshold) (ec57982_10032_1_2240 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2300 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_386) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) ec57982_10032_1_386 (ec57982_10032_1_1918 m) (ec57982_10032_1_2205 C m)

@[reducible] noncomputable def ec57982_10032_1_2301 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_324) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_324 (ec57982_10032_1_1892 m) (ec57982_10032_1_2220 m)

@[reducible] noncomputable def ec57982_10032_1_2303 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_489 (ec57982_10032_1_2289 C m)

@[reducible] noncomputable def ec57982_10032_1_2307 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_450) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) ec57982_10032_1_450 (ec57982_10032_1_2006 m) (ec57982_10032_1_2181 m)

@[reducible] noncomputable def ec57982_10032_1_2308 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_59) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) ec57982_10032_1_59 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2160 C m)

@[reducible] noncomputable def ec57982_10032_1_2309 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) ec57982_10032_1_81) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635653632) ec57982_10032_1_81 (ec57982_10032_1_1929 m) (ec57982_10032_1_2221 C m)

@[reducible] noncomputable def ec57982_10032_1_2310 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5764563541898035212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) ec57982_10032_1_123) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5764563541898035212) ec57982_10032_1_123 (ec57982_10032_1_1941 m) (ec57982_10032_1_2226 C m)

@[reducible] noncomputable def ec57982_10032_1_2315 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_19) :=
  fun (C m : Nat) ↦ ec57982_10032_1_134 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2098 C m)

@[reducible] noncomputable def ec57982_10032_1_2317 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_323) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) ec57982_10032_1_323 (ec57982_10032_1_1918 m) (ec57982_10032_1_2241 C m)

@[reducible] noncomputable def ec57982_10032_1_2319 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_128) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) ec57982_10032_1_128 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2224 C m)

@[reducible] noncomputable def ec57982_10032_1_2320 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_318) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) ec57982_10032_1_318 (ec57982_10032_1_1995 m) (ec57982_10032_1_2231 C m)

@[reducible] noncomputable def ec57982_10032_1_2321 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_116) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) ec57982_10032_1_116 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2218 C m)

@[reducible] noncomputable def ec57982_10032_1_2323 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_520) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_520 (ec57982_10032_1_1892 m) (ec57982_10032_1_2295 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2328 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_509) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_509 (ec57982_10032_1_1936 m) (ec57982_10032_1_2301 m)

@[reducible] noncomputable def ec57982_10032_1_2329 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_344) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_344 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2172 m)

@[reducible] noncomputable def ec57982_10032_1_2332 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_177) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) ec57982_10032_1_177 (ec57982_10032_1_2267 C m) (ec57982_10032_1_2040 C m)

@[reducible] noncomputable def ec57982_10032_1_2333 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_118) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) ec57982_10032_1_118 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2308 C m)

@[reducible] noncomputable def ec57982_10032_1_2334 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec57982_10032_1_119) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456456) ec57982_10032_1_119 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2188 C m)

@[reducible] noncomputable def ec57982_10032_1_2336 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635129348) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635129348) ec57982_10032_1_133) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635129348) ec57982_10032_1_133 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2197 C m)

@[reducible] noncomputable def ec57982_10032_1_2337 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_110) :=
  fun (C m : Nat) ↦ ec57982_10032_1_188 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2291 C m)

@[reducible] noncomputable def ec57982_10032_1_2338 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec57982_10032_1_35) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec57982_10032_1_35 (ec57982_10032_1_2267 C m) (ec57982_10032_1_2043 C m)

@[reducible] noncomputable def ec57982_10032_1_2339 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_482) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) ec57982_10032_1_482 (ec57982_10032_1_2004 m) (ec57982_10032_1_2300 C m)

@[reducible] noncomputable def ec57982_10032_1_2340 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_110) :=
  fun (C m : Nat) ↦ ec57982_10032_1_188 (ec57982_10032_1_1941 m) (ec57982_10032_1_2315 C m)

@[reducible] noncomputable def ec57982_10032_1_2343 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_354 (ec57982_10032_1_2337 C m)

@[reducible] noncomputable def ec57982_10032_1_2348 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_354 (ec57982_10032_1_2340 C m)

@[reducible] noncomputable def ec57982_10032_1_2355 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635129348) ec57982_10032_1_176 (ec57982_10032_1_2336 C m)

@[reducible] noncomputable def ec57982_10032_1_2367 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456456) ec57982_10032_1_220 (ec57982_10032_1_2334 C m)

@[reducible] noncomputable def ec57982_10032_1_2369 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_236) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) ec57982_10032_1_236 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2321 C m)

@[reducible] noncomputable def ec57982_10032_1_2371 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_448) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) ec57982_10032_1_448 (ec57982_10032_1_1918 m) (ec57982_10032_1_2320 C m)

@[reducible] noncomputable def ec57982_10032_1_2379 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_203) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) ec57982_10032_1_203 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2319 C m)

@[reducible] noncomputable def ec57982_10032_1_2383 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) ec57982_10032_1_218) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 377786436281829635653632) ec57982_10032_1_218 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2309 C m)

@[reducible] noncomputable def ec57982_10032_1_2384 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_589) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_589 (ec57982_10032_1_1936 m) (ec57982_10032_1_2323 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2385 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5764563541898035212) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5764563541898035212) ec57982_10032_1_181) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5764563541898035212) ec57982_10032_1_181 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2310 C m)

@[reducible] noncomputable def ec57982_10032_1_2389 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_526) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_526 (ec57982_10032_1_1941 m) (ec57982_10032_1_2329 C m)

@[reducible] noncomputable def ec57982_10032_1_2391 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec57982_10032_1_100) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec57982_10032_1_100 (ec57982_10032_1_1901 C m) (ec57982_10032_1_2338 C m)

@[reducible] noncomputable def ec57982_10032_1_2392 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_383) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_383 (ec57982_10032_1_2293 C m) (ec57982_10032_1_2178 C m)

@[reducible] noncomputable def ec57982_10032_1_2395 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_229) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) ec57982_10032_1_229 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2333 C m)

@[reducible] noncomputable def ec57982_10032_1_2402 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 377786436281829635653632) ec57982_10032_1_380 (ec57982_10032_1_2383 C m)

@[reducible] noncomputable def ec57982_10032_1_2403 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5764563541898035212) ec57982_10032_1_300 (ec57982_10032_1_2385 C m)

@[reducible] noncomputable def ec57982_10032_1_2405 :
    Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_605) :=
  fun (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_605 (ec57982_10032_1_2006 m) (ec57982_10032_1_2328 m)

@[reducible] noncomputable def ec57982_10032_1_2413 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_598) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) ec57982_10032_1_598 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2307 m)

@[reducible] noncomputable def ec57982_10032_1_2416 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_572) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24178147457411109320720384) ec57982_10032_1_572 (ec57982_10032_1_2000 C m) (ec57982_10032_1_2339 C m)

@[reducible] noncomputable def ec57982_10032_1_2418 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_388) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) ec57982_10032_1_388 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2369 C m)

@[reducible] noncomputable def ec57982_10032_1_2419 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_332) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) ec57982_10032_1_332 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2379 C m)

@[reducible] noncomputable def ec57982_10032_1_2424 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24178147457411109320720384) ec57982_10032_1_641 (ec57982_10032_1_2416 C m)

@[reducible] noncomputable def ec57982_10032_1_2425 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_618) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) ec57982_10032_1_618 (ec57982_10032_1_1993 C m) (ec57982_10032_1_2371 C m)

@[reducible] noncomputable def ec57982_10032_1_2432 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_506) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) ec57982_10032_1_506 (ec57982_10032_1_2212 C m) (ec57982_10032_1_2317 C m)

@[reducible] noncomputable def ec57982_10032_1_2434 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_340) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) ec57982_10032_1_340 (ec57982_10032_1_1893 m) (ec57982_10032_1_2395 C m)

@[reducible] noncomputable def ec57982_10032_1_2441 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_643) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_643 (ec57982_10032_1_2006 m) (ec57982_10032_1_2384 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2444 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_661) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) ec57982_10032_1_661 (ec57982_10032_1_1929 m) (ec57982_10032_1_2413 C m)

@[reducible] noncomputable def ec57982_10032_1_2449 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_490) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) ec57982_10032_1_490 (ec57982_10032_1_1893 m) (ec57982_10032_1_2419 C m)

@[reducible] noncomputable def ec57982_10032_1_2450 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_361) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) ec57982_10032_1_361 (ec57982_10032_1_2173 C m) (ec57982_10032_1_2332 C m)

@[reducible] noncomputable def ec57982_10032_1_2451 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_524) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) ec57982_10032_1_524 (ec57982_10032_1_1893 m) (ec57982_10032_1_2418 C m)

@[reducible] noncomputable def ec57982_10032_1_2454 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_588) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_588 (ec57982_10032_1_2052 C m) (ec57982_10032_1_2389 C m)

@[reducible] noncomputable def ec57982_10032_1_2460 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36893488147419103236400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36893488147419103236400) ec57982_10032_1_666) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 36893488147419103236400) ec57982_10032_1_666 (ec57982_10032_1_1973 C m) (ec57982_10032_1_2425 C m)

@[reducible] noncomputable def ec57982_10032_1_2461 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_591) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) ec57982_10032_1_591 (ec57982_10032_1_1993 C m) (ec57982_10032_1_2432 C m)

@[reducible] noncomputable def ec57982_10032_1_2465 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 36893488147419103236400) ec57982_10032_1_727 (ec57982_10032_1_2460 C m)

@[reducible] noncomputable def ec57982_10032_1_2467 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_595) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) ec57982_10032_1_595 (ec57982_10032_1_1918 m) (ec57982_10032_1_2451 C m)

@[reducible] noncomputable def ec57982_10032_1_2470 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_473) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) ec57982_10032_1_473 (ec57982_10032_1_1918 m) (ec57982_10032_1_2450 C m)

@[reducible] noncomputable def ec57982_10032_1_2475 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_552) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) ec57982_10032_1_552 (ec57982_10032_1_1918 m) (ec57982_10032_1_2449 C m)

@[reducible] noncomputable def ec57982_10032_1_2477 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec57982_10032_1_210) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec57982_10032_1_210 (ec57982_10032_1_2198 C m) (ec57982_10032_1_2391 C m)

@[reducible] noncomputable def ec57982_10032_1_2480 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_537) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_537 (ec57982_10032_1_2225 C m) (ec57982_10032_1_2392 C m)

@[reducible] noncomputable def ec57982_10032_1_2481 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_680) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_680 (ec57982_10032_1_1975 C m) (ec57982_10032_1_2454 C m)

@[reducible] noncomputable def ec57982_10032_1_2484 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_717) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5404322988844646812) ec57982_10032_1_717 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2444 C m)

@[reducible] noncomputable def ec57982_10032_1_2485 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec57982_10032_1_345 (ec57982_10032_1_2477 C m)

@[reducible] noncomputable def ec57982_10032_1_2495 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_675) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_675 (ec57982_10032_1_2239 C m) (ec57982_10032_1_2405 m)

@[reducible] noncomputable def ec57982_10032_1_2497 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_455) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) ec57982_10032_1_455 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2434 C m)

@[reducible] noncomputable def ec57982_10032_1_2500 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_701) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_701 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2441 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2501 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5404322988844646812) ec57982_10032_1_757 (ec57982_10032_1_2484 C m)

@[reducible] noncomputable def ec57982_10032_1_2515 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_611) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_611 (ec57982_10032_1_1918 m) (ec57982_10032_1_2480 C m)

@[reducible] noncomputable def ec57982_10032_1_2518 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_720) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_720 (ec57982_10032_1_1957 C m) (ec57982_10032_1_2481 C m)

@[reducible] noncomputable def ec57982_10032_1_2523 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_702) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_702 (ec57982_10032_1_1935 C m) (ec57982_10032_1_2495 C m)

@[reducible] noncomputable def ec57982_10032_1_2524 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_582) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2780) ec57982_10032_1_582 (ec57982_10032_1_1941 m) (ec57982_10032_1_2497 C m)

@[reducible] noncomputable def ec57982_10032_1_2525 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_748) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_748 (ec57982_10032_1_1929 m) (ec57982_10032_1_2500 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2531 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2780) ec57982_10032_1_665 (ec57982_10032_1_2524 C m)

@[reducible] noncomputable def ec57982_10032_1_2532 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_676) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) ec57982_10032_1_676 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2467 C m)

@[reducible] noncomputable def ec57982_10032_1_2533 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_660) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) ec57982_10032_1_660 (ec57982_10032_1_2189 C m) (ec57982_10032_1_2461 C m)

@[reducible] noncomputable def ec57982_10032_1_2538 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_659) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) ec57982_10032_1_659 (ec57982_10032_1_2148 C m) (ec57982_10032_1_2475 C m)

@[reducible] noncomputable def ec57982_10032_1_2541 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_620) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) ec57982_10032_1_620 (ec57982_10032_1_2212 C m) (ec57982_10032_1_2470 C m)

@[reducible] noncomputable def ec57982_10032_1_2542 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_638) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_638 (ec57982_10032_1_1993 C m) (ec57982_10032_1_2515 C m)

@[reducible] noncomputable def ec57982_10032_1_2545 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_755) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_755 (ec57982_10032_1_2026 C m) (ec57982_10032_1_2518 C m)

@[reducible] noncomputable def ec57982_10032_1_2546 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 154742504910672534370780508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 154742504910672534370780508) ec57982_10032_1_725) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 154742504910672534370780508) ec57982_10032_1_725 (ec57982_10032_1_1941 m) (ec57982_10032_1_2532 C m)

@[reducible] noncomputable def ec57982_10032_1_2547 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_693) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17331160549995323849527321472) ec57982_10032_1_693 (ec57982_10032_1_1941 m) (ec57982_10032_1_2538 C m)

@[reducible] noncomputable def ec57982_10032_1_2550 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_719) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 22136092888451461957200) ec57982_10032_1_719 (ec57982_10032_1_1973 C m) (ec57982_10032_1_2533 C m)

@[reducible] noncomputable def ec57982_10032_1_2551 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_800) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_800 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2525 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2552 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_792) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_792 (ec57982_10032_1_143 C) (ec57982_10032_1_2545 C m)

@[reducible] noncomputable def ec57982_10032_1_2554 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 154742504910672534370780508) ec57982_10032_1_749 (ec57982_10032_1_2546 C m)

@[reducible] noncomputable def ec57982_10032_1_2562 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17331160549995323849527321472) ec57982_10032_1_762 (ec57982_10032_1_2547 C m)

@[reducible] noncomputable def ec57982_10032_1_2569 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22136092888451461957200) ec57982_10032_1_738 (ec57982_10032_1_2550 C m)

@[reducible] noncomputable def ec57982_10032_1_2592 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_712) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_712 (ec57982_10032_1_1973 C m) (ec57982_10032_1_2542 C m)

@[reducible] noncomputable def ec57982_10032_1_2596 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_751) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_751 (ec57982_10032_1_2185 C m) (ec57982_10032_1_2523 C m)

@[reducible] noncomputable def ec57982_10032_1_2598 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_764) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_764 ec57982_10032_1_75 (ec57982_10032_1_2592 C m)

@[reducible] noncomputable def ec57982_10032_1_2599 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_834) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_834 (ec57982_10032_1_1931 C m) (ec57982_10032_1_2552 C m)

@[reducible] noncomputable def ec57982_10032_1_2603 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_799) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_799 ec57982_10032_1_73 (ec57982_10032_1_2598 C m)

@[reducible] noncomputable def ec57982_10032_1_2604 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_854) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_854 (ec57982_10032_1_2019 C m) (ec57982_10032_1_2551 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2605 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_653) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) ec57982_10032_1_653 (ec57982_10032_1_2189 C m) (ec57982_10032_1_2541 C m)

@[reducible] noncomputable def ec57982_10032_1_2606 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_849) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_849 ec57982_10032_1_72 (ec57982_10032_1_2603 C m)

@[reducible] noncomputable def ec57982_10032_1_2607 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_782) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_782 (ec57982_10032_1_1970 m) (ec57982_10032_1_2596 C m)

@[reducible] noncomputable def ec57982_10032_1_2609 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_907) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_907 (ec57982_10032_1_1924 C m) (ec57982_10032_1_2599 C m)

@[reducible] noncomputable def ec57982_10032_1_2611 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_883) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_883 ec57982_10032_1_76 (ec57982_10032_1_2606 C m)

@[reducible] noncomputable def ec57982_10032_1_2616 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_906) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_906 (ec57982_10032_1_1935 C m) (ec57982_10032_1_2604 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2617 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_704) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) ec57982_10032_1_704 (ec57982_10032_1_1901 C m) (ec57982_10032_1_2605 C m)

@[reducible] noncomputable def ec57982_10032_1_2619 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_958) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_958 (ec57982_10032_1_143 C) (ec57982_10032_1_2611 C m)

@[reducible] noncomputable def ec57982_10032_1_2620 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_851) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_851 (ec57982_10032_1_1929 m) (ec57982_10032_1_2607 C m)

@[reducible] noncomputable def ec57982_10032_1_2622 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_949) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 909112216350201139450348900) ec57982_10032_1_949 (ec57982_10032_1_2000 C m) (ec57982_10032_1_2609 C m)

@[reducible] noncomputable def ec57982_10032_1_2623 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_943) :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 594211596649183559567831728128) ec57982_10032_1_943 (ec57982_10032_1_1943 C m) (ec57982_10032_1_2616 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2627 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 909112216350201139450348900) ec57982_10032_1_1002 (ec57982_10032_1_2622 C m)

@[reducible] noncomputable def ec57982_10032_1_2643 :
    Nat → Real → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C : Nat) (threshold : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 594211596649183559567831728128) ec57982_10032_1_983 (ec57982_10032_1_2623 C threshold m)

@[reducible] noncomputable def ec57982_10032_1_2654 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_896) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_896 (ec57982_10032_1_1943 C m) (ec57982_10032_1_2620 C m)

@[reducible] noncomputable def ec57982_10032_1_2659 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_746) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3087112972967917062927858926368) ec57982_10032_1_746 (ec57982_10032_1_2198 C m) (ec57982_10032_1_2617 C m)

@[reducible] noncomputable def ec57982_10032_1_2662 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3087112972967917062927858926368) ec57982_10032_1_789 (ec57982_10032_1_2659 C m)

@[reducible] noncomputable def ec57982_10032_1_2668 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_994) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_994 (ec57982_10032_1_2212 C m) (ec57982_10032_1_2619 C m)

@[reducible] noncomputable def ec57982_10032_1_2675 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_932) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_932 (ec57982_10032_1_2182 C m) (ec57982_10032_1_2654 C m)

@[reducible] noncomputable def ec57982_10032_1_2678 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_1018) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25725935907376086734344847660) ec57982_10032_1_1018 (ec57982_10032_1_2189 C m) (ec57982_10032_1_2668 C m)

@[reducible] noncomputable def ec57982_10032_1_2682 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25725935907376086734344847660) ec57982_10032_1_1100 (ec57982_10032_1_2678 C m)

@[reducible] noncomputable def ec57982_10032_1_2693 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_976) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_976 (ec57982_10032_1_2151 C m) (ec57982_10032_1_2675 C m)

@[reducible] noncomputable def ec57982_10032_1_2700 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_1038) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_1038 (ec57982_10032_1_2049 C m) (ec57982_10032_1_2693 C m)

@[reducible] noncomputable def ec57982_10032_1_2703 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3242593793306788828) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3242593793306788828) ec57982_10032_1_1101) :=
  fun (C m : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3242593793306788828) ec57982_10032_1_1101 (ec57982_10032_1_2019 C m) (ec57982_10032_1_2700 C m)

@[reducible] noncomputable def ec57982_10032_1_2705 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3242593793306788828) ec57982_10032_1_1148 (ec57982_10032_1_2703 C m)

@[reducible] noncomputable def ec57982_10032_1_2919 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456456) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec57982_10032_1_41) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2188 C m

@[reducible] noncomputable def ec57982_10032_1_2922 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_12) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2107 C m

@[reducible] noncomputable def ec57982_10032_1_2925 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2161711328211763444) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2161711328211763444) ec57982_10032_1_37) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2051 C m

@[reducible] noncomputable def ec57982_10032_1_2926 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) ec57982_10032_1_29) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2221 C m

@[reducible] noncomputable def ec57982_10032_1_2928 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2402 C m

@[reducible] noncomputable def ec57982_10032_1_2934 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2266 C m

@[reducible] noncomputable def ec57982_10032_1_2938 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) ec57982_10032_1_104) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2232 C m

@[reducible] noncomputable def ec57982_10032_1_2940 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2367 C m

@[reducible] noncomputable def ec57982_10032_1_2941 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 36028522136862732) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 36028522136862732) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2057 C m

@[reducible] noncomputable def ec57982_10032_1_2942 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2303 C m

@[reducible] noncomputable def ec57982_10032_1_2953 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 377786436281829635653632) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 377786436281829635653632) ec57982_10032_1_81) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2309 C m

@[reducible] noncomputable def ec57982_10032_1_2994 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_661) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2444 C m

@[reducible] noncomputable def ec57982_10032_1_3003 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5404322988844646812) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5404322988844646812) ec57982_10032_1_598) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2413 C m

@[reducible] noncomputable def ec57982_10032_1_3007 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2501 C m

@[reducible] noncomputable def ec57982_10032_1_3047 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 594211596649183559567831728128) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 594211596649183559567831728128) ec57982_10032_1_130) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2187 C m

@[reducible] noncomputable def ec57982_10032_1_3057 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2056 C m

@[reducible] noncomputable def ec57982_10032_1_3058 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_10032_1_19) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2291 C m

@[reducible] noncomputable def ec57982_10032_1_3061 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2280 C m

@[reducible] noncomputable def ec57982_10032_1_3069 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_88) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2072 C m

@[reducible] noncomputable def ec57982_10032_1_3074 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_386) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2300 C m

@[reducible] noncomputable def ec57982_10032_1_3096 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24178147457411109320720384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24178147457411109320720384) ec57982_10032_1_482) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2339 C m

@[reducible] noncomputable def ec57982_10032_1_3098 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2209 C m

@[reducible] noncomputable def ec57982_10032_1_3099 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 244) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2063 C m

@[reducible] noncomputable def ec57982_10032_1_3101 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2424 C m

@[reducible] noncomputable def ec57982_10032_1_3107 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 909112216350201139450348900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 909112216350201139450348900) ec57982_10032_1_755) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2545 C m

@[reducible] noncomputable def ec57982_10032_1_3110 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2343 C m

@[reducible] noncomputable def ec57982_10032_1_3158 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2160 C m

@[reducible] noncomputable def ec57982_10032_1_3163 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_506) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2432 C m

@[reducible] noncomputable def ec57982_10032_1_3168 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_93) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2040 C m

@[reducible] noncomputable def ec57982_10032_1_3178 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_490) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2449 C m

@[reducible] noncomputable def ec57982_10032_1_3185 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_473) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2470 C m

@[reducible] noncomputable def ec57982_10032_1_3193 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_118) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2333 C m

@[reducible] noncomputable def ec57982_10032_1_3201 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_660) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2533 C m

@[reducible] noncomputable def ec57982_10032_1_3202 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2569 C m

@[reducible] noncomputable def ec57982_10032_1_3204 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_340) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2434 C m

@[reducible] noncomputable def ec57982_10032_1_3209 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_653) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2605 C m

@[reducible] noncomputable def ec57982_10032_1_3212 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_704) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2617 C m

@[reducible] noncomputable def ec57982_10032_1_3215 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_591) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2461 C m

@[reducible] noncomputable def ec57982_10032_1_3217 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_883) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2611 C m

@[reducible] noncomputable def ec57982_10032_1_3226 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_27) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2224 C m

@[reducible] noncomputable def ec57982_10032_1_3236 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_135) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2050 C m

@[reducible] noncomputable def ec57982_10032_1_3238 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_455) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2497 C m

@[reducible] noncomputable def ec57982_10032_1_3250 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_323) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2317 C m

@[reducible] noncomputable def ec57982_10032_1_3251 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_59) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2308 C m

@[reducible] noncomputable def ec57982_10032_1_3256 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_659) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2538 C m

@[reducible] noncomputable def ec57982_10032_1_3259 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_203) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2379 C m

@[reducible] noncomputable def ec57982_10032_1_3264 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_128) :=
  fun (C m : Nat) ↦ ec57982_10032_1_2319 C m

@[reducible] noncomputable def ec57982_10032_1_3265 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_2662 C m

@[reducible] noncomputable def ec57982_10032_1_3294 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_506) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3163 C m

@[reducible] noncomputable def ec57982_10032_1_3300 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_203) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3259 C m

@[reducible] noncomputable def ec57982_10032_1_3301 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) (nat_lit 1)) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3158 C m

@[reducible] noncomputable def ec57982_10032_1_3319 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_591) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3215 C m

@[reducible] noncomputable def ec57982_10032_1_3321 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_340) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3204 C m

@[reducible] noncomputable def ec57982_10032_1_3322 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_27) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3226 C m

@[reducible] noncomputable def ec57982_10032_1_3325 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_659) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3256 C m

@[reducible] noncomputable def ec57982_10032_1_3326 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_455) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3238 C m

@[reducible] noncomputable def ec57982_10032_1_3337 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_128) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3264 C m

@[reducible] noncomputable def ec57982_10032_1_3342 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_660) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3201 C m

@[reducible] noncomputable def ec57982_10032_1_3344 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_3202 C m

@[reducible] noncomputable def ec57982_10032_1_3353 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_59) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3251 C m

@[reducible] noncomputable def ec57982_10032_1_3368 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_135) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3236 C m

@[reducible] noncomputable def ec57982_10032_1_3369 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25725935907376086734344847660) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25725935907376086734344847660) ec57982_10032_1_883) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3217 C m

@[reducible] noncomputable def ec57982_10032_1_3371 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17331160549995323849527321472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17331160549995323849527321472) ec57982_10032_1_490) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3178 C m

@[reducible] noncomputable def ec57982_10032_1_3377 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 22136092888451461957200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 22136092888451461957200) ec57982_10032_1_323) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3250 C m

@[reducible] noncomputable def ec57982_10032_1_3386 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2780) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2780) ec57982_10032_1_118) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3193 C m

@[reducible] noncomputable def ec57982_10032_1_3418 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_93) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3168 C m

@[reducible] noncomputable def ec57982_10032_1_3420 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_653) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3209 C m

@[reducible] noncomputable def ec57982_10032_1_3422 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (C m : Nat) ↦ ec57982_10032_1_3265 C m

@[reducible] noncomputable def ec57982_10032_1_3428 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_704) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3212 C m

@[reducible] noncomputable def ec57982_10032_1_3439 :
    Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3087112972967917062927858926368) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3087112972967917062927858926368) ec57982_10032_1_473) :=
  fun (C m : Nat) ↦ ec57982_10032_1_3185 C m

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank

/-! ## Production of localized seeds -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Numerical localization

Here we prove t:loc's numerical core: the affine bound is dominated
globally, and possible shallowness against the bound is confined to a
zone which is additive in the degree. Profiles are measured in units of
the small parameter c.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

/-! ### The degree-zero controller -/

@[reducible] noncomputable def ec95076_10076_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10076_1_76

@[reducible] noncomputable def ec95076_10076_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10076_1_76

@[reducible] noncomputable def ec95076_10076_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10076_1_73

@[reducible] noncomputable def ec95076_10076_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10076_1_73

@[reducible] noncomputable def ec95076_10076_1_111 :
    Nat :=
  ec95076_10076_1_87 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_115 :
    Nat :=
  ec95076_10076_1_100 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_135 :
    Nat :=
  ec95076_10076_1_107 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_139 :
    Nat :=
  ec95076_10076_1_92 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10076_1_116

@[reducible] noncomputable def ec95076_10076_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10076_1_116

@[reducible] noncomputable def ec95076_10076_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10076_1_117

@[reducible] noncomputable def ec95076_10076_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10076_1_117

@[reducible] noncomputable def ec95076_10076_1_160 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_10076_1_115

@[reducible] noncomputable def ec95076_10076_1_161 :
    Nat :=
  ec95076_10076_1_92 ec95076_10076_1_0

@[reducible] noncomputable def ec95076_10076_1_162 :
    Nat :=
  ec95076_10076_1_151 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_169 :
    Nat :=
  ec95076_10076_1_100 ec95076_10076_1_16

@[reducible] noncomputable def ec95076_10076_1_171 :
    Nat :=
  ec95076_10076_1_87 ec95076_10076_1_0

@[reducible] noncomputable def ec95076_10076_1_185 :
    Nat :=
  ec95076_10076_1_150 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_193 :
    Nat :=
  ec95076_10076_1_153 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_195 :
    Nat :=
  Nat.mul (nat_lit 166153499473114484112975882535043071) ec95076_10076_1_135

@[reducible] noncomputable def ec95076_10076_1_199 :
    Nat :=
  ec95076_10076_1_148 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_213 :
    Nat :=
  Nat.mul (nat_lit 425) ec95076_10076_1_185

@[reducible] noncomputable def ec95076_10076_1_215 :
    Nat :=
  ec95076_10076_1_150 ec95076_10076_1_12

@[reducible] noncomputable def ec95076_10076_1_218 :
    Nat :=
  ec95076_10076_1_151 ec95076_10076_1_17

@[reducible] noncomputable def ec95076_10076_1_219 :
    Nat :=
  ec95076_10076_1_148 ec95076_10076_1_12

@[reducible] noncomputable def ec95076_10076_1_222 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec95076_10076_1_169

@[reducible] noncomputable def ec95076_10076_1_226 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_10076_1_199

@[reducible] noncomputable def ec95076_10076_1_235 :
    Nat :=
  ec95076_10076_1_153 ec95076_10076_1_17

@[reducible] noncomputable def ec95076_10076_1_237 :
    Nat :=
  ec95076_10076_1_87 ec95076_10076_1_37

@[reducible] noncomputable def ec95076_10076_1_239 :
    Nat :=
  Nat.mul (nat_lit 9007199254740992) ec95076_10076_1_162

@[reducible] noncomputable def ec95076_10076_1_246 :
    Nat :=
  ec95076_10076_1_107 ec95076_10076_1_33

@[reducible] noncomputable def ec95076_10076_1_251 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3064991081731777716716694054300618330343990096948101119)) ec95076_10076_1_160

@[reducible] noncomputable def ec95076_10076_1_256 :
    Nat :=
  ec95076_10076_1_153 ec95076_10076_1_34

@[reducible] noncomputable def ec95076_10076_1_260 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec95076_10076_1_246

@[reducible] noncomputable def ec95076_10076_1_261 :
    Nat :=
  ec95076_10076_1_151 ec95076_10076_1_34

@[reducible] noncomputable def ec95076_10076_1_262 :
    Nat :=
  ec95076_10076_1_150 ec95076_10076_1_42

@[reducible] noncomputable def ec95076_10076_1_267 :
    Nat :=
  Nat.add ec95076_10076_1_215 (nat_lit 0)

@[reducible] noncomputable def ec95076_10076_1_270 :
    Nat :=
  ec95076_10076_1_148 ec95076_10076_1_42

@[reducible] noncomputable def ec95076_10076_1_275 :
    Nat :=
  ec95076_10076_1_153 ec95076_10076_1_75

@[reducible] noncomputable def ec95076_10076_1_276 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec95076_10076_1_261

@[reducible] noncomputable def ec95076_10076_1_278 :
    Nat :=
  Nat.mul (nat_lit 53) ec95076_10076_1_270

@[reducible] noncomputable def ec95076_10076_1_281 :
    Nat :=
  ec95076_10076_1_151 ec95076_10076_1_75

@[reducible] noncomputable def ec95076_10076_1_282 :
    Nat :=
  ec95076_10076_1_148 ec95076_10076_1_72

@[reducible] noncomputable def ec95076_10076_1_286 :
    Nat :=
  ec95076_10076_1_10 ec95076_10076_1_267

@[reducible] noncomputable def ec95076_10076_1_293 :
    Nat :=
  Nat.mul (nat_lit 8) ec95076_10076_1_282

@[reducible] noncomputable def ec95076_10076_1_302 :
    Nat :=
  Nat.add ec95076_10076_1_171 ec95076_10076_1_139

@[reducible] noncomputable def ec95076_10076_1_304 :
    Nat :=
  Nat.add ec95076_10076_1_139 ec95076_10076_1_161

@[reducible] noncomputable def ec95076_10076_1_322 :
    Nat :=
  Nat.add ec95076_10076_1_195 ec95076_10076_1_222

@[reducible] noncomputable def ec95076_10076_1_324 :
    Nat :=
  Nat.add ec95076_10076_1_260 ec95076_10076_1_115

@[reducible] noncomputable def ec95076_10076_1_340 :
    Nat :=
  Nat.add ec95076_10076_1_262 ec95076_10076_1_199

@[reducible] noncomputable def ec95076_10076_1_348 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10076_1_336

@[reducible] noncomputable def ec95076_10076_1_349 :
    Nat :=
  ec95076_10076_1_13 ec95076_10076_1_322

@[reducible] noncomputable def ec95076_10076_1_352 :
    Nat :=
  ec95076_10076_1_13 ec95076_10076_1_324

@[reducible] noncomputable def ec95076_10076_1_355 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10076_1_336

@[reducible] noncomputable def ec95076_10076_1_356 :
    Nat :=
  ec95076_10076_1_348 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_358 :
    Nat :=
  Nat.add ec95076_10076_1_235 ec95076_10076_1_256

@[reducible] noncomputable def ec95076_10076_1_359 :
    Nat :=
  ec95076_10076_1_355 (nat_lit 1)

@[reducible] noncomputable def ec95076_10076_1_361 :
    Nat :=
  Nat.add ec95076_10076_1_276 ec95076_10076_1_193

@[reducible] noncomputable def ec95076_10076_1_369 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 423)) ec95076_10076_1_340

@[reducible] noncomputable def ec95076_10076_1_372 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_5

@[reducible] noncomputable def ec95076_10076_1_374 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_5

@[reducible] noncomputable def ec95076_10076_1_375 :
    Nat :=
  Nat.add ec95076_10076_1_239 ec95076_10076_1_275

@[reducible] noncomputable def ec95076_10076_1_376 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_10076_1_356

@[reducible] noncomputable def ec95076_10076_1_379 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_31

@[reducible] noncomputable def ec95076_10076_1_381 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_31

@[reducible] noncomputable def ec95076_10076_1_382 :
    Nat :=
  Nat.mul (nat_lit 1) ec95076_10076_1_374

@[reducible] noncomputable def ec95076_10076_1_383 :
    Nat :=
  Nat.mul (nat_lit 594) ec95076_10076_1_372

@[reducible] noncomputable def ec95076_10076_1_384 :
    Nat :=
  Nat.add ec95076_10076_1_213 ec95076_10076_1_293

@[reducible] noncomputable def ec95076_10076_1_386 :
    Nat :=
  ec95076_10076_1_2 ec95076_10076_1_376

@[reducible] noncomputable def ec95076_10076_1_387 :
    Nat :=
  ec95076_10076_1_13 ec95076_10076_1_375

@[reducible] noncomputable def ec95076_10076_1_389 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_84

@[reducible] noncomputable def ec95076_10076_1_391 :
    Nat :=
  Nat.add ec95076_10076_1_237 ec95076_10076_1_304

@[reducible] noncomputable def ec95076_10076_1_392 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_84

@[reducible] noncomputable def ec95076_10076_1_395 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_110

@[reducible] noncomputable def ec95076_10076_1_396 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_110

@[reducible] noncomputable def ec95076_10076_1_400 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_192

@[reducible] noncomputable def ec95076_10076_1_401 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_192

@[reducible] noncomputable def ec95076_10076_1_408 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_248

@[reducible] noncomputable def ec95076_10076_1_411 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_248

@[reducible] noncomputable def ec95076_10076_1_414 :
    Nat :=
  Nat.mul (nat_lit 6000) ec95076_10076_1_411

@[reducible] noncomputable def ec95076_10076_1_415 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_271

@[reducible] noncomputable def ec95076_10076_1_416 :
    Nat :=
  Nat.add ec95076_10076_1_349 ec95076_10076_1_251

@[reducible] noncomputable def ec95076_10076_1_417 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_271

@[reducible] noncomputable def ec95076_10076_1_419 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_274

@[reducible] noncomputable def ec95076_10076_1_420 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_10076_1_417

@[reducible] noncomputable def ec95076_10076_1_421 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_274

@[reducible] noncomputable def ec95076_10076_1_422 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_289

@[reducible] noncomputable def ec95076_10076_1_423 :
    Nat :=
  Nat.add ec95076_10076_1_384 ec95076_10076_1_226

@[reducible] noncomputable def ec95076_10076_1_424 :
    Nat :=
  Nat.add ec95076_10076_1_281 ec95076_10076_1_358

@[reducible] noncomputable def ec95076_10076_1_425 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_289

@[reducible] noncomputable def ec95076_10076_1_428 :
    Nat :=
  Nat.add ec95076_10076_1_286 ec95076_10076_1_369

@[reducible] noncomputable def ec95076_10076_1_430 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_303

@[reducible] noncomputable def ec95076_10076_1_431 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_303

@[reducible] noncomputable def ec95076_10076_1_434 :
    Nat :=
  ec95076_10076_1_13 ec95076_10076_1_424

@[reducible] noncomputable def ec95076_10076_1_435 :
    Nat :=
  Nat.mul (nat_lit 256) ec95076_10076_1_431

@[reducible] noncomputable def ec95076_10076_1_436 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_10076_1_430

@[reducible] noncomputable def ec95076_10076_1_437 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_309

@[reducible] noncomputable def ec95076_10076_1_438 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_309

@[reducible] noncomputable def ec95076_10076_1_443 :
    Nat :=
  ec95076_10076_1_355 ec95076_10076_1_321

@[reducible] noncomputable def ec95076_10076_1_444 :
    Nat :=
  ec95076_10076_1_348 ec95076_10076_1_321

@[reducible] noncomputable def ec95076_10076_1_486 :
    Nat :=
  Nat.add ec95076_10076_1_359 ec95076_10076_1_374

@[reducible] noncomputable def ec95076_10076_1_487 :
    Nat :=
  ec95076_10076_1_2 ec95076_10076_1_486

@[reducible] noncomputable def ec95076_10076_1_493 :
    Nat :=
  Nat.add ec95076_10076_1_395 ec95076_10076_1_382

@[reducible] noncomputable def ec95076_10076_1_494 :
    Nat :=
  Nat.add ec95076_10076_1_400 ec95076_10076_1_381

@[reducible] noncomputable def ec95076_10076_1_500 :
    Nat :=
  Nat.add ec95076_10076_1_379 ec95076_10076_1_408

@[reducible] noncomputable def ec95076_10076_1_502 :
    Nat :=
  Nat.add ec95076_10076_1_372 ec95076_10076_1_415

@[reducible] noncomputable def ec95076_10076_1_510 :
    Nat :=
  ec95076_10076_1_7 ec95076_10076_1_494

@[reducible] noncomputable def ec95076_10076_1_513 :
    Nat :=
  ec95076_10076_1_7 ec95076_10076_1_500

@[reducible] noncomputable def ec95076_10076_1_514 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 95995)) ec95076_10076_1_502

@[reducible] noncomputable def ec95076_10076_1_522 :
    Nat :=
  Nat.add ec95076_10076_1_422 ec95076_10076_1_389

@[reducible] noncomputable def ec95076_10076_1_523 :
    Nat :=
  Nat.add ec95076_10076_1_383 ec95076_10076_1_435

@[reducible] noncomputable def ec95076_10076_1_524 :
    Nat :=
  Nat.add ec95076_10076_1_387 ec95076_10076_1_434

@[reducible] noncomputable def ec95076_10076_1_525 :
    Nat :=
  ec95076_10076_1_21 ec95076_10076_1_522

@[reducible] noncomputable def ec95076_10076_1_528 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 374)) ec95076_10076_1_523

@[reducible] noncomputable def ec95076_10076_1_529 :
    Nat :=
  Nat.add ec95076_10076_1_420 ec95076_10076_1_419

@[reducible] noncomputable def ec95076_10076_1_530 :
    Nat :=
  Nat.add ec95076_10076_1_414 ec95076_10076_1_438

@[reducible] noncomputable def ec95076_10076_1_532 :
    Nat :=
  Nat.add ec95076_10076_1_436 ec95076_10076_1_421

@[reducible] noncomputable def ec95076_10076_1_537 :
    Nat :=
  Nat.add ec95076_10076_1_444 ec95076_10076_1_415

@[reducible] noncomputable def ec95076_10076_1_540 :
    Nat :=
  ec95076_10076_1_21 ec95076_10076_1_530

@[reducible] noncomputable def ec95076_10076_1_544 :
    Nat :=
  Nat.add ec95076_10076_1_386 ec95076_10076_1_487

@[reducible] noncomputable def ec95076_10076_1_545 :
    Nat :=
  ec95076_10076_1_7 ec95076_10076_1_532

@[reducible] noncomputable def ec95076_10076_1_546 :
    Nat :=
  Nat.add ec95076_10076_1_437 ec95076_10076_1_443

@[reducible] noncomputable def ec95076_10076_1_548 :
    Nat :=
  Nat.add ec95076_10076_1_392 ec95076_10076_1_493

@[reducible] noncomputable def ec95076_10076_1_551 :
    Nat :=
  ec95076_10076_1_21 ec95076_10076_1_548

@[reducible] noncomputable def ec95076_10076_1_552 :
    Nat :=
  Nat.add ec95076_10076_1_529 ec95076_10076_1_401

@[reducible] noncomputable def ec95076_10076_1_555 :
    Nat :=
  ec95076_10076_1_7 ec95076_10076_1_552

@[reducible] noncomputable def ec95076_10076_1_558 :
    Nat :=
  Nat.add ec95076_10076_1_396 ec95076_10076_1_537

@[reducible] noncomputable def ec95076_10076_1_561 :
    Nat :=
  ec95076_10076_1_21 ec95076_10076_1_558

@[reducible] noncomputable def ec95076_10076_1_570 :
    Nat :=
  Nat.add ec95076_10076_1_546 ec95076_10076_1_425

@[reducible] noncomputable def ec95076_10076_1_571 :
    Nat :=
  ec95076_10076_1_21 ec95076_10076_1_570

@[reducible] noncomputable def ec95076_10076_1_583 :
    Nat :=
  Nat.add ec95076_10076_1_545 ec95076_10076_1_513

@[reducible] noncomputable def ec95076_10076_1_591 :
    Nat :=
  Nat.add ec95076_10076_1_528 ec95076_10076_1_544

@[reducible] noncomputable def ec95076_10076_1_606 :
    Nat :=
  Nat.add ec95076_10076_1_510 ec95076_10076_1_555

@[reducible] noncomputable def ec95076_10076_1_622 :
    Nat :=
  Nat.add ec95076_10076_1_525 ec95076_10076_1_571

@[reducible] noncomputable def ec95076_10076_1_623 :
    Nat :=
  Nat.add ec95076_10076_1_561 ec95076_10076_1_551

@[reducible] noncomputable def ec95076_10076_1_625 :
    Nat :=
  Nat.add ec95076_10076_1_514 ec95076_10076_1_583

@[reducible] noncomputable def ec95076_10076_1_630 :
    Nat :=
  Nat.add ec95076_10076_1_540 ec95076_10076_1_606

@[reducible] noncomputable def ec95076_10076_1_665 :
    Nat :=
  Nat.add ec95076_10076_1_622 ec95076_10076_1_623

@[reducible] noncomputable def ec95076_10076_1_666 :
    Nat :=
  Nat.add ec95076_10076_1_591 ec95076_10076_1_630

@[reducible] noncomputable def ec95076_10076_1_675 :
    Nat :=
  Nat.add ec95076_10076_1_625 ec95076_10076_1_665

@[reducible] noncomputable def ec95076_10212_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_6 (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_22

@[reducible] noncomputable def ec95076_10212_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_22

@[reducible] noncomputable def ec95076_10212_1_32 :
    Nat :=
  ec95076_10212_1_24 (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_33 :
    Nat :=
  ec95076_10212_1_26 (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_29

@[reducible] noncomputable def ec95076_10212_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_29

@[reducible] noncomputable def ec95076_10212_1_36 :
    Nat :=
  ec95076_10212_1_35 (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_37 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_10212_1_33

@[reducible] noncomputable def ec95076_10212_1_38 :
    Nat :=
  ec95076_10212_1_34 (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_39 :
    Nat :=
  ec95076_10212_1_26 ec95076_10212_1_7

@[reducible] noncomputable def ec95076_10212_1_40 :
    Nat :=
  Nat.mul (nat_lit 10000) ec95076_10212_1_32

@[reducible] noncomputable def ec95076_10212_1_42 :
    Nat :=
  ec95076_10212_1_35 ec95076_10212_1_1

@[reducible] noncomputable def ec95076_10212_1_43 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_10212_1_36

@[reducible] noncomputable def ec95076_10212_1_44 :
    Nat :=
  ec95076_10212_1_34 ec95076_10212_1_1

@[reducible] noncomputable def ec95076_10212_1_46 :
    Nat :=
  Nat.add ec95076_10212_1_36 (nat_lit 0)

@[reducible] noncomputable def ec95076_10212_1_51 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec95076_10212_1_37

@[reducible] noncomputable def ec95076_10212_1_53 :
    Nat :=
  ec95076_10212_1_34 ec95076_10212_1_19

@[reducible] noncomputable def ec95076_10212_1_54 :
    Nat :=
  ec95076_10212_1_35 ec95076_10212_1_19

@[reducible] noncomputable def ec95076_10212_1_55 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_10212_1_42

@[reducible] noncomputable def ec95076_10212_1_69 :
    Nat :=
  Nat.add ec95076_10212_1_44 ec95076_10212_1_38

@[reducible] noncomputable def ec95076_10212_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_10212_1_82

@[reducible] noncomputable def ec95076_10212_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_10212_1_82

@[reducible] noncomputable def ec95076_10212_1_85 :
    Nat :=
  ec95076_10212_1_83 (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_86 :
    Nat :=
  ec95076_10212_1_84 (nat_lit 1)

@[reducible] noncomputable def ec95076_10212_1_87 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_5

@[reducible] noncomputable def ec95076_10212_1_88 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_5

@[reducible] noncomputable def ec95076_10212_1_89 :
    Nat :=
  Nat.add (nat_lit 0) ec95076_10212_1_86

@[reducible] noncomputable def ec95076_10212_1_90 :
    Nat :=
  Nat.add ec95076_10212_1_69 ec95076_10212_1_54

@[reducible] noncomputable def ec95076_10212_1_92 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_15

@[reducible] noncomputable def ec95076_10212_1_93 :
    Nat :=
  Nat.mul (nat_lit 594) ec95076_10212_1_88

@[reducible] noncomputable def ec95076_10212_1_94 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_15

@[reducible] noncomputable def ec95076_10212_1_97 :
    Nat :=
  ec95076_10212_1_3 ec95076_10212_1_89

@[reducible] noncomputable def ec95076_10212_1_98 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_31

@[reducible] noncomputable def ec95076_10212_1_99 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_31

@[reducible] noncomputable def ec95076_10212_1_100 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_41

@[reducible] noncomputable def ec95076_10212_1_101 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_41

@[reducible] noncomputable def ec95076_10212_1_102 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_48

@[reducible] noncomputable def ec95076_10212_1_103 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_10212_1_100

@[reducible] noncomputable def ec95076_10212_1_104 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_48

@[reducible] noncomputable def ec95076_10212_1_105 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_52

@[reducible] noncomputable def ec95076_10212_1_107 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_52

@[reducible] noncomputable def ec95076_10212_1_109 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_10212_1_107

@[reducible] noncomputable def ec95076_10212_1_110 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_59

@[reducible] noncomputable def ec95076_10212_1_111 :
    Nat :=
  Nat.mul (nat_lit 256) ec95076_10212_1_105

@[reducible] noncomputable def ec95076_10212_1_112 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_59

@[reducible] noncomputable def ec95076_10212_1_113 :
    Nat :=
  Nat.add ec95076_10212_1_43 ec95076_10212_1_90

@[reducible] noncomputable def ec95076_10212_1_115 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_60

@[reducible] noncomputable def ec95076_10212_1_116 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_60

@[reducible] noncomputable def ec95076_10212_1_117 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_61

@[reducible] noncomputable def ec95076_10212_1_118 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_61

@[reducible] noncomputable def ec95076_10212_1_120 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_70

@[reducible] noncomputable def ec95076_10212_1_121 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_70

@[reducible] noncomputable def ec95076_10212_1_125 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_75

@[reducible] noncomputable def ec95076_10212_1_126 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_75

@[reducible] noncomputable def ec95076_10212_1_127 :
    Nat :=
  Nat.mul (nat_lit 15) ec95076_10212_1_126

@[reducible] noncomputable def ec95076_10212_1_128 :
    Nat :=
  Nat.mul (nat_lit 4) ec95076_10212_1_126

@[reducible] noncomputable def ec95076_10212_1_129 :
    Nat :=
  Nat.mul (nat_lit 6000) ec95076_10212_1_125

@[reducible] noncomputable def ec95076_10212_1_130 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_77

@[reducible] noncomputable def ec95076_10212_1_131 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_77

@[reducible] noncomputable def ec95076_10212_1_133 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_79

@[reducible] noncomputable def ec95076_10212_1_136 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_79

@[reducible] noncomputable def ec95076_10212_1_140 :
    Nat :=
  ec95076_10212_1_84 ec95076_10212_1_80

@[reducible] noncomputable def ec95076_10212_1_141 :
    Nat :=
  ec95076_10212_1_83 ec95076_10212_1_80

@[reducible] noncomputable def ec95076_10212_1_145 :
    Nat :=
  Nat.add ec95076_10212_1_85 ec95076_10212_1_87

@[reducible] noncomputable def ec95076_10212_1_146 :
    Nat :=
  ec95076_10212_1_3 ec95076_10212_1_145

@[reducible] noncomputable def ec95076_10212_1_147 :
    Nat :=
  Nat.add ec95076_10212_1_98 ec95076_10212_1_94

@[reducible] noncomputable def ec95076_10212_1_148 :
    Nat :=
  Nat.add ec95076_10212_1_88 ec95076_10212_1_101

@[reducible] noncomputable def ec95076_10212_1_149 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1531135)) ec95076_10212_1_148

@[reducible] noncomputable def ec95076_10212_1_150 :
    Nat :=
  ec95076_10212_1_2 ec95076_10212_1_147

@[reducible] noncomputable def ec95076_10212_1_152 :
    Nat :=
  Nat.add ec95076_10212_1_93 ec95076_10212_1_111

@[reducible] noncomputable def ec95076_10212_1_153 :
    Nat :=
  Nat.add ec95076_10212_1_103 ec95076_10212_1_102

@[reducible] noncomputable def ec95076_10212_1_154 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5980)) ec95076_10212_1_152

@[reducible] noncomputable def ec95076_10212_1_155 :
    Nat :=
  Nat.add ec95076_10212_1_109 ec95076_10212_1_104

@[reducible] noncomputable def ec95076_10212_1_156 :
    Nat :=
  Nat.add ec95076_10212_1_92 ec95076_10212_1_126

@[reducible] noncomputable def ec95076_10212_1_157 :
    Nat :=
  ec95076_10212_1_2 ec95076_10212_1_155

@[reducible] noncomputable def ec95076_10212_1_159 :
    Nat :=
  ec95076_10212_1_2 ec95076_10212_1_156

@[reducible] noncomputable def ec95076_10212_1_160 :
    Nat :=
  Nat.add ec95076_10212_1_112 ec95076_10212_1_121

@[reducible] noncomputable def ec95076_10212_1_161 :
    Nat :=
  Nat.add ec95076_10212_1_116 ec95076_10212_1_117

@[reducible] noncomputable def ec95076_10212_1_162 :
    Nat :=
  ec95076_10212_1_0 ec95076_10212_1_160

@[reducible] noncomputable def ec95076_10212_1_163 :
    Nat :=
  Nat.add ec95076_10212_1_129 ec95076_10212_1_115

@[reducible] noncomputable def ec95076_10212_1_167 :
    Nat :=
  ec95076_10212_1_0 ec95076_10212_1_163

@[reducible] noncomputable def ec95076_10212_1_169 :
    Nat :=
  Nat.add ec95076_10212_1_120 ec95076_10212_1_128

@[reducible] noncomputable def ec95076_10212_1_170 :
    Nat :=
  Nat.add ec95076_10212_1_141 ec95076_10212_1_118

@[reducible] noncomputable def ec95076_10212_1_171 :
    Nat :=
  ec95076_10212_1_0 ec95076_10212_1_169

@[reducible] noncomputable def ec95076_10212_1_172 :
    Nat :=
  ec95076_10212_1_0 ec95076_10212_1_170

@[reducible] noncomputable def ec95076_10212_1_173 :
    Nat :=
  Nat.add ec95076_10212_1_136 ec95076_10212_1_127

@[reducible] noncomputable def ec95076_10212_1_174 :
    Nat :=
  Nat.add ec95076_10212_1_133 ec95076_10212_1_131

@[reducible] noncomputable def ec95076_10212_1_175 :
    Nat :=
  Nat.add ec95076_10212_1_130 ec95076_10212_1_140

@[reducible] noncomputable def ec95076_10212_1_176 :
    Nat :=
  ec95076_10212_1_0 ec95076_10212_1_174

@[reducible] noncomputable def ec95076_10212_1_177 :
    Nat :=
  ec95076_10212_1_0 ec95076_10212_1_173

@[reducible] noncomputable def ec95076_10212_1_178 :
    Nat :=
  ec95076_10212_1_0 ec95076_10212_1_175

@[reducible] noncomputable def ec95076_10212_1_179 :
    Nat :=
  Nat.add ec95076_10212_1_154 ec95076_10212_1_97

@[reducible] noncomputable def ec95076_10212_1_181 :
    Nat :=
  Nat.add ec95076_10212_1_153 ec95076_10212_1_99

@[reducible] noncomputable def ec95076_10212_1_183 :
    Nat :=
  ec95076_10212_1_2 ec95076_10212_1_181

@[reducible] noncomputable def ec95076_10212_1_187 :
    Nat :=
  Nat.add ec95076_10212_1_161 ec95076_10212_1_110

@[reducible] noncomputable def ec95076_10212_1_188 :
    Nat :=
  ec95076_10212_1_0 ec95076_10212_1_187

@[reducible] noncomputable def ec95076_10212_1_190 :
    Nat :=
  Nat.add ec95076_10212_1_146 ec95076_10212_1_171

@[reducible] noncomputable def ec95076_10212_1_191 :
    Nat :=
  Nat.add ec95076_10212_1_157 ec95076_10212_1_159

@[reducible] noncomputable def ec95076_10212_1_192 :
    Nat :=
  Nat.add ec95076_10212_1_177 ec95076_10212_1_150

@[reducible] noncomputable def ec95076_10212_1_193 :
    Nat :=
  Nat.add ec95076_10212_1_183 ec95076_10212_1_149

@[reducible] noncomputable def ec95076_10212_1_195 :
    Nat :=
  Nat.add ec95076_10212_1_178 ec95076_10212_1_162

@[reducible] noncomputable def ec95076_10212_1_196 :
    Nat :=
  Nat.add ec95076_10212_1_176 ec95076_10212_1_167

@[reducible] noncomputable def ec95076_10212_1_206 :
    Nat :=
  Nat.add ec95076_10212_1_188 ec95076_10212_1_172

@[reducible] noncomputable def ec95076_10212_1_208 :
    Nat :=
  Nat.add ec95076_10212_1_179 ec95076_10212_1_190

@[reducible] noncomputable def ec95076_10212_1_210 :
    Nat :=
  Nat.add ec95076_10212_1_193 ec95076_10212_1_191

@[reducible] noncomputable def ec95076_10212_1_211 :
    Nat :=
  Nat.add ec95076_10212_1_196 ec95076_10212_1_192

@[reducible] noncomputable def ec95076_10212_1_213 :
    Nat :=
  Nat.add ec95076_10212_1_195 ec95076_10212_1_206

@[reducible] noncomputable def ec95076_10212_1_221 :
    Nat :=
  Nat.add ec95076_10212_1_208 ec95076_10212_1_211

@[reducible] noncomputable def ec95076_10212_1_237 :
    Nat :=
  Nat.add ec95076_10212_1_210 ec95076_10212_1_213

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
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

/-! ## Global cable compatibility -/

def wireCases : Option (States s) → s.Wiring
  | none => hotWire s
  | some z => wire z

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.Host
end
end
end


