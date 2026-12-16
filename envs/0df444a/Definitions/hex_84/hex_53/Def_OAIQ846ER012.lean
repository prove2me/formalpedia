-- Prove2me | Definitions.hex_84.hex_53.Def_OAIQ846ER012
-- name    : OAIQ846ER012
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:31:09.743798+00:00
-- url     : https://prove2.me/theorems/8453283f-45f1-5cad-888b-c6cd7570f603
-- title:
--   Definitions bundle OAIQ846ER012 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2052 declarations of OpenAI's Lean: 2043 definitions, 3 inductive types or structures, 5 theorems and 1 other declaration. The definitions and types are `OAI.LinearAlgebra.SpectralBooks.marginal`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Covered`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Includes`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.Sub`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup.E`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.Setup.H`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.Law`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.Market`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.Market.Fits`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.Market.Trade`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.Market.X`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.Market.limits`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.cost`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.halfCost`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.transform`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.weight`, `OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure.weighted`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1604_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1604_1_118`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1604_1_119`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1604_1_121`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1604_1_127`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1604_1_130`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1604_1_131`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1890_1_105`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1890_1_113`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1890_1_13`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1890_1_14`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1890_1_15`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1890_1_16`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1890_1_33`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1890_1_73`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4696_1_110`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4696_1_12`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4696_1_13`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4696_1_14`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4696_1_19`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4696_1_20`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4696_1_24`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4696_1_35` and 2006 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_Clock_Formula_Assemble`, `ExtendedRiemannHypothesis_Clock_Geometry_Frame`, `ExtendedRiemannHypothesis_Clock_Geometry_Grid`, `ExtendedRiemannHypothesis_Clock_Geometry_Peel`, `ExtendedRiemannHypothesis_Clock_Integer_Estimates`, `ExtendedRiemannHypothesis_Clock_Peel_Job`, `ExtendedRiemannHypothesis_Clock_Upgrade_Sizing`, `ExtendedRiemannHypothesis_Clock_Window_Credit`, `ExtendedRiemannHypothesis_Comparison_LowBudget`, `ExtendedRiemannHypothesis_DigitSum_Estimates`, `ExtendedRiemannHypothesis_Marginal_Interpolation`, `ExtendedRiemannHypothesis_Marginal_WittInterpolation`, `ExtendedRiemannHypothesis_Pressure_Bose_Mono`, `ExtendedRiemannHypothesis_Pressure_Exchange_Paired`, `ExtendedRiemannHypothesis_Pressure_Exchange_TagPressure`, `ExtendedRiemannHypothesis_Pressure_Mask_Envelope`, `ExtendedRiemannHypothesis_Pressure_Mask_ProofExtrusion`, `ExtendedRiemannHypothesis_Pressure_Measure_Sandwich`, `ExtendedRiemannHypothesis_Pressure_Measure_Unique`, `ExtendedRiemannHypothesis_Pressure_Sector_Placement`, `ExtendedRiemannHypothesis_Pressure_Sector_Wire`, `ExtendedRiemannHypothesis_Pressure_Tag_Dwork`, `ExtendedRiemannHypothesis_Primes_Round_BandLift`, `ExtendedRiemannHypothesis_Primes_Round_Sampling`, `ExtendedRiemannHypothesis_Resonance_Construct_Pulse`, `ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry`, `ExtendedRiemannHypothesis_Resonance_Geometry_Fraction`, `ExtendedRiemannHypothesis_Resonance_Propagate_LowBand`, `ExtendedRiemannHypothesis_Resonance_Secant_Accounting`, `ExtendedRiemannHypothesis_Resonance_Seed_Extract`, `ExtendedRiemannHypothesis_Resonance_Seed_Localize`, `ExtendedRiemannHypothesis_Resonance_Tangent_Boost`, `ExtendedRiemannHypothesis_Resonance_Tangent_Locate`, `ExtendedRiemannHypothesis_Resonance_Tangent_Zones`, `SpectralBooks_FlatPatch`, `Transcendence_Arith_Gauge_Basic`, `Transcendence_Shared_Batcher`, `Transcendence_Shared_SpectralBooks_Energy`, `Transcendence_Shared_SpectralBooks_Fermion`, `Transcendence_Shared_SpectralBooks_Kernel`, `Transcendence_Shared_Wave`.
--
--   **Imports.** It imports the bundles `OAIQ846ER000`, `OAIQ846ER001` and `OAIQ846ER002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER019`, `OAIQ846ER020`, `OAIQ846ER021`, `OAIQ846ER022`, `OAIQ846ER023` and `OAIQ846ER043`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.ec11169_2319_1_3482_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4084_q846`, `ec4519_5863_1_194_q846` and `ec4519_5863_1_255_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Extraction.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Sensors.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.lowOK_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_157_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_99_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.rates_q846`, `ec4519_5863_1_194_q846` and `ec4519_5863_1_255_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.GradedMonoid
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Group.Submonoid.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Cone.Extension
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Meromorphic.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sign
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Order.MinMax
import Mathlib.Probability.Distributions.Gaussian.Fernique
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
import Mathlib.RingTheory.Localization.Defs
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001
import Definitions.hex_27.hex_ee.Def_OAIQ846ER002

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

@[reducible] noncomputable def ec7940_839_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec7940_839_1_46

@[reducible] noncomputable def ec7940_839_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_839_1_46

@[reducible] noncomputable def ec7940_839_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_839_1_46

@[reducible] noncomputable def ec7940_1604_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1604_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1604_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1604_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1604_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1604_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1604_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1890_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1890_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec7940_1890_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec7940_1890_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec7940_1890_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1890_1_16

@[reducible] noncomputable def ec7940_1890_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1890_1_62

@[reducible] noncomputable def ec7940_1890_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec7940_1890_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec7940_1890_1_105

@[reducible] noncomputable def ec7940_4696_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec7940_4696_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec7940_4696_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec7940_4696_1_19 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec7940_4696_1_20 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec7940_4696_1_24 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec7940_4696_1_0 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec7940_4696_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_4696_1_14

@[reducible] noncomputable def ec7940_4696_1_47 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_24 p)

@[reducible] noncomputable def ec7940_4696_1_54 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec7940_4696_1_20 p)

@[reducible] noncomputable def ec7940_4696_1_57 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_4696_1_54 p)

@[reducible] noncomputable def ec7940_4696_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec7940_4806_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec7940_4806_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec7940_4806_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec7940_4806_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec7940_4806_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_4806_1_12

@[reducible] noncomputable def ec7940_4806_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec7940_4806_1_95

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Frame
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Angular clock coordinates

Clock frame for a high-seed summand (geometry `ClockTriple`).
* `ell P` measures the vertical displacement from the slope of the bit sector in
  units of the gap between bit and anchor sectors.
* `lag t P` is `P 0 - t * ell P`. Thus, in the region `ell > 0`, the sign of
  `lag t` expresses time `(P 0)/(ell P)` compared to `t`.

Time is only needed near the path from the anchor to an endpoint. We restrict time to
`[L,H] = [1 - 1/q, 1 + 3/q]`, and later use a grid on that interval for fan splits.
This simpler time assignment (only bin times are used, no global Lipschitz clock
required) will suffice also in Peel.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable (p : Params)

@[reducible] noncomputable def ec76579_1706_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec76579_1706_1_17

@[reducible] noncomputable def ec76579_1706_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec76579_1706_1_20

@[reducible] noncomputable def ec76579_1706_1_42 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_37

@[reducible] noncomputable def ec76579_1706_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_26

@[reducible] noncomputable def ec76579_1706_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec76579_1706_1_20

@[reducible] noncomputable def ec76579_1706_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_37

@[reducible] noncomputable def ec76579_1706_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec76579_1706_1_19

@[reducible] noncomputable def ec76579_1706_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_26

@[reducible] noncomputable def ec76579_1706_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76579_1706_1_21

@[reducible] noncomputable def ec76579_1706_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76579_1706_1_16

@[reducible] noncomputable def ec76579_1706_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec76579_1706_1_15

@[reducible] noncomputable def ec76579_1706_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76579_1706_1_18

@[reducible] noncomputable def ec76579_1706_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76579_1706_1_19

@[reducible] noncomputable def ec76579_1706_1_54 :
    Nat :=
  ec76579_1706_1_42 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_57 :
    Nat :=
  ec76579_1706_1_48 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_64 :
    Nat :=
  ec76579_1706_1_46 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_74 :
    Nat :=
  ec76579_1706_1_44 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) ec76579_1706_1_39

@[reducible] noncomputable def ec76579_1706_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_59

@[reducible] noncomputable def ec76579_1706_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_71

@[reducible] noncomputable def ec76579_1706_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_62

@[reducible] noncomputable def ec76579_1706_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1785) ec76579_1706_1_39

@[reducible] noncomputable def ec76579_1706_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec76579_1706_1_39

@[reducible] noncomputable def ec76579_1706_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_68

@[reducible] noncomputable def ec76579_1706_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec76579_1706_1_39

@[reducible] noncomputable def ec76579_1706_1_84 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_61

@[reducible] noncomputable def ec76579_1706_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_68

@[reducible] noncomputable def ec76579_1706_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_62

@[reducible] noncomputable def ec76579_1706_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_67

@[reducible] noncomputable def ec76579_1706_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_61

@[reducible] noncomputable def ec76579_1706_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) ec76579_1706_1_39

@[reducible] noncomputable def ec76579_1706_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_67

@[reducible] noncomputable def ec76579_1706_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 595) ec76579_1706_1_39

@[reducible] noncomputable def ec76579_1706_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2553) ec76579_1706_1_39

@[reducible] noncomputable def ec76579_1706_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_71

@[reducible] noncomputable def ec76579_1706_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_59

@[reducible] noncomputable def ec76579_1706_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_60

@[reducible] noncomputable def ec76579_1706_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_60

@[reducible] noncomputable def ec76579_1706_1_99 :
    Nat :=
  ec76579_1706_1_78 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_102 :
    Nat :=
  ec76579_1706_1_82 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_103 :
    Nat :=
  ec76579_1706_1_86 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_108 :
    Nat :=
  ec76579_1706_1_92 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_111 :
    Nat :=
  ec76579_1706_1_44 ec76579_1706_1_11

@[reducible] noncomputable def ec76579_1706_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76579_1706_1_94

@[reducible] noncomputable def ec76579_1706_1_113 :
    Nat :=
  ec76579_1706_1_46 ec76579_1706_1_4

@[reducible] noncomputable def ec76579_1706_1_115 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1706_1_54

@[reducible] noncomputable def ec76579_1706_1_116 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec76579_1706_1_64

@[reducible] noncomputable def ec76579_1706_1_117 :
    Nat :=
  ec76579_1706_1_88 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_118 :
    Nat :=
  ec76579_1706_1_84 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_120 :
    Nat :=
  ec76579_1706_1_79 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_121 :
    Nat :=
  ec76579_1706_1_95 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_123 :
    Nat :=
  ec76579_1706_1_87 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_126 :
    Nat :=
  ec76579_1706_1_77 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_128 :
    Nat :=
  ec76579_1706_1_89 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_129 :
    Nat :=
  ec76579_1706_1_96 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_130 :
    Nat :=
  ec76579_1706_1_98 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_132 :
    Nat :=
  ec76579_1706_1_97 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_135 :
    Nat :=
  ec76579_1706_1_42 ec76579_1706_1_4

@[reducible] noncomputable def ec76579_1706_1_136 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1706_1_74

@[reducible] noncomputable def ec76579_1706_1_137 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_100

@[reducible] noncomputable def ec76579_1706_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_100

@[reducible] noncomputable def ec76579_1706_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1706_1_101

@[reducible] noncomputable def ec76579_1706_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1706_1_101

@[reducible] noncomputable def ec76579_1706_1_144 :
    Nat :=
  ec76579_1706_1_137 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_146 :
    Nat :=
  Nat.mul (nat_lit 1000) ec76579_1706_1_111

@[reducible] noncomputable def ec76579_1706_1_148 :
    Nat :=
  Nat.add ec76579_1706_1_113 (nat_lit 0)

@[reducible] noncomputable def ec76579_1706_1_150 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1706_1_129

@[reducible] noncomputable def ec76579_1706_1_151 :
    Nat :=
  ec76579_1706_1_95 ec76579_1706_1_5

@[reducible] noncomputable def ec76579_1706_1_152 :
    Nat :=
  Nat.mul (nat_lit 2553) ec76579_1706_1_121

@[reducible] noncomputable def ec76579_1706_1_155 :
    Nat :=
  ec76579_1706_1_78 ec76579_1706_1_5

@[reducible] noncomputable def ec76579_1706_1_157 :
    Nat :=
  Nat.mul (nat_lit 1275) ec76579_1706_1_117

@[reducible] noncomputable def ec76579_1706_1_158 :
    Nat :=
  ec76579_1706_1_140 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_159 :
    Nat :=
  Nat.mul (nat_lit 1275) ec76579_1706_1_108

@[reducible] noncomputable def ec76579_1706_1_160 :
    Nat :=
  Nat.mul (nat_lit 1275) ec76579_1706_1_126

@[reducible] noncomputable def ec76579_1706_1_161 :
    Nat :=
  ec76579_1706_1_96 ec76579_1706_1_13

@[reducible] noncomputable def ec76579_1706_1_162 :
    Nat :=
  ec76579_1706_1_77 ec76579_1706_1_13

@[reducible] noncomputable def ec76579_1706_1_163 :
    Nat :=
  ec76579_1706_1_98 ec76579_1706_1_12

@[reducible] noncomputable def ec76579_1706_1_164 :
    Nat :=
  ec76579_1706_1_79 ec76579_1706_1_7

@[reducible] noncomputable def ec76579_1706_1_165 :
    Nat :=
  ec76579_1706_1_143 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_167 :
    Nat :=
  ec76579_1706_1_92 ec76579_1706_1_3

@[reducible] noncomputable def ec76579_1706_1_169 :
    Nat :=
  ec76579_1706_1_88 ec76579_1706_1_3

@[reducible] noncomputable def ec76579_1706_1_170 :
    Nat :=
  ec76579_1706_1_97 ec76579_1706_1_12

@[reducible] noncomputable def ec76579_1706_1_171 :
    Nat :=
  ec76579_1706_1_84 ec76579_1706_1_1

@[reducible] noncomputable def ec76579_1706_1_174 :
    Nat :=
  ec76579_1706_1_82 ec76579_1706_1_6

@[reducible] noncomputable def ec76579_1706_1_175 :
    Nat :=
  Nat.mul (nat_lit 297) ec76579_1706_1_120

@[reducible] noncomputable def ec76579_1706_1_176 :
    Nat :=
  Nat.mul (nat_lit 2553) ec76579_1706_1_129

@[reducible] noncomputable def ec76579_1706_1_177 :
    Nat :=
  ec76579_1706_1_86 ec76579_1706_1_6

@[reducible] noncomputable def ec76579_1706_1_178 :
    Nat :=
  Nat.mul (nat_lit 595) ec76579_1706_1_128

@[reducible] noncomputable def ec76579_1706_1_180 :
    Nat :=
  ec76579_1706_1_138 (nat_lit 1)

@[reducible] noncomputable def ec76579_1706_1_181 :
    Nat :=
  Nat.mul (nat_lit 2553) ec76579_1706_1_99

@[reducible] noncomputable def ec76579_1706_1_182 :
    Nat :=
  ec76579_1706_1_87 ec76579_1706_1_7

@[reducible] noncomputable def ec76579_1706_1_183 :
    Nat :=
  ec76579_1706_1_89 ec76579_1706_1_1

@[reducible] noncomputable def ec76579_1706_1_184 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec76579_1706_1_142

@[reducible] noncomputable def ec76579_1706_1_186 :
    Nat → Nat :=
  Nat.add ec76579_1706_1_181

@[reducible] noncomputable def ec76579_1706_1_188 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec76579_1706_1_115

@[reducible] noncomputable def ec76579_1706_1_189 :
    Nat :=
  ec76579_1706_1_77 ec76579_1706_1_31

@[reducible] noncomputable def ec76579_1706_1_190 :
    Nat :=
  ec76579_1706_1_92 ec76579_1706_1_36

@[reducible] noncomputable def ec76579_1706_1_191 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1706_1_163

@[reducible] noncomputable def ec76579_1706_1_192 :
    Nat :=
  ec76579_1706_1_96 ec76579_1706_1_31

@[reducible] noncomputable def ec76579_1706_1_193 :
    Nat :=
  ec76579_1706_1_84 ec76579_1706_1_28

@[reducible] noncomputable def ec76579_1706_1_194 :
    Nat :=
  Nat.mul (nat_lit 64) ec76579_1706_1_167

@[reducible] noncomputable def ec76579_1706_1_195 :
    Nat :=
  Nat.mul (nat_lit 3) ec76579_1706_1_144

@[reducible] noncomputable def ec76579_1706_1_196 :
    Nat :=
  ec76579_1706_1_79 ec76579_1706_1_24

@[reducible] noncomputable def ec76579_1706_1_197 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1706_1_151

@[reducible] noncomputable def ec76579_1706_1_198 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1706_1_161

@[reducible] noncomputable def ec76579_1706_1_199 :
    Nat :=
  ec76579_1706_1_87 ec76579_1706_1_24

@[reducible] noncomputable def ec76579_1706_1_200 :
    Nat :=
  ec76579_1706_1_98 ec76579_1706_1_32

@[reducible] noncomputable def ec76579_1706_1_201 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1706_1_171

@[reducible] noncomputable def ec76579_1706_1_202 :
    Nat :=
  ec76579_1706_1_89 ec76579_1706_1_28

@[reducible] noncomputable def ec76579_1706_1_203 :
    Nat :=
  Nat.mul (nat_lit 891) ec76579_1706_1_165

@[reducible] noncomputable def ec76579_1706_1_204 :
    Nat → Nat :=
  Nat.add ec76579_1706_1_188

@[reducible] noncomputable def ec76579_1706_1_205 :
    Nat :=
  ec76579_1706_1_97 ec76579_1706_1_32

@[reducible] noncomputable def ec76579_1706_1_206 :
    Nat :=
  ec76579_1706_1_88 ec76579_1706_1_36

@[reducible] noncomputable def ec76579_1706_1_207 :
    Nat :=
  ec76579_1706_1_137 ec76579_1706_1_14

@[reducible] noncomputable def ec76579_1706_1_208 :
    Nat :=
  ec76579_1706_1_138 ec76579_1706_1_14

@[reducible] noncomputable def ec76579_1706_1_209 :
    Nat :=
  ec76579_1706_1_78 ec76579_1706_1_34

@[reducible] noncomputable def ec76579_1706_1_210 :
    Nat :=
  ec76579_1706_1_143 ec76579_1706_1_8

@[reducible] noncomputable def ec76579_1706_1_211 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1706_1_174

@[reducible] noncomputable def ec76579_1706_1_212 :
    Nat :=
  ec76579_1706_1_140 ec76579_1706_1_8

@[reducible] noncomputable def ec76579_1706_1_213 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1706_1_155

@[reducible] noncomputable def ec76579_1706_1_214 :
    Nat :=
  ec76579_1706_1_82 ec76579_1706_1_35

@[reducible] noncomputable def ec76579_1706_1_216 :
    Nat :=
  ec76579_1706_1_95 ec76579_1706_1_34

@[reducible] noncomputable def ec76579_1706_1_217 :
    Nat :=
  ec76579_1706_1_86 ec76579_1706_1_35

@[reducible] noncomputable def ec76579_1706_1_218 :
    Nat :=
  Nat.mul (nat_lit 3) ec76579_1706_1_183

@[reducible] noncomputable def ec76579_1706_1_219 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 163007)) ec76579_1706_1_150

@[reducible] noncomputable def ec76579_1706_1_220 :
    Nat :=
  ec76579_1706_1_140 ec76579_1706_1_23

@[reducible] noncomputable def ec76579_1706_1_221 :
    Nat :=
  ec76579_1706_1_143 ec76579_1706_1_23

@[reducible] noncomputable def ec76579_1706_1_222 :
    Nat :=
  Nat.mul (nat_lit 64) ec76579_1706_1_192

@[reducible] noncomputable def ec76579_1706_1_223 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1706_1_216

@[reducible] noncomputable def ec76579_1706_1_224 :
    Nat :=
  ec76579_1706_1_137 ec76579_1706_1_27

@[reducible] noncomputable def ec76579_1706_1_225 :
    Nat :=
  ec76579_1706_1_138 ec76579_1706_1_27

@[reducible] noncomputable def ec76579_1706_1_227 :
    Nat :=
  Nat.mul (nat_lit 595) ec76579_1706_1_217

@[reducible] noncomputable def ec76579_1706_1_228 :
    Nat :=
  Nat.mul (nat_lit 594) ec76579_1706_1_205

@[reducible] noncomputable def ec76579_1706_1_229 :
    Nat :=
  Nat.mul (nat_lit 64) ec76579_1706_1_206

@[reducible] noncomputable def ec76579_1706_1_230 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1706_1_209

@[reducible] noncomputable def ec76579_1706_1_231 :
    Nat :=
  Nat.mul (nat_lit 6) ec76579_1706_1_196

@[reducible] noncomputable def ec76579_1706_1_232 :
    Nat :=
  Nat.mul (nat_lit 1785) ec76579_1706_1_207

@[reducible] noncomputable def ec76579_1706_1_233 :
    Nat :=
  Nat.mul (nat_lit 128) ec76579_1706_1_199

@[reducible] noncomputable def ec76579_1706_1_234 :
    Nat :=
  Nat.mul (nat_lit 6) ec76579_1706_1_210

@[reducible] noncomputable def ec76579_1706_1_235 :
    Nat :=
  ec76579_1706_1_140 ec76579_1706_1_55

@[reducible] noncomputable def ec76579_1706_1_236 :
    Nat :=
  ec76579_1706_1_137 ec76579_1706_1_73

@[reducible] noncomputable def ec76579_1706_1_237 :
    Nat :=
  Nat.mul (nat_lit 64) ec76579_1706_1_220

@[reducible] noncomputable def ec76579_1706_1_238 :
    Nat :=
  ec76579_1706_1_138 ec76579_1706_1_73

@[reducible] noncomputable def ec76579_1706_1_239 :
    Nat :=
  ec76579_1706_1_143 ec76579_1706_1_55

@[reducible] noncomputable def ec76579_1706_1_240 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1706_1_238

@[reducible] noncomputable def ec76579_1706_1_241 :
    Nat :=
  Nat.add ec76579_1706_1_116 ec76579_1706_1_135

@[reducible] noncomputable def ec76579_1706_1_243 :
    Nat :=
  Nat.add ec76579_1706_1_57 ec76579_1706_1_146

@[reducible] noncomputable def ec76579_1706_1_256 :
    Nat :=
  Nat.add ec76579_1706_1_132 ec76579_1706_1_200

@[reducible] noncomputable def ec76579_1706_1_257 :
    Nat :=
  Nat.add ec76579_1706_1_214 ec76579_1706_1_103

@[reducible] noncomputable def ec76579_1706_1_262 :
    Nat :=
  ec76579_1706_1_204 ec76579_1706_1_148

@[reducible] noncomputable def ec76579_1706_1_263 :
    Nat :=
  Nat.add ec76579_1706_1_180 ec76579_1706_1_207

@[reducible] noncomputable def ec76579_1706_1_264 :
    Nat :=
  Nat.add ec76579_1706_1_201 ec76579_1706_1_178

@[reducible] noncomputable def ec76579_1706_1_265 :
    Nat :=
  Nat.add ec76579_1706_1_197 ec76579_1706_1_181

@[reducible] noncomputable def ec76579_1706_1_266 :
    Nat :=
  Nat.add ec76579_1706_1_216 ec76579_1706_1_155

@[reducible] noncomputable def ec76579_1706_1_267 :
    Nat :=
  Nat.add ec76579_1706_1_176 ec76579_1706_1_198

@[reducible] noncomputable def ec76579_1706_1_268 :
    Nat :=
  Nat.add ec76579_1706_1_151 ec76579_1706_1_209

@[reducible] noncomputable def ec76579_1706_1_269 :
    Nat :=
  Nat.add ec76579_1706_1_155 ec76579_1706_1_209

@[reducible] noncomputable def ec76579_1706_1_270 :
    Nat :=
  ec76579_1706_1_186 ec76579_1706_1_213

@[reducible] noncomputable def ec76579_1706_1_271 :
    Nat :=
  Nat.add ec76579_1706_1_165 ec76579_1706_1_212

@[reducible] noncomputable def ec76579_1706_1_272 :
    Nat :=
  Nat.add ec76579_1706_1_162 ec76579_1706_1_189

@[reducible] noncomputable def ec76579_1706_1_273 :
    Nat :=
  Nat.add ec76579_1706_1_190 ec76579_1706_1_169

@[reducible] noncomputable def ec76579_1706_1_276 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec76579_1706_1_256

@[reducible] noncomputable def ec76579_1706_1_277 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 594)) ec76579_1706_1_257

@[reducible] noncomputable def ec76579_1706_1_280 :
    Nat :=
  Nat.add ec76579_1706_1_159 ec76579_1706_1_229

@[reducible] noncomputable def ec76579_1706_1_281 :
    Nat :=
  Nat.add ec76579_1706_1_160 ec76579_1706_1_222

@[reducible] noncomputable def ec76579_1706_1_282 :
    Nat :=
  Nat.add ec76579_1706_1_231 ec76579_1706_1_182

@[reducible] noncomputable def ec76579_1706_1_283 :
    Nat :=
  Nat.add ec76579_1706_1_175 ec76579_1706_1_233

@[reducible] noncomputable def ec76579_1706_1_284 :
    Nat :=
  Nat.add ec76579_1706_1_193 ec76579_1706_1_218

@[reducible] noncomputable def ec76579_1706_1_285 :
    Nat :=
  ec76579_1706_1_186 ec76579_1706_1_230

@[reducible] noncomputable def ec76579_1706_1_287 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec76579_1706_1_264

@[reducible] noncomputable def ec76579_1706_1_288 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 767)) ec76579_1706_1_263

@[reducible] noncomputable def ec76579_1706_1_289 :
    Nat :=
  ec76579_1706_1_10 ec76579_1706_1_269

@[reducible] noncomputable def ec76579_1706_1_292 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec76579_1706_1_272

@[reducible] noncomputable def ec76579_1706_1_293 :
    Nat :=
  ec76579_1706_1_10 ec76579_1706_1_268

@[reducible] noncomputable def ec76579_1706_1_294 :
    Nat :=
  ec76579_1706_1_9 ec76579_1706_1_273

@[reducible] noncomputable def ec76579_1706_1_296 :
    Nat :=
  ec76579_1706_1_9 ec76579_1706_1_267

@[reducible] noncomputable def ec76579_1706_1_297 :
    Nat :=
  ec76579_1706_1_10 ec76579_1706_1_266

@[reducible] noncomputable def ec76579_1706_1_298 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 383)) ec76579_1706_1_271

@[reducible] noncomputable def ec76579_1706_1_300 :
    Nat :=
  Nat.add ec76579_1706_1_228 ec76579_1706_1_191

@[reducible] noncomputable def ec76579_1706_1_301 :
    Nat :=
  Nat.add ec76579_1706_1_211 ec76579_1706_1_227

@[reducible] noncomputable def ec76579_1706_1_303 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec76579_1706_1_282

@[reducible] noncomputable def ec76579_1706_1_304 :
    Nat :=
  ec76579_1706_1_10 ec76579_1706_1_281

@[reducible] noncomputable def ec76579_1706_1_305 :
    Nat :=
  ec76579_1706_1_10 ec76579_1706_1_284

@[reducible] noncomputable def ec76579_1706_1_306 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec76579_1706_1_283

@[reducible] noncomputable def ec76579_1706_1_312 :
    Nat :=
  Nat.add ec76579_1706_1_234 ec76579_1706_1_221

@[reducible] noncomputable def ec76579_1706_1_313 :
    Nat :=
  Nat.add ec76579_1706_1_203 ec76579_1706_1_237

@[reducible] noncomputable def ec76579_1706_1_314 :
    Nat :=
  Nat.add ec76579_1706_1_195 ec76579_1706_1_236

@[reducible] noncomputable def ec76579_1706_1_321 :
    Real :=
  ec76579_1706_1_226 ec76579_1706_1_242

@[reducible] noncomputable def ec76579_1706_1_323 :
    Nat :=
  Nat.add ec76579_1706_1_240 ec76579_1706_1_232

@[reducible] noncomputable def ec76579_1706_1_326 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76579_1706_1_325

@[reducible] noncomputable def ec76579_1706_1_351 :
    Nat :=
  Nat.add ec76579_1706_1_219 ec76579_1706_1_292

@[reducible] noncomputable def ec76579_1706_1_360 :
    Nat :=
  Nat.add ec76579_1706_1_225 ec76579_1706_1_314

@[reducible] noncomputable def ec76579_1706_1_367 :
    Nat :=
  Nat.add ec76579_1706_1_312 ec76579_1706_1_235

@[reducible] noncomputable def ec76579_1706_1_375 :
    Nat :=
  ec76579_1706_1_10 ec76579_1706_1_360

@[reducible] noncomputable def ec76579_1706_1_384 :
    Nat :=
  ec76579_1706_1_9 ec76579_1706_1_367

@[reducible] noncomputable def ec76579_1706_1_402 :
    Nat :=
  Nat.add ec76579_1706_1_280 ec76579_1706_1_294

@[reducible] noncomputable def ec76579_1706_1_409 :
    Nat :=
  Nat.add ec76579_1706_1_285 ec76579_1706_1_297

@[reducible] noncomputable def ec76579_1706_1_430 :
    Nat :=
  Nat.add ec76579_1706_1_304 ec76579_1706_1_296

@[reducible] noncomputable def ec76579_1706_1_452 :
    Nat :=
  Nat.add ec76579_1706_1_313 ec76579_1706_1_384

@[reducible] noncomputable def ec76579_1706_1_453 :
    Nat :=
  Nat.add ec76579_1706_1_323 ec76579_1706_1_375

@[reducible] noncomputable def ec76579_1811_1g1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec76579_1811_1g1_13

@[reducible] noncomputable def ec76579_1811_1g1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1811_1g1_23

@[reducible] noncomputable def ec76579_1811_1g1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1811_1g1_20

@[reducible] noncomputable def ec76579_1811_1g1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1811_1g1_20

@[reducible] noncomputable def ec76579_1811_1g1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1811_1g1_23

@[reducible] noncomputable def ec76579_1811_1g1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76579_1811_1g1_13

@[reducible] noncomputable def ec76579_1811_1g1_32 :
    Nat :=
  ec76579_1811_1g1_29 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_34 :
    Nat :=
  ec76579_1811_1g1_27 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_35 :
    Nat :=
  ec76579_1811_1g1_28 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_37 :
    Nat :=
  ec76579_1811_1g1_26 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_51 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1811_1g1_34

@[reducible] noncomputable def ec76579_1811_1g1_52 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1811_1g1_32

@[reducible] noncomputable def ec76579_1811_1g1_55 :
    Nat :=
  ec76579_1811_1g1_27 ec76579_1811_1g1_3

@[reducible] noncomputable def ec76579_1811_1g1_56 :
    Nat :=
  Nat.mul (nat_lit 10) ec76579_1811_1g1_35

@[reducible] noncomputable def ec76579_1811_1g1_57 :
    Nat :=
  ec76579_1811_1g1_29 ec76579_1811_1g1_2

@[reducible] noncomputable def ec76579_1811_1g1_58 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec76579_1811_1g1_37

@[reducible] noncomputable def ec76579_1811_1g1_65 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec76579_1811_1g1_52

@[reducible] noncomputable def ec76579_1811_1g1_66 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec76579_1811_1g1_51

@[reducible] noncomputable def ec76579_1811_1g1_79 :
    Nat :=
  Nat.add ec76579_1811_1g1_58 ec76579_1811_1g1_57

@[reducible] noncomputable def ec76579_1811_1g1_80 :
    Nat :=
  Nat.add ec76579_1811_1g1_56 ec76579_1811_1g1_55

@[reducible] noncomputable def ec76579_1811_1g1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1811_1g1_126

@[reducible] noncomputable def ec76579_1811_1g1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1811_1g1_126

@[reducible] noncomputable def ec76579_1811_1g1_130 :
    Nat :=
  ec76579_1811_1g1_128 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_131 :
    Nat :=
  ec76579_1811_1g1_127 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g1_133 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_1

@[reducible] noncomputable def ec76579_1811_1g1_135 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_1

@[reducible] noncomputable def ec76579_1811_1g1_138 :
    Nat :=
  Nat.mul (nat_lit 1) ec76579_1811_1g1_135

@[reducible] noncomputable def ec76579_1811_1g1_139 :
    Nat :=
  Nat.mul (nat_lit 6) ec76579_1811_1g1_135

@[reducible] noncomputable def ec76579_1811_1g1_140 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_15

@[reducible] noncomputable def ec76579_1811_1g1_141 :
    Nat :=
  Nat.mul (nat_lit 2) ec76579_1811_1g1_135

@[reducible] noncomputable def ec76579_1811_1g1_142 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_15

@[reducible] noncomputable def ec76579_1811_1g1_144 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_42

@[reducible] noncomputable def ec76579_1811_1g1_145 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_42

@[reducible] noncomputable def ec76579_1811_1g1_146 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1811_1g1_142

@[reducible] noncomputable def ec76579_1811_1g1_148 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_54

@[reducible] noncomputable def ec76579_1811_1g1_149 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1811_1g1_145

@[reducible] noncomputable def ec76579_1811_1g1_150 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_54

@[reducible] noncomputable def ec76579_1811_1g1_151 :
    Nat :=
  Nat.mul (nat_lit 6) ec76579_1811_1g1_144

@[reducible] noncomputable def ec76579_1811_1g1_152 :
    Nat :=
  ec76579_1811_1g1_6 ec76579_1811_1g1_146

@[reducible] noncomputable def ec76579_1811_1g1_153 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_63

@[reducible] noncomputable def ec76579_1811_1g1_154 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_63

@[reducible] noncomputable def ec76579_1811_1g1_155 :
    Nat :=
  Nat.mul (nat_lit 594) ec76579_1811_1g1_150

@[reducible] noncomputable def ec76579_1811_1g1_156 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_67

@[reducible] noncomputable def ec76579_1811_1g1_157 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_67

@[reducible] noncomputable def ec76579_1811_1g1_158 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_71

@[reducible] noncomputable def ec76579_1811_1g1_159 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_71

@[reducible] noncomputable def ec76579_1811_1g1_160 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_74

@[reducible] noncomputable def ec76579_1811_1g1_161 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_74

@[reducible] noncomputable def ec76579_1811_1g1_163 :
    Nat :=
  Nat.mul (nat_lit 500) ec76579_1811_1g1_160

@[reducible] noncomputable def ec76579_1811_1g1_164 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_77

@[reducible] noncomputable def ec76579_1811_1g1_165 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_77

@[reducible] noncomputable def ec76579_1811_1g1_168 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_86

@[reducible] noncomputable def ec76579_1811_1g1_169 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_86

@[reducible] noncomputable def ec76579_1811_1g1_170 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_93

@[reducible] noncomputable def ec76579_1811_1g1_171 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_93

@[reducible] noncomputable def ec76579_1811_1g1_172 :
    Nat → Nat :=
  Nat.add ec76579_1811_1g1_170

@[reducible] noncomputable def ec76579_1811_1g1_173 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_98

@[reducible] noncomputable def ec76579_1811_1g1_174 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_98

@[reducible] noncomputable def ec76579_1811_1g1_176 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_101

@[reducible] noncomputable def ec76579_1811_1g1_177 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_101

@[reducible] noncomputable def ec76579_1811_1g1_178 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_104

@[reducible] noncomputable def ec76579_1811_1g1_179 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_104

@[reducible] noncomputable def ec76579_1811_1g1_180 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_110

@[reducible] noncomputable def ec76579_1811_1g1_181 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_110

@[reducible] noncomputable def ec76579_1811_1g1_183 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_112

@[reducible] noncomputable def ec76579_1811_1g1_184 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_112

@[reducible] noncomputable def ec76579_1811_1g1_186 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_114

@[reducible] noncomputable def ec76579_1811_1g1_187 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_114

@[reducible] noncomputable def ec76579_1811_1g1_188 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_115

@[reducible] noncomputable def ec76579_1811_1g1_189 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_115

@[reducible] noncomputable def ec76579_1811_1g1_190 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_116

@[reducible] noncomputable def ec76579_1811_1g1_191 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_116

@[reducible] noncomputable def ec76579_1811_1g1_192 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_117

@[reducible] noncomputable def ec76579_1811_1g1_193 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_117

@[reducible] noncomputable def ec76579_1811_1g1_194 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_122

@[reducible] noncomputable def ec76579_1811_1g1_195 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_122

@[reducible] noncomputable def ec76579_1811_1g1_196 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_124

@[reducible] noncomputable def ec76579_1811_1g1_197 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_124

@[reducible] noncomputable def ec76579_1811_1g1_198 :
    Nat :=
  ec76579_1811_1g1_127 ec76579_1811_1g1_125

@[reducible] noncomputable def ec76579_1811_1g1_199 :
    Nat :=
  ec76579_1811_1g1_128 ec76579_1811_1g1_125

@[reducible] noncomputable def ec76579_1811_1g1_200 :
    Nat :=
  Nat.add ec76579_1811_1g1_139 ec76579_1811_1g1_130

@[reducible] noncomputable def ec76579_1811_1g1_201 :
    Nat :=
  Nat.add ec76579_1811_1g1_151 ec76579_1811_1g1_131

@[reducible] noncomputable def ec76579_1811_1g1_203 :
    Nat :=
  Nat.add ec76579_1811_1g1_138 ec76579_1811_1g1_144

@[reducible] noncomputable def ec76579_1811_1g1_204 :
    Nat :=
  Nat.add ec76579_1811_1g1_150 ec76579_1811_1g1_133

@[reducible] noncomputable def ec76579_1811_1g1_205 :
    Nat :=
  ec76579_1811_1g1_4 ec76579_1811_1g1_201

@[reducible] noncomputable def ec76579_1811_1g1_206 :
    Nat :=
  Nat.add ec76579_1811_1g1_140 ec76579_1811_1g1_148

@[reducible] noncomputable def ec76579_1811_1g1_207 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 770303)) ec76579_1811_1g1_204

@[reducible] noncomputable def ec76579_1811_1g1_209 :
    Nat :=
  ec76579_1811_1g1_6 ec76579_1811_1g1_206

@[reducible] noncomputable def ec76579_1811_1g1_210 :
    Nat :=
  Nat.add ec76579_1811_1g1_155 ec76579_1811_1g1_149

@[reducible] noncomputable def ec76579_1811_1g1_211 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3006)) ec76579_1811_1g1_210

@[reducible] noncomputable def ec76579_1811_1g1_212 :
    Nat :=
  Nat.add ec76579_1811_1g1_141 ec76579_1811_1g1_168

@[reducible] noncomputable def ec76579_1811_1g1_213 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_212

@[reducible] noncomputable def ec76579_1811_1g1_215 :
    Nat :=
  Nat.add ec76579_1811_1g1_157 ec76579_1811_1g1_169

@[reducible] noncomputable def ec76579_1811_1g1_216 :
    Nat :=
  Nat.add ec76579_1811_1g1_163 ec76579_1811_1g1_159

@[reducible] noncomputable def ec76579_1811_1g1_217 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_216

@[reducible] noncomputable def ec76579_1811_1g1_218 :
    Nat :=
  ec76579_1811_1g1_172 ec76579_1811_1g1_161

@[reducible] noncomputable def ec76579_1811_1g1_219 :
    Nat :=
  Nat.add ec76579_1811_1g1_171 ec76579_1811_1g1_164

@[reducible] noncomputable def ec76579_1811_1g1_220 :
    Nat :=
  Nat.add ec76579_1811_1g1_179 ec76579_1811_1g1_156

@[reducible] noncomputable def ec76579_1811_1g1_221 :
    Nat :=
  ec76579_1811_1g1_4 ec76579_1811_1g1_218

@[reducible] noncomputable def ec76579_1811_1g1_222 :
    Nat :=
  Nat.add ec76579_1811_1g1_158 ec76579_1811_1g1_178

@[reducible] noncomputable def ec76579_1811_1g1_223 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_220

@[reducible] noncomputable def ec76579_1811_1g1_224 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_219

@[reducible] noncomputable def ec76579_1811_1g1_225 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_222

@[reducible] noncomputable def ec76579_1811_1g1_226 :
    Nat :=
  Nat.add ec76579_1811_1g1_174 ec76579_1811_1g1_171

@[reducible] noncomputable def ec76579_1811_1g1_227 :
    Nat :=
  ec76579_1811_1g1_4 ec76579_1811_1g1_226

@[reducible] noncomputable def ec76579_1811_1g1_228 :
    Nat :=
  Nat.add ec76579_1811_1g1_165 ec76579_1811_1g1_183

@[reducible] noncomputable def ec76579_1811_1g1_229 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_228

@[reducible] noncomputable def ec76579_1811_1g1_230 :
    Nat :=
  Nat.add ec76579_1811_1g1_176 ec76579_1811_1g1_181

@[reducible] noncomputable def ec76579_1811_1g1_231 :
    Nat :=
  Nat.add ec76579_1811_1g1_154 ec76579_1811_1g1_198

@[reducible] noncomputable def ec76579_1811_1g1_232 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_230

@[reducible] noncomputable def ec76579_1811_1g1_233 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_231

@[reducible] noncomputable def ec76579_1811_1g1_234 :
    Nat :=
  ec76579_1811_1g1_172 ec76579_1811_1g1_193

@[reducible] noncomputable def ec76579_1811_1g1_235 :
    Nat :=
  Nat.add ec76579_1811_1g1_188 ec76579_1811_1g1_177

@[reducible] noncomputable def ec76579_1811_1g1_236 :
    Nat :=
  Nat.add ec76579_1811_1g1_199 ec76579_1811_1g1_160

@[reducible] noncomputable def ec76579_1811_1g1_237 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_235

@[reducible] noncomputable def ec76579_1811_1g1_238 :
    Nat :=
  Nat.add ec76579_1811_1g1_194 ec76579_1811_1g1_173

@[reducible] noncomputable def ec76579_1811_1g1_239 :
    Nat :=
  Nat.add ec76579_1811_1g1_184 ec76579_1811_1g1_189

@[reducible] noncomputable def ec76579_1811_1g1_240 :
    Nat :=
  ec76579_1811_1g1_4 ec76579_1811_1g1_238

@[reducible] noncomputable def ec76579_1811_1g1_241 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_239

@[reducible] noncomputable def ec76579_1811_1g1_243 :
    Nat :=
  Nat.add ec76579_1811_1g1_187 ec76579_1811_1g1_191

@[reducible] noncomputable def ec76579_1811_1g1_244 :
    Nat :=
  Nat.add ec76579_1811_1g1_152 ec76579_1811_1g1_209

@[reducible] noncomputable def ec76579_1811_1g1_245 :
    Nat :=
  Nat.add ec76579_1811_1g1_197 ec76579_1811_1g1_190

@[reducible] noncomputable def ec76579_1811_1g1_246 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_245

@[reducible] noncomputable def ec76579_1811_1g1_248 :
    Nat :=
  Nat.add ec76579_1811_1g1_215 ec76579_1811_1g1_153

@[reducible] noncomputable def ec76579_1811_1g1_250 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_248

@[reducible] noncomputable def ec76579_1811_1g1_251 :
    Nat :=
  Nat.add ec76579_1811_1g1_200 ec76579_1811_1g1_195

@[reducible] noncomputable def ec76579_1811_1g1_252 :
    Nat :=
  ec76579_1811_1g1_4 ec76579_1811_1g1_251

@[reducible] noncomputable def ec76579_1811_1g1_253 :
    Nat :=
  Nat.add ec76579_1811_1g1_203 ec76579_1811_1g1_192

@[reducible] noncomputable def ec76579_1811_1g1_254 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_253

@[reducible] noncomputable def ec76579_1811_1g1_256 :
    Nat :=
  Nat.add ec76579_1811_1g1_234 ec76579_1811_1g1_186

@[reducible] noncomputable def ec76579_1811_1g1_257 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_256

@[reducible] noncomputable def ec76579_1811_1g1_258 :
    Nat :=
  Nat.add ec76579_1811_1g1_211 ec76579_1811_1g1_213

@[reducible] noncomputable def ec76579_1811_1g1_259 :
    Nat :=
  Nat.add ec76579_1811_1g1_243 ec76579_1811_1g1_180

@[reducible] noncomputable def ec76579_1811_1g1_261 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_259

@[reducible] noncomputable def ec76579_1811_1g1_262 :
    Nat :=
  Nat.add ec76579_1811_1g1_236 ec76579_1811_1g1_196

@[reducible] noncomputable def ec76579_1811_1g1_263 :
    Nat :=
  ec76579_1811_1g1_5 ec76579_1811_1g1_262

@[reducible] noncomputable def ec76579_1811_1g1_265 :
    Nat :=
  Nat.add ec76579_1811_1g1_224 ec76579_1811_1g1_232

@[reducible] noncomputable def ec76579_1811_1g1_266 :
    Nat :=
  Nat.add ec76579_1811_1g1_252 ec76579_1811_1g1_205

@[reducible] noncomputable def ec76579_1811_1g1_267 :
    Nat :=
  Nat.add ec76579_1811_1g1_229 ec76579_1811_1g1_237

@[reducible] noncomputable def ec76579_1811_1g1_269 :
    Nat :=
  Nat.add ec76579_1811_1g1_241 ec76579_1811_1g1_244

@[reducible] noncomputable def ec76579_1811_1g1_270 :
    Nat :=
  Nat.add ec76579_1811_1g1_254 ec76579_1811_1g1_233

@[reducible] noncomputable def ec76579_1811_1g1_271 :
    Nat :=
  Nat.add ec76579_1811_1g1_207 ec76579_1811_1g1_258

@[reducible] noncomputable def ec76579_1811_1g1_272 :
    Nat :=
  Nat.add ec76579_1811_1g1_221 ec76579_1811_1g1_257

@[reducible] noncomputable def ec76579_1811_1g1_273 :
    Nat :=
  Nat.add ec76579_1811_1g1_223 ec76579_1811_1g1_261

@[reducible] noncomputable def ec76579_1811_1g1_275 :
    Nat :=
  Nat.add ec76579_1811_1g1_217 ec76579_1811_1g1_265

@[reducible] noncomputable def ec76579_1811_1g1_276 :
    Nat :=
  Nat.add ec76579_1811_1g1_250 ec76579_1811_1g1_263

@[reducible] noncomputable def ec76579_1811_1g1_278 :
    Nat :=
  Nat.add ec76579_1811_1g1_225 ec76579_1811_1g1_267

@[reducible] noncomputable def ec76579_1811_1g1_279 :
    Nat :=
  Nat.add ec76579_1811_1g1_240 ec76579_1811_1g1_266

@[reducible] noncomputable def ec76579_1811_1g1_280 :
    Nat :=
  Nat.add ec76579_1811_1g1_227 ec76579_1811_1g1_272

@[reducible] noncomputable def ec76579_1811_1g1_282 :
    Nat :=
  Nat.add ec76579_1811_1g1_246 ec76579_1811_1g1_270

@[reducible] noncomputable def ec76579_1811_1g1_286 :
    Nat :=
  Nat.add ec76579_1811_1g1_269 ec76579_1811_1g1_278

@[reducible] noncomputable def ec76579_1811_1g1_289 :
    Nat :=
  Nat.add ec76579_1811_1g1_271 ec76579_1811_1g1_279

@[reducible] noncomputable def ec76579_1811_1g1_290 :
    Nat :=
  Nat.add ec76579_1811_1g1_273 ec76579_1811_1g1_276

@[reducible] noncomputable def ec76579_1811_1g1_294 :
    Nat :=
  Nat.add ec76579_1811_1g1_275 ec76579_1811_1g1_282

@[reducible] noncomputable def ec76579_1811_1g1_312 :
    Nat :=
  Nat.add ec76579_1811_1g1_280 ec76579_1811_1g1_290

@[reducible] noncomputable def ec76579_1811_1g1_313 :
    Nat :=
  Nat.add ec76579_1811_1g1_286 ec76579_1811_1g1_294

@[reducible] noncomputable def ec76579_1811_1g1_314 :
    Nat :=
  Nat.add ec76579_1811_1g1_289 ec76579_1811_1g1_312

@[reducible] noncomputable def ec76579_1811_1g2_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1811_1g2_16

@[reducible] noncomputable def ec76579_1811_1g2_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1811_1g2_25

@[reducible] noncomputable def ec76579_1811_1g2_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1811_1g2_16

@[reducible] noncomputable def ec76579_1811_1g2_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1811_1g2_25

@[reducible] noncomputable def ec76579_1811_1g2_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1811_1g2_15

@[reducible] noncomputable def ec76579_1811_1g2_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76579_1811_1g2_13

@[reducible] noncomputable def ec76579_1811_1g2_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1811_1g2_15

@[reducible] noncomputable def ec76579_1811_1g2_40 :
    Nat :=
  ec76579_1811_1g2_30 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_45 :
    Nat :=
  ec76579_1811_1g2_29 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_48 :
    Nat :=
  ec76579_1811_1g2_37 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_50 :
    Nat :=
  ec76579_1811_1g2_33 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_51 :
    Nat :=
  ec76579_1811_1g2_35 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_61 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec76579_1811_1g2_45

@[reducible] noncomputable def ec76579_1811_1g2_62 :
    Nat :=
  ec76579_1811_1g2_35 ec76579_1811_1g2_5

@[reducible] noncomputable def ec76579_1811_1g2_63 :
    Nat :=
  ec76579_1811_1g2_37 ec76579_1811_1g2_5

@[reducible] noncomputable def ec76579_1811_1g2_64 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1811_1g2_50

@[reducible] noncomputable def ec76579_1811_1g2_66 :
    Nat :=
  ec76579_1811_1g2_33 ec76579_1811_1g2_4

@[reducible] noncomputable def ec76579_1811_1g2_67 :
    Nat :=
  ec76579_1811_1g2_27 ec76579_1811_1g2_0

@[reducible] noncomputable def ec76579_1811_1g2_68 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1811_1g2_48

@[reducible] noncomputable def ec76579_1811_1g2_69 :
    Nat :=
  Nat.mul (nat_lit 10) ec76579_1811_1g2_51

@[reducible] noncomputable def ec76579_1811_1g2_70 :
    Nat :=
  ec76579_1811_1g2_30 ec76579_1811_1g2_0

@[reducible] noncomputable def ec76579_1811_1g2_75 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1811_1g2_70

@[reducible] noncomputable def ec76579_1811_1g2_76 :
    Nat :=
  Nat.mul (nat_lit 4) ec76579_1811_1g2_67

@[reducible] noncomputable def ec76579_1811_1g2_77 :
    Nat :=
  Nat.mul (nat_lit 10) ec76579_1811_1g2_62

@[reducible] noncomputable def ec76579_1811_1g2_78 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1811_1g2_63

@[reducible] noncomputable def ec76579_1811_1g2_80 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec76579_1811_1g2_64

@[reducible] noncomputable def ec76579_1811_1g2_81 :
    Nat :=
  ec76579_1811_1g2_10 ec76579_1811_1g2_68

@[reducible] noncomputable def ec76579_1811_1g2_87 :
    Nat :=
  ec76579_1811_1g2_10 ec76579_1811_1g2_78

@[reducible] noncomputable def ec76579_1811_1g2_89 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec76579_1811_1g2_75

@[reducible] noncomputable def ec76579_1811_1g2_99 :
    Nat :=
  Nat.add ec76579_1811_1g2_61 ec76579_1811_1g2_66

@[reducible] noncomputable def ec76579_1811_1g2_100 :
    Nat :=
  Nat.add ec76579_1811_1g2_76 ec76579_1811_1g2_40

@[reducible] noncomputable def ec76579_1811_1g2_101 :
    Nat :=
  Nat.add ec76579_1811_1g2_77 ec76579_1811_1g2_48

@[reducible] noncomputable def ec76579_1811_1g2_102 :
    Nat :=
  Nat.add ec76579_1811_1g2_69 ec76579_1811_1g2_63

@[reducible] noncomputable def ec76579_1811_1g2_139 :
    Nat :=
  Nat.add ec76579_1811_1g2_87 ec76579_1811_1g2_101

@[reducible] noncomputable def ec76579_1811_1g2_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76579_1811_1g2_165

@[reducible] noncomputable def ec76579_1811_1g2_167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76579_1811_1g2_165

@[reducible] noncomputable def ec76579_1811_1g2_169 :
    Nat :=
  ec76579_1811_1g2_166 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_170 :
    Nat :=
  ec76579_1811_1g2_167 (nat_lit 1)

@[reducible] noncomputable def ec76579_1811_1g2_172 :
    Nat :=
  Nat.add (nat_lit 0) ec76579_1811_1g2_169

@[reducible] noncomputable def ec76579_1811_1g2_173 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_2

@[reducible] noncomputable def ec76579_1811_1g2_175 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_2

@[reducible] noncomputable def ec76579_1811_1g2_176 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_24

@[reducible] noncomputable def ec76579_1811_1g2_177 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_24

@[reducible] noncomputable def ec76579_1811_1g2_178 :
    Nat :=
  ec76579_1811_1g2_9 ec76579_1811_1g2_172

@[reducible] noncomputable def ec76579_1811_1g2_180 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_49

@[reducible] noncomputable def ec76579_1811_1g2_181 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_49

@[reducible] noncomputable def ec76579_1811_1g2_182 :
    Nat :=
  Nat.mul (nat_lit 1) ec76579_1811_1g2_177

@[reducible] noncomputable def ec76579_1811_1g2_183 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_71

@[reducible] noncomputable def ec76579_1811_1g2_184 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_71

@[reducible] noncomputable def ec76579_1811_1g2_186 :
    Nat :=
  Nat.mul (nat_lit 594) ec76579_1811_1g2_181

@[reducible] noncomputable def ec76579_1811_1g2_190 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_74

@[reducible] noncomputable def ec76579_1811_1g2_192 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_74

@[reducible] noncomputable def ec76579_1811_1g2_194 :
    Nat :=
  Nat.mul (nat_lit 256) ec76579_1811_1g2_184

@[reducible] noncomputable def ec76579_1811_1g2_197 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_86

@[reducible] noncomputable def ec76579_1811_1g2_198 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_86

@[reducible] noncomputable def ec76579_1811_1g2_202 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_90

@[reducible] noncomputable def ec76579_1811_1g2_203 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_90

@[reducible] noncomputable def ec76579_1811_1g2_204 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_93

@[reducible] noncomputable def ec76579_1811_1g2_205 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_93

@[reducible] noncomputable def ec76579_1811_1g2_207 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_103

@[reducible] noncomputable def ec76579_1811_1g2_208 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_103

@[reducible] noncomputable def ec76579_1811_1g2_209 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_109

@[reducible] noncomputable def ec76579_1811_1g2_210 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_109

@[reducible] noncomputable def ec76579_1811_1g2_211 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_115

@[reducible] noncomputable def ec76579_1811_1g2_212 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_115

@[reducible] noncomputable def ec76579_1811_1g2_214 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_120

@[reducible] noncomputable def ec76579_1811_1g2_215 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_120

@[reducible] noncomputable def ec76579_1811_1g2_218 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_123

@[reducible] noncomputable def ec76579_1811_1g2_219 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_123

@[reducible] noncomputable def ec76579_1811_1g2_220 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_127

@[reducible] noncomputable def ec76579_1811_1g2_221 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_127

@[reducible] noncomputable def ec76579_1811_1g2_222 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_133

@[reducible] noncomputable def ec76579_1811_1g2_223 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_133

@[reducible] noncomputable def ec76579_1811_1g2_224 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_137

@[reducible] noncomputable def ec76579_1811_1g2_225 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_137

@[reducible] noncomputable def ec76579_1811_1g2_226 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_142

@[reducible] noncomputable def ec76579_1811_1g2_227 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_142

@[reducible] noncomputable def ec76579_1811_1g2_228 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_144

@[reducible] noncomputable def ec76579_1811_1g2_229 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_144

@[reducible] noncomputable def ec76579_1811_1g2_230 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_146

@[reducible] noncomputable def ec76579_1811_1g2_231 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_146

@[reducible] noncomputable def ec76579_1811_1g2_233 :
    Nat :=
  ec76579_1811_1g2_166 ec76579_1811_1g2_151

@[reducible] noncomputable def ec76579_1811_1g2_234 :
    Nat :=
  ec76579_1811_1g2_167 ec76579_1811_1g2_151

@[reducible] noncomputable def ec76579_1811_1g2_236 :
    Nat :=
  Nat.add ec76579_1811_1g2_170 ec76579_1811_1g2_180

@[reducible] noncomputable def ec76579_1811_1g2_237 :
    Nat :=
  ec76579_1811_1g2_9 ec76579_1811_1g2_236

@[reducible] noncomputable def ec76579_1811_1g2_238 :
    Nat :=
  Nat.add ec76579_1811_1g2_181 ec76579_1811_1g2_176

@[reducible] noncomputable def ec76579_1811_1g2_241 :
    Nat :=
  ec76579_1811_1g2_6 ec76579_1811_1g2_238

@[reducible] noncomputable def ec76579_1811_1g2_242 :
    Nat :=
  Nat.add ec76579_1811_1g2_182 ec76579_1811_1g2_183

@[reducible] noncomputable def ec76579_1811_1g2_243 :
    Nat :=
  Nat.add ec76579_1811_1g2_198 ec76579_1811_1g2_175

@[reducible] noncomputable def ec76579_1811_1g2_245 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_243

@[reducible] noncomputable def ec76579_1811_1g2_246 :
    Nat :=
  Nat.add ec76579_1811_1g2_186 ec76579_1811_1g2_194

@[reducible] noncomputable def ec76579_1811_1g2_254 :
    Nat :=
  Nat.add ec76579_1811_1g2_192 ec76579_1811_1g2_204

@[reducible] noncomputable def ec76579_1811_1g2_256 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_254

@[reducible] noncomputable def ec76579_1811_1g2_257 :
    Nat :=
  Nat.add ec76579_1811_1g2_208 ec76579_1811_1g2_202

@[reducible] noncomputable def ec76579_1811_1g2_258 :
    Nat :=
  Nat.add ec76579_1811_1g2_210 ec76579_1811_1g2_203

@[reducible] noncomputable def ec76579_1811_1g2_259 :
    Nat :=
  Nat.add ec76579_1811_1g2_215 ec76579_1811_1g2_190

@[reducible] noncomputable def ec76579_1811_1g2_261 :
    Nat :=
  Nat.add ec76579_1811_1g2_173 ec76579_1811_1g2_227

@[reducible] noncomputable def ec76579_1811_1g2_262 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_259

@[reducible] noncomputable def ec76579_1811_1g2_263 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_261

@[reducible] noncomputable def ec76579_1811_1g2_264 :
    Nat :=
  Nat.add ec76579_1811_1g2_214 ec76579_1811_1g2_211

@[reducible] noncomputable def ec76579_1811_1g2_265 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_264

@[reducible] noncomputable def ec76579_1811_1g2_266 :
    Nat :=
  Nat.add ec76579_1811_1g2_223 ec76579_1811_1g2_209

@[reducible] noncomputable def ec76579_1811_1g2_267 :
    Nat :=
  Nat.add ec76579_1811_1g2_218 ec76579_1811_1g2_220

@[reducible] noncomputable def ec76579_1811_1g2_268 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_267

@[reducible] noncomputable def ec76579_1811_1g2_270 :
    Nat :=
  Nat.add ec76579_1811_1g2_212 ec76579_1811_1g2_234

@[reducible] noncomputable def ec76579_1811_1g2_271 :
    Nat :=
  Nat.add ec76579_1811_1g2_229 ec76579_1811_1g2_219

@[reducible] noncomputable def ec76579_1811_1g2_272 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_271

@[reducible] noncomputable def ec76579_1811_1g2_273 :
    Nat :=
  Nat.add ec76579_1811_1g2_224 ec76579_1811_1g2_228

@[reducible] noncomputable def ec76579_1811_1g2_275 :
    Nat :=
  Nat.add ec76579_1811_1g2_222 ec76579_1811_1g2_234

@[reducible] noncomputable def ec76579_1811_1g2_276 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_273

@[reducible] noncomputable def ec76579_1811_1g2_277 :
    Nat :=
  Nat.add ec76579_1811_1g2_230 ec76579_1811_1g2_226

@[reducible] noncomputable def ec76579_1811_1g2_278 :
    Nat :=
  Nat.add ec76579_1811_1g2_258 ec76579_1811_1g2_197

@[reducible] noncomputable def ec76579_1811_1g2_279 :
    Nat :=
  Nat.add ec76579_1811_1g2_205 ec76579_1811_1g2_257

@[reducible] noncomputable def ec76579_1811_1g2_280 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_278

@[reducible] noncomputable def ec76579_1811_1g2_281 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_279

@[reducible] noncomputable def ec76579_1811_1g2_282 :
    Nat :=
  Nat.add ec76579_1811_1g2_242 ec76579_1811_1g2_233

@[reducible] noncomputable def ec76579_1811_1g2_283 :
    Nat :=
  ec76579_1811_1g2_6 ec76579_1811_1g2_282

@[reducible] noncomputable def ec76579_1811_1g2_285 :
    Nat :=
  Nat.add ec76579_1811_1g2_207 ec76579_1811_1g2_266

@[reducible] noncomputable def ec76579_1811_1g2_287 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_285

@[reducible] noncomputable def ec76579_1811_1g2_288 :
    Nat :=
  Nat.add ec76579_1811_1g2_276 ec76579_1811_1g2_178

@[reducible] noncomputable def ec76579_1811_1g2_289 :
    Nat :=
  Nat.add ec76579_1811_1g2_270 ec76579_1811_1g2_225

@[reducible] noncomputable def ec76579_1811_1g2_290 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_289

@[reducible] noncomputable def ec76579_1811_1g2_291 :
    Nat :=
  Nat.add ec76579_1811_1g2_277 ec76579_1811_1g2_221

@[reducible] noncomputable def ec76579_1811_1g2_292 :
    Nat :=
  Nat.add ec76579_1811_1g2_246 ec76579_1811_1g2_262

@[reducible] noncomputable def ec76579_1811_1g2_294 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_291

@[reducible] noncomputable def ec76579_1811_1g2_295 :
    Nat :=
  Nat.add ec76579_1811_1g2_275 ec76579_1811_1g2_231

@[reducible] noncomputable def ec76579_1811_1g2_297 :
    Nat :=
  ec76579_1811_1g2_7 ec76579_1811_1g2_295

@[reducible] noncomputable def ec76579_1811_1g2_298 :
    Nat :=
  Nat.add ec76579_1811_1g2_237 ec76579_1811_1g2_272

@[reducible] noncomputable def ec76579_1811_1g2_299 :
    Nat :=
  Nat.add ec76579_1811_1g2_265 ec76579_1811_1g2_268

@[reducible] noncomputable def ec76579_1811_1g2_300 :
    Nat :=
  Nat.add ec76579_1811_1g2_283 ec76579_1811_1g2_241

@[reducible] noncomputable def ec76579_1811_1g2_305 :
    Nat :=
  Nat.add ec76579_1811_1g2_256 ec76579_1811_1g2_297

@[reducible] noncomputable def ec76579_1811_1g2_307 :
    Nat :=
  Nat.add ec76579_1811_1g2_281 ec76579_1811_1g2_290

@[reducible] noncomputable def ec76579_1811_1g2_308 :
    Nat :=
  Nat.add ec76579_1811_1g2_263 ec76579_1811_1g2_300

@[reducible] noncomputable def ec76579_1811_1g2_309 :
    Nat :=
  Nat.add ec76579_1811_1g2_287 ec76579_1811_1g2_294

@[reducible] noncomputable def ec76579_1811_1g2_311 :
    Nat :=
  Nat.add ec76579_1811_1g2_288 ec76579_1811_1g2_298

@[reducible] noncomputable def ec76579_1811_1g2_312 :
    Nat :=
  Nat.add ec76579_1811_1g2_245 ec76579_1811_1g2_305

@[reducible] noncomputable def ec76579_1811_1g2_316 :
    Nat :=
  Nat.add ec76579_1811_1g2_280 ec76579_1811_1g2_307

@[reducible] noncomputable def ec76579_1811_1g2_318 :
    Nat :=
  Nat.add ec76579_1811_1g2_292 ec76579_1811_1g2_312

@[reducible] noncomputable def ec76579_1811_1g2_319 :
    Nat :=
  Nat.add ec76579_1811_1g2_299 ec76579_1811_1g2_308

@[reducible] noncomputable def ec76579_1811_1g2_326 :
    Nat :=
  Nat.add ec76579_1811_1g2_309 ec76579_1811_1g2_316

@[reducible] noncomputable def ec76579_1811_1g2_342 :
    Nat :=
  Nat.add ec76579_1811_1g2_311 ec76579_1811_1g2_319

@[reducible] noncomputable def ec76579_1811_1g2_344 :
    Nat :=
  Nat.add ec76579_1811_1g2_318 ec76579_1811_1g2_326

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Grid
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Clock grid

We use a fan in the coordinate system (`ell`, `s`), cutting the half-plane
`ell > 0` into bins by time `s / ell`. The *end bins* cover the output sector;
a closed bin can only meet the sector interior if it's an end bin.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}

@[reducible] noncomputable def ec20330_2932_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 167435567101) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2554880) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 167435567104) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec20330_2932_1_72

@[reducible] noncomputable def ec20330_2932_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec20330_2932_1_72

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Geometry_Peel
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Peel profile and fast-step inequality

The profile `h = 10 max(ell, 0)` guarantees end reads and is held on the letter
body. In Peel, if the source and destination times are separated, we need a bound
on `h` at the destination by a multiple of the length of the momentum move.
This follows directly from linear separation in clock coordinates — even for
the tail bins which are timestamped at the endpoints of our time interval.
-/

noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry

variable {p : Params}
  {c : Frame p}

variable {u : Plane → ℝ}

@[reducible] noncomputable def ec48090_2907_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec48090_2907_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec48090_2907_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec48090_2907_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec48090_2907_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec48090_2907_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec48090_2907_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec48090_2907_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_2907_1_15

@[reducible] noncomputable def ec48090_2907_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48090_2907_1_15

@[reducible] noncomputable def ec48090_2907_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_2907_1_15

@[reducible] noncomputable def ec48090_2907_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec48090_2907_1_56

@[reducible] noncomputable def ec48090_2907_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec48090_3697_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec48090_3697_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec48090_3697_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec48090_3697_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec48090_3697_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec48090_3697_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec48090_3697_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec48090_3697_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec48090_3697_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec48090_3697_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3697_1_27

@[reducible] noncomputable def ec48090_3697_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec48090_3697_1_27

@[reducible] noncomputable def ec48090_3697_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3697_1_27

@[reducible] noncomputable def ec48090_3697_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48090_3697_1_27

@[reducible] noncomputable def ec48090_3697_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) ec48090_3697_1_51

@[reducible] noncomputable def ec48090_3697_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec48090_3697_1_51

@[reducible] noncomputable def ec48090_3697_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec48090_3697_1_101

@[reducible] noncomputable def ec48090_3697_1_191 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec48090_3697_1_48 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec48090_3697_1_201 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48090_3697_1_191

@[reducible] noncomputable def ec48090_3878_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec48090_3878_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec48090_3878_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec48090_3878_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec48090_3878_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec48090_3878_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec48090_3878_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec48090_3878_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec48090_3878_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec48090_3878_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec48090_3878_1_15

@[reducible] noncomputable def ec48090_3878_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec48090_3878_1_15

@[reducible] noncomputable def ec48090_3878_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec48090_3878_1_15

@[reducible] noncomputable def ec48090_3878_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48090_3878_1_15

@[reducible] noncomputable def ec48090_3878_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec48090_3878_1_66

@[reducible] noncomputable def ec48090_3878_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Integer_Estimates
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Allowances for realizing a job

The anchor log-width is at most `B`. The low letters cost extra: we mark
them with a special log-width charge `η`. After running the expression
we want to be able to read off the saving from `m` pads (which incurred
no such charge), while controlling the overheads from splits, coefficients
and branching.

Running a formula needs a log-width allowance above that of its input.
`charge` computes the allowance from the mass and worst-case degrees.
All nodes count for degrees, not just those contributing to nonzero
coefficients, since even splitting a zero signal can produce nonzero pieces.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization

open Real

variable (p : Params)

@[reducible] noncomputable def ec53995_1246_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53995_1246_1_17

@[reducible] noncomputable def ec53995_1404_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53995_1404_1_57

@[reducible] noncomputable def ec53995_1404_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 87975) ec53995_1404_1_57

@[reducible] noncomputable def ec53995_1404_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_1404_1_57

@[reducible] noncomputable def ec53995_1404_1_94 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec53995_1404_1_57

@[reducible] noncomputable def ec53995_1404_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec53995_1404_1_57

@[reducible] noncomputable def ec53995_1404_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53995_1404_1_57

@[reducible] noncomputable def ec53995_1404_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec53995_1404_1_57

@[reducible] noncomputable def ec53995_1717_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 52785) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 34985984) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_132 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 17595) ec53995_1717_1_79

@[reducible] noncomputable def ec53995_1717_1_173 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec53995_1717_1_127

variable (η : ℝ) {C : Type}

variable {η}

variable (η)

variable {η}

@[reducible] noncomputable def ec53995_4549_1_212 :
    Real :=
  ec53995_4549_1_23 ec53995_4549_1_113

@[reducible] noncomputable def ec53995_4549_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4549_1_219 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10557) ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4549_1_223 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4549_1_231 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4549_1_236 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4549_1_242 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4549_1_243 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 87975) ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4549_1_244 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4549_1_247 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 288230376151711744) ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4549_1_494 :
    Real → Real :=
  fun (η : Real) ↦ ec53995_4549_1_209 η ec53995_4549_1_146

@[reducible] noncomputable def ec53995_4838_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 87975) ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec53995_4838_1_73

@[reducible] noncomputable def ec53995_4838_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec53995_4838_1_73

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Peel_Job
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Verification of Peel for one clock job

Given a realization over integer labels, the trace maps to a trace
in the target ring of Peel, and we apply `PeelGeom.peel_trace`.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped NumberField

@[reducible] noncomputable def ec57841_928_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16324) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1077504) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2678256) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 321923485532160) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20185092) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7660) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec57841_928_1_12

@[reducible] noncomputable def ec57841_928_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) ec57841_928_1_4

@[reducible] noncomputable def ec57841_928_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) ec57841_928_1_18

@[reducible] noncomputable def ec57841_928_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 321923485532160) ec57841_928_1_10

@[reducible] noncomputable def ec57841_928_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7660) ec57841_928_1_17

@[reducible] noncomputable def ec57841_928_1_38 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) ec57841_928_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) ec57841_928_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 637628) ec57841_928_1_18

@[reducible] noncomputable def ec57841_928_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec57841_928_1_1

@[reducible] noncomputable def ec57841_928_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16324) ec57841_928_1_5

@[reducible] noncomputable def ec57841_928_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20185092) ec57841_928_1_13

@[reducible] noncomputable def ec57841_928_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec57841_928_1_6

@[reducible] noncomputable def ec57841_928_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1077504) ec57841_928_1_8

@[reducible] noncomputable def ec57841_928_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec57841_928_1_15

@[reducible] noncomputable def ec57841_928_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec57841_928_1_16

@[reducible] noncomputable def ec57841_928_1_47 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec57841_928_1_7 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec57841_928_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) ec57841_928_1_7

@[reducible] noncomputable def ec57841_928_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2678256) ec57841_928_1_9

@[reducible] noncomputable def ec57841_928_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec57841_928_1_7

@[reducible] noncomputable def ec57841_928_1_50 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec57841_928_1_27

@[reducible] noncomputable def ec57841_928_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec57841_928_1_26

@[reducible] noncomputable def ec57841_928_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec57841_928_1_24

@[reducible] noncomputable def ec57841_928_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec57841_928_1_21

@[reducible] noncomputable def ec57841_928_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_46

@[reducible] noncomputable def ec57841_928_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_39

@[reducible] noncomputable def ec57841_928_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec57841_928_1_25

@[reducible] noncomputable def ec57841_928_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57841_928_1_27

@[reducible] noncomputable def ec57841_928_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec57841_928_1_22

@[reducible] noncomputable def ec57841_928_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_39

@[reducible] noncomputable def ec57841_928_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_46

@[reducible] noncomputable def ec57841_928_1_64 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1077504) ec57841_928_1_44

@[reducible] noncomputable def ec57841_928_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec57841_928_1_31

@[reducible] noncomputable def ec57841_928_1_66 :
    Nat :=
  ec57841_928_1_61 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_68 :
    Nat :=
  ec57841_928_1_63 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456456) ec57841_928_1_45

@[reducible] noncomputable def ec57841_928_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20185092) ec57841_928_1_42

@[reducible] noncomputable def ec57841_928_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7660) ec57841_928_1_37

@[reducible] noncomputable def ec57841_928_1_73 :
    Nat :=
  ec57841_928_1_56 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16324) ec57841_928_1_41

@[reducible] noncomputable def ec57841_928_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5776) ec57841_928_1_43

@[reducible] noncomputable def ec57841_928_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 10712) ec57841_928_1_32

@[reducible] noncomputable def ec57841_928_1_78 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 321923485532160) ec57841_928_1_36

@[reducible] noncomputable def ec57841_928_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2678256) ec57841_928_1_48

@[reducible] noncomputable def ec57841_928_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 637628) ec57841_928_1_34

@[reducible] noncomputable def ec57841_928_1_82 :
    Nat :=
  ec57841_928_1_55 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec57841_928_1_49

@[reducible] noncomputable def ec57841_928_1_84 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec57841_928_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5612) ec57841_928_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5612) ec57841_928_1_49

@[reducible] noncomputable def ec57841_928_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_76

@[reducible] noncomputable def ec57841_928_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_79

@[reducible] noncomputable def ec57841_928_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_71

@[reducible] noncomputable def ec57841_928_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3825) ec57841_928_1_58

@[reducible] noncomputable def ec57841_928_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_77

@[reducible] noncomputable def ec57841_928_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) ec57841_928_1_58

@[reducible] noncomputable def ec57841_928_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_83

@[reducible] noncomputable def ec57841_928_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57841_928_1_58

@[reducible] noncomputable def ec57841_928_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_69

@[reducible] noncomputable def ec57841_928_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_79

@[reducible] noncomputable def ec57841_928_1_95 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_69

@[reducible] noncomputable def ec57841_928_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_76

@[reducible] noncomputable def ec57841_928_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec57841_928_1_58

@[reducible] noncomputable def ec57841_928_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_80

@[reducible] noncomputable def ec57841_928_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_71

@[reducible] noncomputable def ec57841_928_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 159375) ec57841_928_1_58

@[reducible] noncomputable def ec57841_928_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) ec57841_928_1_58

@[reducible] noncomputable def ec57841_928_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_74

@[reducible] noncomputable def ec57841_928_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_77

@[reducible] noncomputable def ec57841_928_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_74

@[reducible] noncomputable def ec57841_928_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) ec57841_928_1_58

@[reducible] noncomputable def ec57841_928_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_83

@[reducible] noncomputable def ec57841_928_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_80

@[reducible] noncomputable def ec57841_928_1_112 :
    Nat :=
  ec57841_928_1_86 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_113 :
    Nat :=
  ec57841_928_1_109 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 321923485532160) ec57841_928_1_78

@[reducible] noncomputable def ec57841_928_1_117 :
    Nat :=
  Nat.add (nat_lit 0) ec57841_928_1_66

@[reducible] noncomputable def ec57841_928_1_119 :
    Nat :=
  ec57841_928_1_55 ec57841_928_1_16

@[reducible] noncomputable def ec57841_928_1_120 :
    Nat :=
  ec57841_928_1_93 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_121 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5612) ec57841_928_1_83 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5612) ec57841_928_1_83

@[reducible] noncomputable def ec57841_928_1_123 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec57841_928_1_73

@[reducible] noncomputable def ec57841_928_1_125 :
    Nat :=
  Nat.mul (nat_lit 1000) ec57841_928_1_68

@[reducible] noncomputable def ec57841_928_1_128 :
    Nat :=
  ec57841_928_1_94 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_129 :
    Nat :=
  ec57841_928_1_96 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1077504) ec57841_928_1_64

@[reducible] noncomputable def ec57841_928_1_131 :
    Nat :=
  ec57841_928_1_98 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_133 :
    Nat :=
  Nat.add (nat_lit 0) ec57841_928_1_82

@[reducible] noncomputable def ec57841_928_1_135 :
    Nat :=
  ec57841_928_1_99 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_136 :
    Nat :=
  ec57841_928_1_103 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_137 :
    Nat :=
  ec57841_928_1_110 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_138 :
    Nat :=
  ec57841_928_1_87 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_141 :
    Nat :=
  ec57841_928_1_91 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_142 :
    Nat :=
  ec57841_928_1_89 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_143 :
    Nat :=
  ec57841_928_1_105 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7148) ec57841_928_1_65

@[reducible] noncomputable def ec57841_928_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 637628) ec57841_928_1_80 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 637628) ec57841_928_1_80

@[reducible] noncomputable def ec57841_928_1_146 :
    Nat :=
  ec57841_928_1_107 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_147 :
    Nat :=
  ec57841_928_1_95 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_149 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7660) ec57841_928_1_72

@[reducible] noncomputable def ec57841_928_1_151 :
    Nat :=
  ec57841_928_1_85 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_152 :
    Nat :=
  ec57841_928_1_61 ec57841_928_1_1

@[reducible] noncomputable def ec57841_928_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_130

@[reducible] noncomputable def ec57841_928_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_115

@[reducible] noncomputable def ec57841_928_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_130

@[reducible] noncomputable def ec57841_928_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_149

@[reducible] noncomputable def ec57841_928_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57841_928_1_144

@[reducible] noncomputable def ec57841_928_1_159 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec57841_928_1_104

@[reducible] noncomputable def ec57841_928_1_160 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_115

@[reducible] noncomputable def ec57841_928_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_149

@[reducible] noncomputable def ec57841_928_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57841_928_1_144

@[reducible] noncomputable def ec57841_928_1_164 :
    Nat :=
  ec57841_928_1_99 ec57841_928_1_13

@[reducible] noncomputable def ec57841_928_1_165 :
    Nat :=
  Nat.mul (nat_lit 297) ec57841_928_1_142

@[reducible] noncomputable def ec57841_928_1_166 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec57841_928_1_138

@[reducible] noncomputable def ec57841_928_1_167 :
    Nat :=
  ec57841_928_1_98 ec57841_928_1_18

@[reducible] noncomputable def ec57841_928_1_170 :
    Nat :=
  ec57841_928_1_96 ec57841_928_1_6

@[reducible] noncomputable def ec57841_928_1_172 :
    Nat :=
  ec57841_928_1_162 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_173 :
    Nat :=
  Nat.mul (nat_lit 1275) ec57841_928_1_113

@[reducible] noncomputable def ec57841_928_1_174 :
    Nat :=
  Nat.mul (nat_lit 1275) ec57841_928_1_141

@[reducible] noncomputable def ec57841_928_1_176 :
    Nat :=
  ec57841_928_1_91 ec57841_928_1_7

@[reducible] noncomputable def ec57841_928_1_178 :
    Nat :=
  ec57841_928_1_156 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_180 :
    Nat :=
  Nat.mul (nat_lit 297) ec57841_928_1_113

@[reducible] noncomputable def ec57841_928_1_182 :
    Nat :=
  ec57841_928_1_105 ec57841_928_1_4

@[reducible] noncomputable def ec57841_928_1_183 :
    Nat :=
  ec57841_928_1_94 ec57841_928_1_9

@[reducible] noncomputable def ec57841_928_1_184 :
    Nat :=
  ec57841_928_1_86 ec57841_928_1_9

@[reducible] noncomputable def ec57841_928_1_185 :
    Nat :=
  ec57841_928_1_103 ec57841_928_1_5

@[reducible] noncomputable def ec57841_928_1_186 :
    Nat :=
  ec57841_928_1_160 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_187 :
    Nat :=
  Nat.mul (nat_lit 159375) ec57841_928_1_137

@[reducible] noncomputable def ec57841_928_1_188 :
    Nat :=
  ec57841_928_1_89 ec57841_928_1_4

@[reducible] noncomputable def ec57841_928_1_189 :
    Nat :=
  ec57841_928_1_157 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_191 :
    Nat :=
  ec57841_928_1_93 ec57841_928_1_15

@[reducible] noncomputable def ec57841_928_1_192 :
    Nat :=
  ec57841_928_1_153 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_193 :
    Nat :=
  ec57841_928_1_107 ec57841_928_1_5

@[reducible] noncomputable def ec57841_928_1_194 :
    Nat :=
  ec57841_928_1_110 ec57841_928_1_18

@[reducible] noncomputable def ec57841_928_1_195 :
    Nat :=
  ec57841_928_1_95 ec57841_928_1_15

@[reducible] noncomputable def ec57841_928_1_197 :
    Nat :=
  Nat.mul (nat_lit 3825) ec57841_928_1_146

@[reducible] noncomputable def ec57841_928_1_198 :
    Nat :=
  ec57841_928_1_154 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_199 :
    Nat :=
  ec57841_928_1_161 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_201 :
    Nat :=
  ec57841_928_1_158 (nat_lit 1)

@[reducible] noncomputable def ec57841_928_1_204 :
    Nat :=
  ec57841_928_1_85 ec57841_928_1_6

@[reducible] noncomputable def ec57841_928_1_205 :
    Nat :=
  Nat.mul (nat_lit 159375) ec57841_928_1_131

@[reducible] noncomputable def ec57841_928_1_206 :
    Nat :=
  ec57841_928_1_109 ec57841_928_1_7

@[reducible] noncomputable def ec57841_928_1_207 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec57841_928_1_120

@[reducible] noncomputable def ec57841_928_1_208 :
    Nat :=
  ec57841_928_1_87 ec57841_928_1_13

@[reducible] noncomputable def ec57841_928_1_210 :
    Nat → Nat :=
  Nat.add ec57841_928_1_205

@[reducible] noncomputable def ec57841_928_1_211 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec57841_928_1_117

@[reducible] noncomputable def ec57841_928_1_212 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec57841_928_1_133

@[reducible] noncomputable def ec57841_928_1_213 :
    Nat → Nat :=
  Nat.add ec57841_928_1_173

@[reducible] noncomputable def ec57841_928_1_214 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec57841_928_1_159

@[reducible] noncomputable def ec57841_928_1_215 :
    Nat :=
  ec57841_928_1_160 ec57841_928_1_10

@[reducible] noncomputable def ec57841_928_1_216 :
    Nat :=
  ec57841_928_1_96 ec57841_928_1_43

@[reducible] noncomputable def ec57841_928_1_217 :
    Nat :=
  Nat.mul (nat_lit 159375) ec57841_928_1_198

@[reducible] noncomputable def ec57841_928_1_218 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57841_928_1_164

@[reducible] noncomputable def ec57841_928_1_219 :
    Nat :=
  ec57841_928_1_107 ec57841_928_1_41

@[reducible] noncomputable def ec57841_928_1_220 :
    Nat :=
  Nat.mul (nat_lit 891) ec57841_928_1_189

@[reducible] noncomputable def ec57841_928_1_221 :
    Nat :=
  ec57841_928_1_157 ec57841_928_1_17

@[reducible] noncomputable def ec57841_928_1_222 :
    Nat :=
  ec57841_928_1_158 ec57841_928_1_12

@[reducible] noncomputable def ec57841_928_1_223 :
    Nat :=
  ec57841_928_1_91 ec57841_928_1_49

@[reducible] noncomputable def ec57841_928_1_224 :
    Nat :=
  Nat.mul (nat_lit 891) ec57841_928_1_201

@[reducible] noncomputable def ec57841_928_1_225 :
    Nat :=
  ec57841_928_1_94 ec57841_928_1_48

@[reducible] noncomputable def ec57841_928_1_226 :
    Nat :=
  ec57841_928_1_87 ec57841_928_1_42

@[reducible] noncomputable def ec57841_928_1_227 :
    Nat :=
  ec57841_928_1_93 ec57841_928_1_45

@[reducible] noncomputable def ec57841_928_1_228 :
    Nat :=
  ec57841_928_1_85 ec57841_928_1_43

@[reducible] noncomputable def ec57841_928_1_229 :
    Nat :=
  Nat.mul (nat_lit 1275) ec57841_928_1_178

@[reducible] noncomputable def ec57841_928_1_230 :
    Nat :=
  ec57841_928_1_162 ec57841_928_1_12

@[reducible] noncomputable def ec57841_928_1_231 :
    Nat :=
  ec57841_928_1_153 ec57841_928_1_8

@[reducible] noncomputable def ec57841_928_1_232 :
    Nat :=
  ec57841_928_1_95 ec57841_928_1_45

@[reducible] noncomputable def ec57841_928_1_233 :
    Nat :=
  Nat.mul (nat_lit 3825) ec57841_928_1_198

@[reducible] noncomputable def ec57841_928_1_234 :
    Nat :=
  ec57841_928_1_89 ec57841_928_1_32

@[reducible] noncomputable def ec57841_928_1_235 :
    Nat :=
  ec57841_928_1_154 ec57841_928_1_10

@[reducible] noncomputable def ec57841_928_1_236 :
    Nat :=
  ec57841_928_1_98 ec57841_928_1_34

@[reducible] noncomputable def ec57841_928_1_237 :
    Nat :=
  Nat.mul (nat_lit 64) ec57841_928_1_176

@[reducible] noncomputable def ec57841_928_1_238 :
    Nat :=
  Nat.add (nat_lit 0) ec57841_928_1_186

@[reducible] noncomputable def ec57841_928_1_239 :
    Nat :=
  Nat.mul (nat_lit 16) ec57841_928_1_194

@[reducible] noncomputable def ec57841_928_1_240 :
    Nat :=
  ec57841_928_1_161 ec57841_928_1_17

@[reducible] noncomputable def ec57841_928_1_241 :
    Nat :=
  ec57841_928_1_86 ec57841_928_1_48

@[reducible] noncomputable def ec57841_928_1_242 :
    Nat :=
  ec57841_928_1_105 ec57841_928_1_32

@[reducible] noncomputable def ec57841_928_1_243 :
    Nat :=
  Nat.mul (nat_lit 64) ec57841_928_1_206

@[reducible] noncomputable def ec57841_928_1_244 :
    Nat :=
  ec57841_928_1_109 ec57841_928_1_49

@[reducible] noncomputable def ec57841_928_1_245 :
    Nat :=
  Nat.mul (nat_lit 1275) ec57841_928_1_184

@[reducible] noncomputable def ec57841_928_1_246 :
    Nat :=
  ec57841_928_1_103 ec57841_928_1_41

@[reducible] noncomputable def ec57841_928_1_247 :
    Nat :=
  ec57841_928_1_156 ec57841_928_1_8

@[reducible] noncomputable def ec57841_928_1_248 :
    Nat :=
  Nat.mul (nat_lit 1048577) ec57841_928_1_186

@[reducible] noncomputable def ec57841_928_1_249 :
    Nat :=
  Nat.mul (nat_lit 594) ec57841_928_1_204

@[reducible] noncomputable def ec57841_928_1_250 :
    Nat :=
  ec57841_928_1_110 ec57841_928_1_34

@[reducible] noncomputable def ec57841_928_1_251 :
    Nat :=
  ec57841_928_1_99 ec57841_928_1_42

@[reducible] noncomputable def ec57841_928_1_253 :
    Nat → Nat :=
  Nat.add ec57841_928_1_229

@[reducible] noncomputable def ec57841_928_1_255 :
    Nat :=
  Nat.mul (nat_lit 16) ec57841_928_1_215

@[reducible] noncomputable def ec57841_928_1_256 :
    Nat :=
  Nat.mul (nat_lit 6) ec57841_928_1_234

@[reducible] noncomputable def ec57841_928_1_257 :
    Nat :=
  Nat.mul (nat_lit 3) ec57841_928_1_244

@[reducible] noncomputable def ec57841_928_1_258 :
    Nat :=
  ec57841_928_1_161 ec57841_928_1_37

@[reducible] noncomputable def ec57841_928_1_259 :
    Nat :=
  Nat.mul (nat_lit 64) ec57841_928_1_231

@[reducible] noncomputable def ec57841_928_1_260 :
    Nat :=
  Nat.mul (nat_lit 16) ec57841_928_1_250

@[reducible] noncomputable def ec57841_928_1_261 :
    Nat :=
  Nat.mul (nat_lit 256) ec57841_928_1_216

@[reducible] noncomputable def ec57841_928_1_262 :
    Nat :=
  ec57841_928_1_153 ec57841_928_1_44

@[reducible] noncomputable def ec57841_928_1_263 :
    Nat :=
  Nat.mul (nat_lit 500) ec57841_928_1_241

@[reducible] noncomputable def ec57841_928_1_264 :
    Nat :=
  Nat.mul (nat_lit 128) ec57841_928_1_246

@[reducible] noncomputable def ec57841_928_1_265 :
    Nat :=
  ec57841_928_1_157 ec57841_928_1_37

@[reducible] noncomputable def ec57841_928_1_266 :
    Nat :=
  Nat.mul (nat_lit 128) ec57841_928_1_223

@[reducible] noncomputable def ec57841_928_1_267 :
    Nat :=
  ec57841_928_1_162 ec57841_928_1_31

@[reducible] noncomputable def ec57841_928_1_268 :
    Nat :=
  ec57841_928_1_158 ec57841_928_1_31

@[reducible] noncomputable def ec57841_928_1_269 :
    Nat :=
  Nat.mul (nat_lit 60) ec57841_928_1_251

@[reducible] noncomputable def ec57841_928_1_270 :
    Nat :=
  Nat.mul (nat_lit 64) ec57841_928_1_225

@[reducible] noncomputable def ec57841_928_1_271 :
    Nat :=
  Nat.mul (nat_lit 65536) ec57841_928_1_232

@[reducible] noncomputable def ec57841_928_1_272 :
    Nat :=
  ec57841_928_1_160 ec57841_928_1_36

@[reducible] noncomputable def ec57841_928_1_273 :
    Nat :=
  Nat.mul (nat_lit 64) ec57841_928_1_223

@[reducible] noncomputable def ec57841_928_1_274 :
    Nat :=
  ec57841_928_1_156 ec57841_928_1_44

@[reducible] noncomputable def ec57841_928_1_275 :
    Nat :=
  ec57841_928_1_154 ec57841_928_1_36

@[reducible] noncomputable def ec57841_928_1_276 :
    Nat :=
  Nat.mul (nat_lit 128) ec57841_928_1_242

@[reducible] noncomputable def ec57841_928_1_279 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 80454564706303)) ec57841_928_1_238

@[reducible] noncomputable def ec57841_928_1_280 :
    Nat :=
  ec57841_928_1_156 ec57841_928_1_64

@[reducible] noncomputable def ec57841_928_1_281 :
    Nat :=
  ec57841_928_1_158 ec57841_928_1_65

@[reducible] noncomputable def ec57841_928_1_282 :
    Nat :=
  Nat.mul (nat_lit 6) ec57841_928_1_268

@[reducible] noncomputable def ec57841_928_1_283 :
    Nat :=
  ec57841_928_1_161 ec57841_928_1_72

@[reducible] noncomputable def ec57841_928_1_284 :
    Nat :=
  ec57841_928_1_157 ec57841_928_1_72

@[reducible] noncomputable def ec57841_928_1_285 :
    Nat :=
  ec57841_928_1_154 ec57841_928_1_78

@[reducible] noncomputable def ec57841_928_1_286 :
    Nat :=
  ec57841_928_1_160 ec57841_928_1_78

@[reducible] noncomputable def ec57841_928_1_287 :
    Nat :=
  ec57841_928_1_153 ec57841_928_1_64

@[reducible] noncomputable def ec57841_928_1_288 :
    Nat :=
  Nat.mul (nat_lit 3) ec57841_928_1_265

@[reducible] noncomputable def ec57841_928_1_289 :
    Nat :=
  Nat.mul (nat_lit 128) ec57841_928_1_272

@[reducible] noncomputable def ec57841_928_1_290 :
    Nat :=
  ec57841_928_1_162 ec57841_928_1_65

@[reducible] noncomputable def ec57841_928_1_294 :
    Nat :=
  Nat.mul (nat_lit 128) ec57841_928_1_283

@[reducible] noncomputable def ec57841_928_1_295 :
    Nat :=
  Nat.add ec57841_928_1_123 ec57841_928_1_152

@[reducible] noncomputable def ec57841_928_1_296 :
    Nat :=
  Nat.mul (nat_lit 128) ec57841_928_1_287

@[reducible] noncomputable def ec57841_928_1_297 :
    Nat :=
  Nat.mul (nat_lit 64) ec57841_928_1_290

@[reducible] noncomputable def ec57841_928_1_298 :
    Nat :=
  Nat.add ec57841_928_1_125 ec57841_928_1_119

@[reducible] noncomputable def ec57841_928_1_299 :
    Nat :=
  Nat.mul (nat_lit 3932160) ec57841_928_1_285

@[reducible] noncomputable def ec57841_928_1_305 :
    Nat :=
  Nat.add ec57841_928_1_195 ec57841_928_1_120

@[reducible] noncomputable def ec57841_928_1_306 :
    Nat :=
  Nat.add ec57841_928_1_151 ec57841_928_1_170

@[reducible] noncomputable def ec57841_928_1_307 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec57841_928_1_313 :
    Nat :=
  Nat.add ec57841_928_1_191 ec57841_928_1_207

@[reducible] noncomputable def ec57841_928_1_316 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec57841_928_1_306

@[reducible] noncomputable def ec57841_928_1_319 :
    Nat :=
  Nat.add ec57841_928_1_218 ec57841_928_1_166

@[reducible] noncomputable def ec57841_928_1_320 :
    Nat :=
  Nat.add ec57841_928_1_263 ec57841_928_1_128

@[reducible] noncomputable def ec57841_928_1_321 :
    Nat :=
  Nat.add ec57841_928_1_167 ec57841_928_1_250

@[reducible] noncomputable def ec57841_928_1_322 :
    Nat :=
  Nat.add ec57841_928_1_219 ec57841_928_1_185

@[reducible] noncomputable def ec57841_928_1_323 :
    Nat :=
  Nat.add ec57841_928_1_236 ec57841_928_1_194

@[reducible] noncomputable def ec57841_928_1_324 :
    Nat :=
  Nat.add ec57841_928_1_206 ec57841_928_1_223

@[reducible] noncomputable def ec57841_928_1_325 :
    Nat :=
  ec57841_928_1_210 ec57841_928_1_239

@[reducible] noncomputable def ec57841_928_1_326 :
    Nat :=
  Nat.add ec57841_928_1_244 ec57841_928_1_176

@[reducible] noncomputable def ec57841_928_1_327 :
    Nat :=
  ec57841_928_1_213 ec57841_928_1_237

@[reducible] noncomputable def ec57841_928_1_332 :
    Nat :=
  Nat.add ec57841_928_1_256 ec57841_928_1_182

@[reducible] noncomputable def ec57841_928_1_333 :
    Nat :=
  ec57841_928_1_213 ec57841_928_1_273

@[reducible] noncomputable def ec57841_928_1_334 :
    Nat :=
  Nat.add ec57841_928_1_165 ec57841_928_1_276

@[reducible] noncomputable def ec57841_928_1_335 :
    Nat :=
  Nat.add ec57841_928_1_269 ec57841_928_1_208

@[reducible] noncomputable def ec57841_928_1_336 :
    Nat :=
  ec57841_928_1_210 ec57841_928_1_260

@[reducible] noncomputable def ec57841_928_1_337 :
    Nat :=
  Nat.add ec57841_928_1_180 ec57841_928_1_266

@[reducible] noncomputable def ec57841_928_1_338 :
    Nat :=
  Nat.add ec57841_928_1_189 ec57841_928_1_258

@[reducible] noncomputable def ec57841_928_1_339 :
    Nat :=
  Nat.add ec57841_928_1_197 ec57841_928_1_264

@[reducible] noncomputable def ec57841_928_1_340 :
    Nat :=
  Nat.add ec57841_928_1_257 ec57841_928_1_176

@[reducible] noncomputable def ec57841_928_1_341 :
    Nat :=
  Nat.add ec57841_928_1_201 ec57841_928_1_267

@[reducible] noncomputable def ec57841_928_1_342 :
    Nat :=
  ec57841_928_1_11 ec57841_928_1_326

@[reducible] noncomputable def ec57841_928_1_343 :
    Nat :=
  ec57841_928_1_3 ec57841_928_1_322

@[reducible] noncomputable def ec57841_928_1_344 :
    Nat :=
  ec57841_928_1_19 ec57841_928_1_323

@[reducible] noncomputable def ec57841_928_1_345 :
    Nat :=
  ec57841_928_1_11 ec57841_928_1_324

@[reducible] noncomputable def ec57841_928_1_346 :
    Nat :=
  ec57841_928_1_11 ec57841_928_1_320

@[reducible] noncomputable def ec57841_928_1_347 :
    Nat :=
  ec57841_928_1_19 ec57841_928_1_321

@[reducible] noncomputable def ec57841_928_1_348 :
    Nat :=
  Nat.add ec57841_928_1_249 ec57841_928_1_261

@[reducible] noncomputable def ec57841_928_1_349 :
    Nat :=
  Nat.add ec57841_928_1_245 ec57841_928_1_270

@[reducible] noncomputable def ec57841_928_1_351 :
    Nat :=
  Nat.add ec57841_928_1_217 ec57841_928_1_255

@[reducible] noncomputable def ec57841_928_1_352 :
    Nat :=
  Nat.add ec57841_928_1_235 ec57841_928_1_275

@[reducible] noncomputable def ec57841_928_1_353 :
    Nat :=
  ec57841_928_1_253 ec57841_928_1_259

@[reducible] noncomputable def ec57841_928_1_354 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec57841_928_1_334

@[reducible] noncomputable def ec57841_928_1_355 :
    Nat :=
  ec57841_928_1_3 ec57841_928_1_340

@[reducible] noncomputable def ec57841_928_1_357 :
    Nat :=
  ec57841_928_1_3 ec57841_928_1_332

@[reducible] noncomputable def ec57841_928_1_358 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec57841_928_1_337

@[reducible] noncomputable def ec57841_928_1_359 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec57841_928_1_335

@[reducible] noncomputable def ec57841_928_1_360 :
    Nat :=
  ec57841_928_1_2 ec57841_928_1_338

@[reducible] noncomputable def ec57841_928_1_361 :
    Nat :=
  ec57841_928_1_2 ec57841_928_1_341

@[reducible] noncomputable def ec57841_928_1_366 :
    Nat :=
  Nat.add ec57841_928_1_247 ec57841_928_1_280

@[reducible] noncomputable def ec57841_928_1_374 :
    Nat :=
  Nat.add ec57841_928_1_233 ec57841_928_1_289

@[reducible] noncomputable def ec57841_928_1_375 :
    Nat :=
  ec57841_928_1_3 ec57841_928_1_353

@[reducible] noncomputable def ec57841_928_1_376 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 503316479)) ec57841_928_1_351

@[reducible] noncomputable def ec57841_928_1_377 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 499)) ec57841_928_1_349

@[reducible] noncomputable def ec57841_928_1_378 :
    Nat :=
  Nat.add ec57841_928_1_224 ec57841_928_1_297

@[reducible] noncomputable def ec57841_928_1_380 :
    Nat :=
  Nat.add ec57841_928_1_299 ec57841_928_1_248

@[reducible] noncomputable def ec57841_928_1_382 :
    Nat :=
  Nat.add ec57841_928_1_220 ec57841_928_1_294

@[reducible] noncomputable def ec57841_928_1_383 :
    Nat :=
  ec57841_928_1_253 ec57841_928_1_296

@[reducible] noncomputable def ec57841_928_1_384 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 62914559)) ec57841_928_1_374

@[reducible] noncomputable def ec57841_928_1_386 :
    Nat :=
  Nat.add ec57841_928_1_282 ec57841_928_1_281

@[reducible] noncomputable def ec57841_928_1_388 :
    Nat :=
  Nat.add ec57841_928_1_288 ec57841_928_1_284

@[reducible] noncomputable def ec57841_928_1_390 :
    Nat :=
  ec57841_928_1_11 ec57841_928_1_383

@[reducible] noncomputable def ec57841_928_1_391 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2047)) ec57841_928_1_380

@[reducible] noncomputable def ec57841_928_1_395 :
    Nat :=
  Nat.add ec57841_928_1_271 ec57841_928_1_313

@[reducible] noncomputable def ec57841_928_1_433 :
    Nat :=
  Nat.add ec57841_928_1_352 ec57841_928_1_286

@[reducible] noncomputable def ec57841_928_1_434 :
    Nat :=
  Nat.add ec57841_928_1_366 ec57841_928_1_262

@[reducible] noncomputable def ec57841_928_1_440 :
    Nat :=
  Nat.add ec57841_928_1_388 ec57841_928_1_240

@[reducible] noncomputable def ec57841_928_1_444 :
    Nat :=
  Nat.add ec57841_928_1_386 ec57841_928_1_230

@[reducible] noncomputable def ec57841_928_1_445 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8053063679)) ec57841_928_1_433

@[reducible] noncomputable def ec57841_928_1_449 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8191)) ec57841_928_1_434

@[reducible] noncomputable def ec57841_928_1_450 :
    Nat :=
  ec57841_928_1_11 ec57841_928_1_444

@[reducible] noncomputable def ec57841_928_1_451 :
    Nat :=
  ec57841_928_1_3 ec57841_928_1_440

@[reducible] noncomputable def ec57841_928_1_469 :
    Nat :=
  Nat.add ec57841_928_1_333 ec57841_928_1_342

@[reducible] noncomputable def ec57841_928_1_507 :
    Nat :=
  Nat.add ec57841_928_1_376 ec57841_928_1_384

@[reducible] noncomputable def ec57841_928_1_508 :
    Nat :=
  Nat.add ec57841_928_1_279 ec57841_928_1_445

@[reducible] noncomputable def ec57841_928_1_546 :
    Nat :=
  Nat.add ec57841_928_1_378 ec57841_928_1_450

@[reducible] noncomputable def ec57841_928_1_547 :
    Nat :=
  Nat.add ec57841_928_1_382 ec57841_928_1_451

@[reducible] noncomputable def ec57841_928_1_552 :
    Nat :=
  Nat.add ec57841_928_1_390 ec57841_928_1_449

@[reducible] noncomputable def ec57841_928_1_569 :
    Nat :=
  Nat.add ec57841_928_1_391 ec57841_928_1_508

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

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

@[reducible] noncomputable def ec11169_2319_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6871947672551424) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12089258196146291736576) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_222 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_226 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 112589990667082268672) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_230 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1208925819614629173657600) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_233 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 450359962668329074688) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_235 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7378697628357903428616192) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_236 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4835703278458516694629) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_237 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_240 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 104857600000) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_241 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_247 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_248 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_250 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7378697628357903428616067) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_353 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec11169_2319_1_214

@[reducible] noncomputable def ec11169_2319_1_469 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_67 C) ec11169_2319_1_216

@[reducible] noncomputable def ec11169_2319_1_521 :
    Real → Real :=
  @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_558 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2319_1_389 C ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_743 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2319_1_646 C ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_2054 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_521 (ec11169_2319_1_2033 C m)

@[reducible] noncomputable def ec11169_2319_1_2055 :
    Nat → Nat → Real → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2033 C m)

@[reducible] noncomputable def ec11169_2319_1_2068 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2055 C m ec11169_2319_1_255

@[reducible] noncomputable def ec11169_2319_1_2070 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 125) (ec11169_2319_1_2033 C m)

@[reducible] noncomputable def ec11169_2319_1_2074 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2055 C m ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_2099 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2319_1_2072 C m) ec11169_2319_1_127

@[reducible] noncomputable def ec11169_2319_1_2107 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 125) (ec11169_2319_1_2072 C m)

@[reducible] noncomputable def ec11169_2319_1_3220 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2070 C m

@[reducible] noncomputable def ec11169_2319_1_3246 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2001 C m

@[reducible] noncomputable def ec11169_2319_1_3254 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2033 C m

@[reducible] noncomputable def ec11169_2319_1_3261 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2099 C m

@[reducible] noncomputable def ec11169_2319_1_3270 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2072 C m

@[reducible] noncomputable def ec11169_2319_1_3274 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2107 C m

@[reducible] noncomputable def ec11169_2319_1_3316 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2075 C m

@[reducible] noncomputable def ec11169_2319_1_3333 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2080 C m

@[reducible] noncomputable def ec11169_2319_1_3381 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2033 C m

@[reducible] noncomputable def ec11169_2319_1_3383 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_1962 C m

@[reducible] noncomputable def ec11169_2319_1_3420 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2033 C m

@[reducible] noncomputable def ec11169_2319_1_3433 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2121 C m

@[reducible] noncomputable def ec11169_2319_1_3434 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_2085 C m

@[reducible] noncomputable def ec11169_2319_1_3450 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec11169_2319_1_1956 C m

@[reducible] noncomputable def ec11169_2560_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 288358400) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4416) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 450359894016524289) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 450359894016524288) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_175 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1104) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 104857600) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_183 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 44153) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_185 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 368934881474191032320) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6871946625024) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_196 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_197 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_198 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2883583993) ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_396 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2560_1_51 C) ec11169_2560_1_193

@[reducible] noncomputable def ec11169_2560_1_485 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2560_1_282 C ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_500 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec11169_2560_1_467 C)

@[reducible] noncomputable def ec11169_2560_1_598 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec11169_2560_1_586 C)

@[reducible] noncomputable def ec11169_2560_1_668 :
    Nat → Real :=
  fun (C : Nat) ↦ ec11169_2560_1_623 C ec11169_2560_1_98

@[reducible] noncomputable def ec11169_2560_1_990 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec11169_2560_1_973 C R) ec11169_2560_1_196

@[reducible] noncomputable def ec11169_2560_1_1008 :
    Real → Nat → Real → Real :=
  fun (c : Real) (C : Nat) (R : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec11169_2560_1_983 c C R)

@[reducible] noncomputable def ec11169_2560_1_1498 :
    Real → Nat → Real :=
  fun (c : Real) (C : Nat) ↦ ec11169_2560_1_965 c C

@[reducible] noncomputable def ec11169_2560_1_1501 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_970 C R

@[reducible] noncomputable def ec11169_2560_1_1502 :
    Nat → Real → Real :=
  fun (C : Nat) (R : Real) ↦ ec11169_2560_1_973 C R

@[reducible] noncomputable def ec11169_2560_1_1528 :
    Real → Nat → Real → Real :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1009 c C R

@[reducible] noncomputable def ec11169_2560_1_1538 :
    Real → Nat → Real → Real :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_1008 c C R

@[reducible] noncomputable def ec11169_2560_1_1563 :
    Real → Nat → Real → Real :=
  fun (c : Real) (C : Nat) (R : Real) ↦ ec11169_2560_1_983 c C R

namespace Size

variable {Q : DigitPrime K}
  {s : Scale Q.q sa}
  {C : ℕ}

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

@[reducible] noncomputable def ec11169_4270_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 17595) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 87751) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 34985984) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_155 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec11169_4270_1_86

@[reducible] noncomputable def ec11169_4270_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec11169_4270_1_154

@[reducible] noncomputable def ec11169_4874_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) ec11169_4874_1_64

@[reducible] noncomputable def ec11169_4874_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 31875) ec11169_4874_1_64

@[reducible] noncomputable def ec11169_4874_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec11169_4874_1_64

@[reducible] noncomputable def ec11169_4874_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec11169_4874_1_64

@[reducible] noncomputable def ec11169_4874_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec11169_4874_1_64

@[reducible] noncomputable def ec11169_4874_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) ec11169_4874_1_64

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Window_Credit
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Path credits for window coefficients

A path grading (`Pot`) on matrices induces a grading on series. If each color's matrix
has the appropriate grade, all factors and windows are graded. Windows further enjoy
a special credit gain: to get credit from one slot it is enough to use only the blocks
of displacement `≥ a` (or alternatively only those of displacement `< b`).

Suppose a color `low` splits into `lo + mid + hi` as in `WindowTest`: the middle piece
gives one credit; each side piece gives `m` credits after one of the above projections.
If at least `m` slots of a window coefficient are low, the coefficient has full (`m`)
credit. Indeed, expand those slots by multilinearity. If some side piece occurs we
get full credit by the special credit gain. Otherwise we get one credit per mid.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window

open Series

variable {C R α : Type*} [Fintype C] [DecidableEq C] [Ring R]

local notation "Mat" => Matrix C C R

variable (t : C → ℝ) (u a b : ℝ)

/-! ## Application in a window test -/

/-- Expanded alphabet, to allow the three extra pieces. -/
structure Color (p : Pot C R) (pool : Set Mat) where
  val : Mat
  score : ℕ
  mem : val ∈ p.grade 1 score
  pool_mem : val ∈ pool

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Window
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Comparison_LowBudget
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Low angular budget from pointwise overlap

An upper bound on the non-angular coefficients and a packing bound on the
directions in which each low signal can cost anything give a bound for the sum
of budgets. In particular each individual budget is controlled.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Low

open NumberField OAI.NumberTheory.Transcendence.Tensor MeasureTheory

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {E : Type}

def integrand (a : Low Q E) (P : Plane) : ℝ :=
  (1 + a.h) / a.s * (max (2 * a.v * P 0 - a.cell.support P) 0 / a.v)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Low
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

@[reducible] noncomputable def ec81416_4772_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4503565266583552) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 137437904896) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4503565266583551) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 68718952448) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_175 :
    Real → Real :=
  fun (c : Real) ↦ ec81416_4772_1_80 c ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_599 :
    Real → Nat → Real :=
  fun (c : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec81416_4772_1_584 c m)

@[reducible] noncomputable def ec81416_4772_1_610 :
    Nat → Real :=
  fun (m : Nat) ↦ ec81416_4772_1_595 m ec81416_4772_1_52

@[reducible] noncomputable def ec81416_4772_1_616 :
    Real → Nat → Real :=
  fun (c : Real) (m : Nat) ↦ ec81416_4772_1_80 c (ec81416_4772_1_610 m)

@[reducible] noncomputable def ec81416_4772_1_617 :
    Real → Nat → Real :=
  fun (c : Real) (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4772_1_556 c m) (ec81416_4772_1_584 c m)

@[reducible] noncomputable def ec81416_4772_1_887 :
    Real → Nat → Real :=
  fun (c : Real) (m : Nat) ↦ ec81416_4772_1_556 c m

@[reducible] noncomputable def ec81416_4772_1_894 :
    Real → Real → Nat → Real :=
  fun (c i : Real) (m : Nat) ↦ ec81416_4772_1_582 c i m

@[reducible] noncomputable def ec81416_4772_1_900 :
    Real → Real → Nat → Real :=
  fun (c C : Real) (m : Nat) ↦ ec81416_4772_1_615 c C m

@[reducible] noncomputable def ec81416_4995_1_250 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20971499) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_253 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2748756262912) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_254 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10485753) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1374378131456) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_261 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 368934881474191032320) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_269 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 180142490440957957) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_272 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_281 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20971513) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 180142490440957952) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_286 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 687189065728) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_292 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_153

@[reducible] noncomputable def ec81416_4995_1_301 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_4995_1_288

@[reducible] noncomputable def ec81416_4995_1_777 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_4995_1_741

@[reducible] noncomputable def ec81416_4995_1_2240 :
    Real → Real → Real → Real :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2223 c k)

@[reducible] noncomputable def ec81416_4995_1_2244 :
    Real → Real → Real :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_2223 c k)

@[reducible] noncomputable def ec81416_4995_1_2249 :
    Real → Real → Real :=
  fun (c k : Real) ↦ ec81416_4995_1_2240 c k ec81416_4995_1_292

@[reducible] noncomputable def ec81416_4995_1_2280 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_4995_1_2259 i k)

@[reducible] noncomputable def ec81416_4995_1_2313 :
    Real → Nat → Real → Real :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2240 c k (ec81416_4995_1_2253 i)

@[reducible] noncomputable def ec81416_4995_1_2319 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2278 i) ec81416_4995_1_292

@[reducible] noncomputable def ec81416_4995_1_2374 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_4995_1_2329 D i k)

@[reducible] noncomputable def ec81416_4995_1_2449 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2399 D i k) ec81416_4995_1_292

@[reducible] noncomputable def ec81416_4995_1_3759 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2259 i k

@[reducible] noncomputable def ec81416_4995_1_3771 :
    Real → Nat → Real → Real :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2316 c i k

@[reducible] noncomputable def ec81416_4995_1_3792 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2399 D i k

@[reducible] noncomputable def ec81416_4995_1_3804 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2329 D i k

@[reducible] noncomputable def ec81416_4995_1_3968 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3759 i k

@[reducible] noncomputable def ec81416_4995_1_4102 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3804 D i k

@[reducible] noncomputable def ec81416_4995_1_4112 :
    Real → Nat → Real → Real :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3771 c i k

@[reducible] noncomputable def ec81416_4995_1_4127 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3792 D i k

@[reducible] noncomputable def ec81416_4995_1_4187 :
    Nat → Real :=
  fun (m : Nat) ↦ Real.log (ec81416_4995_1_64 m)

@[reducible] noncomputable def ec81416_5232_1_101 :
    Nat → Real :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_5232_1_48 D)

@[reducible] noncomputable def ec81416_5232_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2417851639229258347315200) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_165 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1104) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_168 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 120892581961462917365760000) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_172 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2173) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_176 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 24178516392292583473151993) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1208925819614629173657600) ec81416_5232_1_108

@[reducible] noncomputable def ec81416_5232_1_352 :
    Nat → Real :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_48 D) ec81416_5232_1_151

@[reducible] noncomputable def ec81416_5232_1_1270 :
    Nat → Real → Real → Real :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_5232_1_1231 D m k)

@[reducible] noncomputable def ec81416_5232_1_1775 :
    Real → Real → Real :=
  fun (c k : Real) ↦ ec81416_5232_1_1119 c k

@[reducible] noncomputable def ec81416_5232_1_1797 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1162 D m

@[reducible] noncomputable def ec81416_5232_1_1816 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1182 D m

@[reducible] noncomputable def ec81416_5232_1_1827 :
    Nat → Real → Real → Real :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1231 D m k

@[reducible] noncomputable def ec81416_6656_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20971513) ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_6656_1_69

@[reducible] noncomputable def ec81416_6656_1_152 :
    Real → Real :=
  fun (C : Real) ↦ ec81416_6656_1_64 C ec81416_6656_1_36

@[reducible] noncomputable def ec81416_6656_1_451 :
    Real → Nat → Real :=
  fun (C : Real) (i : Nat) ↦ ec81416_6656_1_64 C (ec81416_6656_1_418 i)

@[reducible] noncomputable def ec81416_6656_1_639 :
    Nat → Real :=
  fun (m : Nat) ↦ Real.sqrt (Real.log (ec81416_6656_1_6 m))

@[reducible] noncomputable def ec81416_6903_1_11 :
    Real → Real :=
  fun (r : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) r

@[reducible] noncomputable def ec81416_6903_1_19 :
    Real → Real :=
  fun (t : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false t

@[reducible] noncomputable def ec81416_6903_1_28 :
    Real → Real :=
  fun (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false v

@[reducible] noncomputable def ec81416_6903_1_39 :
    Real → Real :=
  fun (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_6903_1_28 v)

@[reducible] noncomputable def ec81416_6903_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec81416_6903_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec81416_6903_1_45 :
    Real → Real :=
  fun (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_6903_1_28 v)

@[reducible] noncomputable def ec81416_6903_1_55 :
    Real → Real :=
  fun (t : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec81416_6903_1_19 t)

@[reducible] noncomputable def ec81416_6903_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_6903_1_41

@[reducible] noncomputable def ec81416_6903_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_6903_1_40

@[reducible] noncomputable def ec81416_6903_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_6903_1_41

@[reducible] noncomputable def ec81416_6903_1_81 :
    Real → Real :=
  fun (v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_6903_1_39 v)

@[reducible] noncomputable def ec81416_6903_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45035637638692859) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20971513) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1208925819614629173657600) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 687189295104) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10485753) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 45035637638692864) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_6903_1_122

@[reducible] noncomputable def ec81416_6903_1_184 :
    Real → Real → Real :=
  fun (r t : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec81416_6903_1_11 r) (ec81416_6903_1_55 t)

@[reducible] noncomputable def ec81416_6903_1_328 :
    Real → Real → Real → Real :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec81416_6903_1_45 v) (ec81416_6903_1_184 r t)

@[reducible] noncomputable def ec81416_6903_1_356 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec81416_6903_1_344

@[reducible] noncomputable def ec81416_6903_1_357 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec81416_6903_1_344

@[reducible] noncomputable def ec81416_6903_1_360 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_6903_1_356

@[reducible] noncomputable def ec81416_6903_1_363 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec81416_6903_1_356

@[reducible] noncomputable def ec81416_6903_1_365 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec81416_6903_1_356

@[reducible] noncomputable def ec81416_6903_1_371 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec81416_6903_1_356

@[reducible] noncomputable def ec81416_6903_1_405 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_6903_1_146 ec81416_6903_1_357

@[reducible] noncomputable def ec81416_6903_1_411 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec81416_6903_1_126 ec81416_6903_1_371

@[reducible] noncomputable def ec81416_6903_1_471 :
    Real → Real → Real → Real :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec81416_6903_1_405 (ec81416_6903_1_328 r t v)

@[reducible] noncomputable def ec81416_6903_1_772 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_27 i)

@[reducible] noncomputable def ec81416_6903_1_783 :
    Real → Real → Real → Real :=
  fun (r t v : Real) ↦ ec81416_6903_1_471 r t v

@[reducible] noncomputable def ec81416_6903_1_801 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_770 i)

@[reducible] noncomputable def ec81416_6903_1_802 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_6903_1_770 i)

@[reducible] noncomputable def ec81416_6903_1_803 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_772 i)

@[reducible] noncomputable def ec81416_6903_1_806 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_779 i)

@[reducible] noncomputable def ec81416_6903_1_808 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_798 i)

@[reducible] noncomputable def ec81416_6903_1_809 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6903_1_448 (ec81416_6903_1_806 i)

@[reducible] noncomputable def ec81416_6903_1_814 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_805 i)

@[reducible] noncomputable def ec81416_6903_1_815 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_804 i) ec81416_6903_1_70

@[reducible] noncomputable def ec81416_6903_1_816 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_804 i)

@[reducible] noncomputable def ec81416_6903_1_817 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_6903_1_804 i)

@[reducible] noncomputable def ec81416_6903_1_821 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_6903_1_448 (ec81416_6903_1_808 i)

@[reducible] noncomputable def ec81416_6903_1_822 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_803 i)

@[reducible] noncomputable def ec81416_6903_1_823 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_806 i)

@[reducible] noncomputable def ec81416_6903_1_825 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_6903_1_805 i)

@[reducible] noncomputable def ec81416_6903_1_828 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_811 i)

@[reducible] noncomputable def ec81416_6903_1_829 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_809 i)

@[reducible] noncomputable def ec81416_6903_1_830 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_808 i)

@[reducible] noncomputable def ec81416_6903_1_832 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_6903_1_809 i)

@[reducible] noncomputable def ec81416_6903_1_834 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_821 i)

@[reducible] noncomputable def ec81416_6903_1_835 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_821 i) ec81416_6903_1_119

@[reducible] noncomputable def ec81416_6903_1_837 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_816 i) ec81416_6903_1_365

@[reducible] noncomputable def ec81416_6903_1_839 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_6903_1_814 i)

@[reducible] noncomputable def ec81416_6903_1_840 :
    Real → Nat → Real :=
  fun (v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_819 v i)

@[reducible] noncomputable def ec81416_6903_1_841 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_6903_1_821 i)

@[reducible] noncomputable def ec81416_6903_1_842 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_823 i) ec81416_6903_1_40

@[reducible] noncomputable def ec81416_6903_1_844 :
    Real → Real → Nat → Real :=
  fun (r t : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_827 r t i)

@[reducible] noncomputable def ec81416_6903_1_845 :
    Real → Nat → Real :=
  fun (v : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_28 v) (ec81416_6903_1_816 i)

@[reducible] noncomputable def ec81416_6903_1_846 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6903_1_830 i) ec81416_6903_1_40

@[reducible] noncomputable def ec81416_6903_1_847 :
    Real → Nat → Real :=
  fun (t : Real) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec81416_6903_1_833 t i)

@[reducible] noncomputable def ec81416_6903_1_848 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec81416_6903_1_829 i)

@[reducible] noncomputable def ec81416_6903_1_849 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec81416_6903_1_830 i)

@[reducible] noncomputable def ec81416_6903_1_854 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_6903_1_834 i)

@[reducible] noncomputable def ec81416_6903_1_855 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_6903_1_834 i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Marginal_WittInterpolation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Interpolation on Witt grids

For integer forms `L_i`, we simultaneously interpolate products of selectors
`∏ᵢ sel (a_i * L_i(y) - b_i)` (with arbitrary Witt-vector parameters).
For n>0 the selector is a cardinal polynomial: one at zero, vanishing
elsewhere on the q^n-grid. Multiplied by `q^c` the grid side is then large
enough to interpolate these products, since Witt operations in coordinates
are fixed polynomials.

We invoke `OAI.NumberTheory.Transcendence.Grid.eval_mvL_interp` for multivariate interpolation.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking

variable {q e n : ℕ} [Fact q.Prime]
local notation "W" => TruncatedWittVector q e
local notation "G" => ZMod (q ^ e)

variable {R S F : Type} [CommRing R] [CommRing S] [Field F]

variable {A I : Type}

open MvPolynomial hiding map

def nodes (g : Grid q e n F) :
    (Fin n → A → G) ≃ (A × Fin e → g.grid) :=
  Equiv.ofBijective (fun y ij => ⟨coords (g.vec y) ij, g.inside ..⟩)
    ⟨by
      intro x y h
      funext i j
      have : g.vec x j = g.vec y j := by
        ext k
        exact congrArg Subtype.val (congrFun h (j, k))
      exact congrFun (g.injective this) i,
    by
      intro z
      let v (i : A) : W F := .mk q (fun j => (z (i, j)).val)
      choose x hx using fun i => g.covers (v i) (fun j => (z (i, j)).property)
      refine ⟨fun i j => x j i, ?_⟩
      funext ⟨i, j⟩
      apply Subtype.ext
      change (g.enc (x i)).coeff j = _
      rw [hx]
      rfl⟩

open OAI.NumberTheory.Transcendence.Grid

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal.WittPacking
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Marginal_Interpolation
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The marginal interpolation

We construct the kernels from t:marginal. We use selector polynomials
instead of taking moments then inverting Vandermonde, and implement
degree arguments by naturality in the coefficient ring.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal

open WittPacking
open Polynomial hiding map

variable {I J A F : Type} {q e n : ℕ} [Fact q.Prime] [Field F]

local notation "W" => TruncatedWittVector q e F
local notation "G" => ZMod (q ^ e)
local notation "τ" => teich q e

/-- Selector for an added signal after substitution. -/
def slope (n : ℕ) (u x z : W) : Polynomial F :=
  sel n (τ X * map C u + map C x - map C z)

/-- The central substitution, with degeneration parameter t. -/
def point (g : Grid q e n F) (t : F) (x u : Fin n → A → G) (a : A) : W :=
  g.vec u a + τ t⁻¹ * g.vec x a

end OAI.NumberTheory.ExtendedRiemannHypothesis.Marginal
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Mono
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Pressure monotonicity

If a system embeds into another (preserving taps, possibly renaming
rows), the pressure of the former is bounded above by that of the
latter.

1. We first treat literal inclusion of the taps, allowing the taps
   of the first system to use the same tap of the second many times.
2. We prove that if a tap is derivable according to the rules
   (`Bose.Taps`), then it can be explicitly included for free — and
   this remains true in extensions.
3. The theorem follows by iterating.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open Graded

variable {R K L X Y : Type} [CommRing R] [Field K]

/-! ## Literal presence of taps -/

/-- The system literally includes the specified tap. -/
def Includes (T : Bose R L X) (z : Signal R L X) (a : Pair) : Prop :=
  ∃ i : T.I, T.tap i = z ∧ T.loc i = a

/-- Literal extension on the same rows. -/
structure Sub (T U : Bose R L X) : Prop where
  label : U.label = T.label
  row : U.row = T.row
  taps (i : T.I) : U.Includes (T.tap i) (T.loc i)

/-! ## Convexity -/

attribute [local implicit_reducible] place addTap addTaps

/-! ## Free taps -/

open OAI.NumberTheory.Transcendence.Tensor

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Paired
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Cancellation of paired rows

To do comparisons in T, we may adjoin paired rows u and v following
Paired rows in the exchange estimate. Start with a dummy mask, one side row u, and
exchange its head tap for row v. This introduces the pairing phase.

Here we prove the specialization `PairedLaw`, which has a tap of u
at just one additional pair, and none for v (besides its own row).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open Bose

variable {R K L X : Type} [CommRing R] [Field K] {p : ℕ}

def negU : Signal R L (X ⊕ Unit) := -Signal.var (.inr ())

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_TagPressure
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Tag pressure comparison

The input is a finite family of simple masks, eligible for
lowering according to tag certificates. We exchange masks one
at a time (on both the thermal and cold sides). The new phases
preserve goodness of the weight by `PhaseLaw`. Induction on the
size of the family now gives the pressure comparison.

This file proves `tagPressure` (cf. "Tag pressure inequality").
* We only seek o(1), still uniform over prices.
* No finiteness assumption on pressure.
* We state it for normalized pressure. This is equivalent since
  all dummies agree.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Bose Pressure.Exchange

variable {R K L X Y ι : Type} [CommRing R] [Field K] {p : ℕ}

namespace LocalData

/-! ## Why the new phase gives a good weight -/

/-! ## Exchanging one member of a family of masks -/

variable [Finite X] [Finite L] [Finite ι]

section reorder

variable (T : Bose R L X) (w : BoseWeight K L X) (M : ι → Mask) (z : ι → Signal R L X)
    (P : Pricing R K) (t : ℝ)

def familyPress : EReal :=
  (T.masks M z).press P t (BoseWeight.rename Sum.inl w)

end reorder

/-! ## Induction -/

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_Envelope
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upper envelopes for mask families

A single nonnegative function (budget) can cover several masks
on the same signal: charge at most the integral of the budget,
not the sum of separate bounds. More generally we allow an arbitrary
finite collection of budgets each earmarked for a particular signal.
Each mask is either covered by an existing read, or by such a read
together with one budget for the signal.

We also give simpler formulations with an individual upper bound
for each mask, or when every mask is already covered by the existing
reads. In each case we can use as reference system either the base
system or the one after applying another family.
-/

open OAI.NumberTheory.Transcendence.Tensor MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

variable {R K L X α β γ : Type} [CommRing R] [Field K] [Fintype γ]

-- Once a mask has been added, we can strengthen the other reads
-- for the same signal and cover them with smaller budgets.
def Covered (T : Bose R L X) (M : Mask) (x : Signal R L X)
    (b : γ → Plane → ℝ) (z : γ → Signal R L X) : Prop :=
  ∃ g, T.Read x g ∧ M.profile 0 < g 0 ∧
    (M.profile ≤ g ∨ ∃ j, x = z j ∧ ∀ p, M.profile p ≤ g p + b j p)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Mask_ProofExtrusion
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Extrusion

We prove an extrusion formula for regular linear models, directly
for the given price (also in thermal applications). This is
`r:extrusion`, replacing the use of homogeneity with a midpoint
argument. Duplicating a complete family of taps with placements
shifted by a pair with negative intercept, the increase in pressure
is the number of rows times the Bose integral of the associated
hinge.
-/

open OAI.NumberTheory.ExtendedRiemannHypothesis.Bose MeasureTheory

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion

variable {R K Y I : Type} [CommRing R] [Field K]

namespace Setup

variable [Fintype Y] [Finite I] (S : Setup R K)
  (r : Y → Pair) (a : I → Pair) (A : I → Y → R)

noncomputable section

def E (d : Pair) : EReal :=
  S.cost r (extrude a d) (Sum.elim A A)

def H (S : Setup R K) (Y : Type) [Fintype Y] (d : Pair) : ℝ :=
  Fintype.card Y * ∫ p, (d p)⁺ ∂bose S.t

end
end Setup
end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Unique
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.const_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLat_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.nsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.preScale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.rescale_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.zsmul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.add_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.apply_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.evalLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.mk_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.neg_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.pl_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.prodIso_symm_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.rescale_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.siteLinear_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.smul_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sub_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.sum_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.zero_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bose measure uniqueness from hinges

For measures integrating every hinge at a positive threshold with prescribed
expectation (the Bose formula), we show equality by expressing compensated
exponentials (Taylor remainder after the affine part) as integrals of hinges.
This computes a compensated Fourier transform; second differences recover
ordinary Fourier transforms of the measures times a cosine weight.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure

open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {t : ℝ} {μ : Measure Plane}

def cost (t : ℝ) (v : Plane) (a : ℝ) : ℝ := ‖v‖ * potential t (a / ‖v‖)

open Complex (I)
open scoped ComplexConjugate

def Law (μ : Measure Plane) (t : ℝ) : Prop :=
  ∀ (v : Plane) (a : ℝ), 0 < a →
    Integrable (fun P => (⟪v, P⟫ - a)⁺) μ ∧
    ∫ P, (⟪v, P⟫ - a)⁺ ∂μ = cost t v a

variable [SFinite μ]

def halfCost (t : ℝ) (v : Plane) : ℂ :=
  ∫ a in Ioi 0, phase a * (cost t v a : ℂ)

def transform (t : ℝ) (v : Plane) : ℂ := halfCost t v + conj (halfCost t (-v))

def weight (s P : Plane) : NNReal :=
  ⟨2 * (1 - cos ⟪s, P⟫), mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one _))⟩

def weighted (μ : Measure Plane) (s : Plane) : Measure Plane :=
  μ.withDensity fun P => weight s P

end OAI.NumberTheory.ExtendedRiemannHypothesis.BoseMeasure
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Measure_Sandwich
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.hull_singleton _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_at_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_seg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.support_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.zero_mem _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.axis_inner _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.inner_axis
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Squeezing a profile's price between those of hinge portfolios

Abstracts the determination step of the one-row argument in the manuscript.
We are given integral values (Bose hinge costs) on all hinges, restricted as
usual to those with strictly negative intercept. Suppose we additionally
assign a value to a PL profile vanishing near zero. If this passes upper
and lower consistency checks against signed portfolios of hinges, we show
the value must be exactly the profile's Bose integral.

* Take the resulting positive ledger (`Market.Trade`) as constraints on
  a positive linear functional on compactly supported test functions on
  the punctured plane. Indeed we can find one by M. Riesz extension.
* Represent the functional by a measure. Approximation by test functions,
  controlling infinity via four-hinge buffers of arbitrarily low cost,
  proves the measure correctly prices every trade by integration.
* In particular this matches hinge integrals, thus by uniqueness the measure
  has to be the Bose measure, so all prices are Bose integrals.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Real Set Filter MeasureTheory
open scoped Topology RealInnerProductSpace
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace BoseMeasure

structure Market where
  t : ℝ
  pos : 0 < t
  f : PL
  hz : ∀ᶠ P in 𝓝 0, f P = 0
  r : ℝ
  test (p q : PL) : IsSum p → IsSum q →
    (f + p ≤ q → r + (∫ P, p P ∂(bose t)) ≤ ∫ P, q P ∂(bose t)) ∧
    (q ≤ f + p → (∫ P, q P ∂(bose t)) ≤ r + ∫ P, p P ∂(bose t))

namespace Market
variable (M : Market)

/-- Trade profile `h` with booked value `y`, using `a` units of the target profile. -/
def Trade (a : ℝ) (h : PL) (y : ℝ) : Prop :=
  ∃ p q, IsSum p ∧ IsSum q ∧ h = a • M.f + p - q ∧
    y = a * M.r + (∫ P, p P ∂(bose M.t)) - ∫ P, q P ∂(bose M.t)

theorem of_sum {p} (hp : IsSum p) : M.Trade 0 p (∫ P, p P ∂(bose M.t)) :=
  ⟨_, _, hp, .zero, by simp⟩

theorem zero : M.Trade 0 0 0 := by simpa using M.of_sum IsSum.zero

namespace Trade
variable {M} {a b y z : ℝ} {h k : PL}

theorem add (t : M.Trade a h y) (u : M.Trade b k z) : M.Trade (a + b) (h + k) (y + z) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  obtain ⟨p', q', hp', hq', rfl, rfl⟩ := u
  refine ⟨_, _, hp.add hp', hq.add hq', by rw [add_smul]; abel, ?_⟩
  simp only [PL.add_apply, integral_add (hp.integrable _) (hp'.integrable _),
    integral_add (hq.integrable _) (hq'.integrable _)]
  ring

theorem smul (t : M.Trade a h y) (hb : 0 ≤ b) : M.Trade (b * a) (b • h) (b * y) := by
  obtain ⟨p, q, hp, hq, rfl, rfl⟩ := t
  refine ⟨_, _, hp.smul hb, hq.smul hb, by rw [smul_sub, smul_add, smul_smul], ?_⟩
  simp only [PL.smul_apply, integral_const_mul]
  ring

end Trade

/-! ### Extension to test functions -/

open CompactlySupported

abbrev X := ↥(({0} : Set Plane)ᶜ)
local notation "Tests" => C_c(X, ℝ)

local instance instLocallyCompactSpaceX_raa76e9_1 : LocallyCompactSpace X := isClosed_singleton.isOpen_compl.locallyCompactSpace
/-- Upper bounds: charge a test at most the price of any majorizing trade. -/
def limits : PointedCone ℝ (Tests × ℝ) where
  carrier := {b | ∃ a h, M.Trade a h b.2 ∧ ∀ x : X, b.1 x ≤ h x}
  zero_mem' := ⟨_, _, M.zero, fun _ => le_rfl⟩
  add_mem' := by
    rintro _ _ ⟨_, _, t, ht⟩ ⟨_, _, u, hu⟩
    exact ⟨_, _, t.add u, fun x => add_le_add (ht x) (hu x)⟩
  smul_mem' := by
    rintro ⟨c, hc⟩ _ ⟨_, _, t, ht⟩
    exact ⟨_, _, t.smul hc, fun x => mul_le_mul_of_nonneg_left (ht x) hc⟩

def Fits (μ : Measure X) : Prop :=
  ∀ ⦃a h y⦄, M.Trade a h y → ∀ g : Tests, (∀ x : X, g x ≤ h x) → ∫ x, g x ∂μ ≤ y

/-! ### Recovery via compact lower approximants -/

end Market

end BoseMeasure

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Placement
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Placement of degree legs

Joint convexity and translation invariance follow sectorwise. Keep
placements of classical label information fixed.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K S L X I : Type} [Finite X] [Finite I]

/-- As in `sectorView`, temporarily with abstract sites. -/
def placed (V : View S L) (r : X → S) (t : I → S) (n : ℕ) (d : Deg X I) :
    View S ((Fin n → L) × Word n d) :=
  let loc (J : Type) [Finite J] (a : J → S) : View S (J →₀ ℕ) :=
    (View.pi (fun j => View.atom (a j) ℕ)).comap (fun f => f)
  (V.pow n).prod ((((loc X r).prod (loc I t)).pow n).comap Word.val)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Wire
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The one-row one-tap system

Evaluate via the geometric partition sum. Each contributing sector
is exactly a shared word-label between the two sites.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I : Type} [Field K] {v : AbsoluteValue K ℝ} (p : PlanePrice v)
    (a : Graded K L X I) (x : X) (i : I)

noncomputable def diag : ℕ →+ Deg X I :=
  (Finsupp.singleAddHom x).prod (Finsupp.singleAddHom i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Tag_Dwork
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The Dwork slope

The Dwork splitting function is integral after scaling at the precise slope
`(p - 1)/p²`. Here we prove this as integrality of
`exp(π(S X - S^p X^p))` for local comparison data.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData

open PowerSeries

variable {R K : Type} [CommRing R] [Field K] [CharZero K] {p : ℕ} [hp : Fact p.Prime]
  (D : LocalData R K p) {v : AbsoluteValue K ℝ}

/-! ## Coefficient bound for the log-tail -/

/-! ## Splitting function -/

def principal : PowerSeries K :=
  (D.pi * D.s) • X - (D.pi * D.s ^ p) • X ^ p

/-- Negative tail, divided by π. -/
def tail : PowerSeries K :=
  D.pi⁻¹ • (principal D - rescale (D.pi * D.s) (ArtinHasse.logSeries K p))

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Round_Sampling
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Rounding smoothed excess for a finite separated sample. See manuscript lines 920–1011.

* Take a fine mesh on the log circle of circumference `B`, much finer than sample spacing.
* Choose one lift per mesh cell. Use probabilities suggested by `W`, so that a sample point
  with shifted log coordinate `y` in an inner window belongs to the chosen cells with
  probability at least `W y` up to a small Lipschitz error.
* We actually count membership in the **trimmed** cells. The mesh has been chosen to
  prevent simultaneous losses to boundary strips (in each period).
* With a fixed shift, each cell contributes at most the maximum sample weight. Use exponential
  moments to round the lift choices simultaneously for a net of shifts; this is only a loss
  logarithmic in the net size in the exponent of the concentration estimate.
* Transfer to all shifts by relaxing the trim.

The quantitative parameters differ slightly from the manuscript. In particular, our number
of cells will be closer to the sample size, so the crude score bound per cell already gives
the needed concentration (no extra argument for independence at spaced sample points).
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round

open Finset Real

variable {ι : Type*} {B R : ℝ} {N : ℕ}

/-! ## Periods available in the outer window -/

namespace Mesh

/-! ## Expected score estimate -/

-- Pointwise expected inclusion score, before multiplying by the sample weight
def inclusion (g : Mesh B N) (W : ℝ → ℝ) (R r y : ℝ) : ℝ :=
  ∑ i, ∑ k ∈ periods B R,
    if g.left i k + r ≤ y ∧ y ≤ g.right i k - r then W (g.left i k) else 0

def boundaryCharge (g : Mesh B N) (R r y : ℝ) : ℝ :=
  ∑ k ∈ periods B R, if ∃ i, |y - g.left i k| ≤ r then 1 else 0

/-! ## Rounding and transfer from a net -/

end Mesh

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Primes_Round_BandLift
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.LowSensors.Resolution.instFintypeIndex _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
Exponentiate cells from the sampling argument to obtain bands. Before trimming the band
is fundamental. After trimming it lies buffered inside the fundamental band, retaining
almost all its length, and its prime weights dominate our scores.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh

open Finset Real

variable {B : ℝ} {N : ℕ}

def Encodes (g : Mesh B N) (a : Fin N → ℤ) (r : ℝ) (L : Band) : Prop :=
  ∀ x, x ∈ L.carrier ↔ ∃ i,
    exp (g.left i (a i) + r) ≤ x ∧ x ≤ exp (g.right i (a i) - r)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Round.Mesh
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the regular bins

* Bin count and width bounds.
* Open sector characterization.
* Negative and positive input bins.
-/

section
noncomputable section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open Set
open scoped RealInnerProductSpace

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

variable {q : ℕ} (p : Params q)

@[reducible] noncomputable def ec5220_1133_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 330573824) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40375) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 659406848) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 329703424) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 53125) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_150 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 330573821) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_158 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 161925) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 27625) ec5220_1133_1_69

@[reducible] noncomputable def ec5220_1133_1_205 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec5220_1133_1_147

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Construct_Pulse
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Building the filtered multiplication circuit

This proves the construction step of the pulse theorem
(`Construction`), using the integer split theorem.
See "The circuit" and t:born. We follow the algorithm and reason
compositionally about birth cost using `Birth.Can`. In particular,
the results of earlier steps are available at all later stages of
the construction.

Order:

* Set up budgets for log widths and birth errors.
* Derive vector fan and gap split rules (`Toolkit`).
* Construct a branch with small-width factor packets, then the
  two-branch multiplication step (`fork`).
* Iterate, bounding log widths linearly in degree times `log⁴ B`.

We need just two copies of the computation: lead and full (rather
than operating coefficientwise on polynomials). They are run as
a single circuit over the product ring. In particular, the two
have common geometry.
-/

noncomputable section

open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
namespace Build

/-!
### Budgets for the circuit construction

We use **integer** budgets for log widths: one unit is
`(log B)⁴ / 10`, enough to cover a split (fan or gap), a sum
over all bins, or a subtraction. This gives simple width
bookkeeping as we follow the pulse algorithm; ten units per
stage suffice.

Similarly `fee` is our unit for birth error, namely the allowance
for one gap split on a paired signal (`2n` scalars). A fee also
suffices for all fan splits of a branch. Thus a stage incurs
at most three fees.
-/

section

variable {q : ℕ} (p : Params q)

variable {p}

namespace Room

@[reducible] noncomputable def _root_.ec51394_2693_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def _root_.ec51394_2693_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2693_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2693_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2693_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 390625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2693_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2693_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec51394_2693_1_7

@[reducible] noncomputable def _root_.ec51394_2693_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec51394_2693_1_7

@[reducible] noncomputable def _root_.ec51394_2693_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec51394_2693_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec51394_2693_1_72

@[reducible] noncomputable def _root_.ec51394_2794_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def _root_.ec51394_2794_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 390625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2794_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_2794_1_58

@[reducible] noncomputable def _root_.ec51394_2794_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1600) ec51394_2794_1_66

@[reducible] noncomputable def _root_.ec51394_2794_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec51394_2794_1_59

@[reducible] noncomputable def _root_.ec51394_2794_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) ec51394_2794_1_60

@[reducible] noncomputable def _root_.ec51394_2794_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec51394_2794_1_65

@[reducible] noncomputable def _root_.ec51394_2794_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_2794_1_61

@[reducible] noncomputable def _root_.ec51394_2794_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec51394_2794_1_64

@[reducible] noncomputable def _root_.ec51394_2794_1_127 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec51394_2794_1_61

@[reducible] noncomputable def _root_.ec51394_2794_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec51394_2794_1_65

@[reducible] noncomputable def _root_.ec51394_2794_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec51394_2794_1_61

@[reducible] noncomputable def _root_.ec51394_2794_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) ec51394_2794_1_58

@[reducible] noncomputable def _root_.ec51394_2794_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec51394_2794_1_65

@[reducible] noncomputable def _root_.ec51394_2794_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec51394_2794_1_61

@[reducible] noncomputable def _root_.ec51394_2794_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec51394_2794_1_65

@[reducible] noncomputable def _root_.ec51394_2794_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_2794_1_65

@[reducible] noncomputable def _root_.ec51394_2794_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec51394_2794_1_61

@[reducible] noncomputable def _root_.ec51394_2794_1_145 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 640) ec51394_2794_1_62

@[reducible] noncomputable def _root_.ec51394_2794_1_197 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2139) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_202 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4503599627370496) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 17592186044416) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_211 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2691) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_212 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_213 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5957) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_216 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1065383) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_217 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 562949953421312) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_222 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1228867) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_224 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 31579) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_225 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_231 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_235 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2199023255552) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_238 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_243 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1348007) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_254 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 946243) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 181723) ec51394_2794_1_139

@[reducible] noncomputable def _root_.ec51394_2794_1_291 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_2794_1_225

@[reducible] noncomputable def _root_.ec51394_2794_1_335 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_2794_1_213

@[reducible] noncomputable def _root_.ec51394_2794_1_377 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_2794_1_119 ec51394_2794_1_61

@[reducible] noncomputable def _root_.ec51394_2794_1_397 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_2794_1_143 ec51394_2794_1_64

@[reducible] noncomputable def _root_.ec51394_2794_1_439 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_2794_1_140 ec51394_2794_1_66

@[reducible] noncomputable def _root_.ec51394_2794_1_769 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec51394_2794_1_774 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec51394_2794_1_769

@[reducible] noncomputable def _root_.ec51394_2794_1_775 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 13) ec51394_2794_1_769

@[reducible] noncomputable def _root_.ec51394_2794_1_776 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 52) ec51394_2794_1_769

@[reducible] noncomputable def _root_.ec51394_2794_1_778 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec51394_2794_1_769

@[reducible] noncomputable def _root_.ec51394_2794_1_780 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 31) ec51394_2794_1_769

@[reducible] noncomputable def _root_.ec51394_2794_1_783 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 44) ec51394_2794_1_769

@[reducible] noncomputable def _root_.ec51394_2794_1_784 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec51394_2794_1_769

@[reducible] noncomputable def _root_.ec51394_2794_1_785 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 39) ec51394_2794_1_769

@[reducible] noncomputable def _root_.ec51394_2794_1_789 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec51394_2794_1_769

@[reducible] noncomputable def _root_.ec51394_2794_1_889 :
    Real :=
  ec51394_2794_1_291 ec51394_2794_1_776

@[reducible] noncomputable def _root_.ec51394_2794_1_891 :
    Real :=
  ec51394_2794_1_291 ec51394_2794_1_783

@[reducible] noncomputable def _root_.ec51394_2794_1_893 :
    Real :=
  ec51394_2794_1_291 ec51394_2794_1_789

@[reducible] noncomputable def _root_.ec51394_2794_1_942 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec51394_2794_1_924

@[reducible] noncomputable def _root_.ec51394_2794_1_956 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec51394_2794_1_942

@[reducible] noncomputable def _root_.ec51394_2886_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2886_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2886_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 390625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2886_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def _root_.ec51394_2886_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2886_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2886_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2886_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_2886_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec51394_2886_1_6

@[reducible] noncomputable def _root_.ec51394_2886_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec51394_2886_1_6

@[reducible] noncomputable def _root_.ec51394_2886_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec51394_2886_1_6

@[reducible] noncomputable def _root_.ec51394_2886_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec51394_2886_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec51394_2886_1_69

@[reducible] noncomputable def _root_.ec51394_3108_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 390625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def _root_.ec51394_3108_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100000000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3108_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec51394_3108_1_30

@[reducible] noncomputable def _root_.ec51394_3108_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec51394_3108_1_25

@[reducible] noncomputable def _root_.ec51394_3108_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec51394_3108_1_25

@[reducible] noncomputable def _root_.ec51394_3108_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) ec51394_3108_1_27

@[reducible] noncomputable def _root_.ec51394_3108_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec51394_3108_1_29

@[reducible] noncomputable def _root_.ec51394_3108_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec51394_3108_1_25

@[reducible] noncomputable def _root_.ec51394_3108_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec51394_3108_1_29

@[reducible] noncomputable def _root_.ec51394_3108_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2560) ec51394_3108_1_28

@[reducible] noncomputable def _root_.ec51394_3108_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) ec51394_3108_1_29

@[reducible] noncomputable def _root_.ec51394_3108_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1600) ec51394_3108_1_26

@[reducible] noncomputable def _root_.ec51394_3108_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec51394_3108_1_25

@[reducible] noncomputable def _root_.ec51394_3108_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec51394_3108_1_29

@[reducible] noncomputable def _root_.ec51394_3108_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec51394_3108_1_56

@[reducible] noncomputable def _root_.ec51394_3108_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 833) ec51394_3108_1_56

@[reducible] noncomputable def _root_.ec51394_3108_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec51394_3108_1_56

@[reducible] noncomputable def _root_.ec51394_3108_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec51394_3108_1_56

@[reducible] noncomputable def _root_.ec51394_3108_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5957) ec51394_3108_1_56

@[reducible] noncomputable def _root_.ec51394_3108_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec51394_3108_1_56

@[reducible] noncomputable def _root_.ec51394_3108_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec51394_3108_1_56

@[reducible] noncomputable def _root_.ec51394_3108_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec51394_3108_1_56

@[reducible] noncomputable def _root_.ec51394_3108_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 181723) ec51394_3108_1_56

@[reducible] noncomputable def _root_.ec51394_3108_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_3108_1_107

@[reducible] noncomputable def _root_.ec51394_3108_1_172 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_3108_1_62 ec51394_3108_1_26

@[reducible] noncomputable def _root_.ec51394_3108_1_325 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec51394_3108_1_334 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec51394_3108_1_325

@[reducible] noncomputable def _root_.ec51394_3108_1_336 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12) ec51394_3108_1_325

@[reducible] noncomputable def _root_.ec51394_3108_1_338 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec51394_3108_1_325

@[reducible] noncomputable def _root_.ec51394_3108_1_339 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec51394_3108_1_325

@[reducible] noncomputable def _root_.ec51394_3108_1_340 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec51394_3108_1_325

@[reducible] noncomputable def _root_.ec51394_3108_1_397 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_3108_1_110 ec51394_3108_1_339

@[reducible] noncomputable def _root_.ec51394_3108_1_425 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec51394_3108_1_418

@[reducible] noncomputable def _root_.ec51394_3108_1_436 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec51394_3108_1_425

@[reducible] noncomputable def _root_.ec51394_3226_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3226_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 10)

@[reducible] noncomputable def _root_.ec51394_3226_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100000000) ec51394_3226_1_24

@[reducible] noncomputable def _root_.ec51394_3226_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec51394_3226_1_24

end Room

variable (p)

@[reducible] noncomputable def _root_.ec51394_3539_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3539_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3539_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3539_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3539_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_3539_1_20

@[reducible] noncomputable def _root_.ec51394_3539_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_3539_1_22

@[reducible] noncomputable def _root_.ec51394_3539_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec51394_3539_1_22

@[reducible] noncomputable def _root_.ec51394_3539_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec51394_3539_1_41 ec51394_3539_1_21

@[reducible] noncomputable def _root_.ec51394_3539_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec51394_3539_1_143

@[reducible] noncomputable def _root_.ec51394_3539_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec51394_3539_1_156

@[reducible] noncomputable def _root_.ec51394_3539_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec51394_3539_1_156

@[reducible] noncomputable def _root_.ec51394_3539_1_172 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec51394_3539_1_156

@[reducible] noncomputable def _root_.ec51394_3539_1_229 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec51394_3539_1_222

@[reducible] noncomputable def _root_.ec51394_3667_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3667_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3667_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3667_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_3667_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_3667_1_14

@[reducible] noncomputable def _root_.ec51394_3667_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec51394_3667_1_85

@[reducible] noncomputable def _root_.ec51394_3667_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec51394_3667_1_95

@[reducible] noncomputable def _root_.ec51394_3667_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec51394_3667_1_111

end

open Birth

variable {q : ℕ} {p : Params q} {K : Type} [Field K]
variable {n : ℕ} {E : Type} {S T : State}

/-! ### Split rules on vectors -/

@[reducible] noncomputable def _root_.ec51394_7750_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_7750_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_7750_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_7750_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_7750_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_7750_1_9

@[reducible] noncomputable def _root_.ec51394_7750_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec51394_7750_1_21

@[reducible] noncomputable def _root_.ec51394_7750_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec51394_7750_1_35

@[reducible] noncomputable def _root_.ec51394_7750_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec51394_7750_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec51394_7750_1_100

@[reducible] noncomputable def _root_.ec51394_8020_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_8020_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_8020_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_8020_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_8020_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_8020_1_7

@[reducible] noncomputable def _root_.ec51394_8020_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec51394_8020_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec51394_8020_1_61

/-! ### One branch -/

/-! ### Two-branch step and iteration

The loop invariant alternates between two types of prefixes:
`CanRun s d` after a gap split at stage `d`, and
`CanEnd s d` after following that by a fork (stage `d+1`).

After a gap split we keep as live variables the initial lower packet `a`
and the latest upper packet `v`. After a fork, `a` and its output.
All other packets needed for the certificate can be quantified
existentially. Thus we do not have to relate internal variables of the
computation between different states.
-/

end Build

open Build Birth

@[reducible] noncomputable def _root_.ec51394_17079_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_17079_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_17079_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_17079_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec51394_17079_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec51394_17079_1_7

@[reducible] noncomputable def _root_.ec51394_17079_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec51394_17079_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec51394_17079_1_63

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Fraction
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Geometry of the horizontal fraction test

For separated bins the ratio used in Definition t:retention is stable:
if some triple in the bins is good, every other triple satisfies the
same estimate with twice the tolerance. As a consequence, when two
input momenta in those sectors (also allowing very small inputs) sum to a
momentum in the retained output sector, each factor receives nearly the
desired horizontal momentum. We give an absolute error estimate when the
total horizontal momentum is bounded.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin

variable {q : ℕ} {p : Params q} {x y w : p.Bin} {n : ℕ} {a b c : ℝ}

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {P X Y : Plane}

@[reducible] noncomputable def ec9403_4037_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec9403_4037_1_58

@[reducible] noncomputable def ec9403_4037_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec9403_4037_1_58

@[reducible] noncomputable def ec9403_4037_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec9403_4037_1_58

@[reducible] noncomputable def ec9403_4037_1_114 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 27625) ec9403_4037_1_58

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_LowBand
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The low-digit window

Across powers up to degree k=m we will stay near horizontal
momentum 1/k per degree. The regularity assumptions on the scale
data ensure the low input gets a tag throughout the window.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor
open OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

variable {q : ℕ}

variable (p : Params q) {f : ℝ}

@[reducible] noncomputable def ec75964_1196_1_2 :
    Real → Real :=
  fun (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true f

@[reducible] noncomputable def ec75964_1196_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_1196_1_22

@[reducible] noncomputable def ec75964_1196_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec75964_1196_1_22

@[reducible] noncomputable def ec75964_1196_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec75964_1196_1_19

@[reducible] noncomputable def ec75964_1196_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec75964_1196_1_41

@[reducible] noncomputable def ec75964_1196_1_112 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec75964_1196_1_115 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

@[reducible] noncomputable def ec75964_1196_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec75964_1196_1_112

@[reducible] noncomputable def ec75964_1196_1_138 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec75964_1196_1_126

@[reducible] noncomputable def ec75964_1196_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec75964_1196_1_126

@[reducible] noncomputable def ec75964_1196_1_195 :
    Real :=
  ec75964_1196_1_84 ec75964_1196_1_115 ec75964_1196_1_28

@[reducible] noncomputable def ec75964_1196_1_203 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec75964_1196_1_195

@[reducible] noncomputable def ec75964_1438_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_27 :
    Nat → Real :=
  fun (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_16 h)

@[reducible] noncomputable def ec75964_1438_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_1438_1_11

@[reducible] noncomputable def ec75964_1438_1_64 :
    Real :=
  @OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc ec75964_1438_1_19)))

@[reducible] noncomputable def ec75964_1438_1_66 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec75964_1438_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec75964_1438_1_66

@[reducible] noncomputable def ec75964_1438_1_97 :
    Real :=
  ec75964_1438_1_53 ec75964_1438_1_64 ec75964_1438_1_21

@[reducible] noncomputable def ec75964_1438_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec75964_1438_1_97

@[reducible] noncomputable def ec75964_2427_1_4 :
    Real → Real :=
  fun (l : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true l

@[reducible] noncomputable def ec75964_2427_1_7 :
    Real → Real :=
  fun (δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true δ

@[reducible] noncomputable def ec75964_2427_1_10 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Nat :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale.m q sa s

@[reducible] noncomputable def ec75964_2427_1_24 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ ec75964_2427_1_9 (ec75964_2427_1_10 q sa s)

@[reducible] noncomputable def ec75964_2427_1_33 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_24 q sa s)

@[reducible] noncomputable def ec75964_2427_1_48 :
    Real :=
  @OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))

@[reducible] noncomputable def ec75964_2427_1_51 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec75964_2427_1_48

@[reducible] noncomputable def ec75964_2427_1_55 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ ec75964_2427_1_37 (ec75964_2427_1_24 q sa s) ec75964_2427_1_16

@[reducible] noncomputable def ec75964_2427_1_60 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_55 q sa s)

@[reducible] noncomputable def ec75964_2427_1_62 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ ec75964_2427_1_6 (ec75964_2427_1_55 q sa s)

@[reducible] noncomputable def ec75964_2427_1_64 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_62 q sa s)

@[reducible] noncomputable def ec75964_2427_1_82 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec75964_2427_1_17 (ec75964_2427_1_55 q sa s)

@[reducible] noncomputable def ec75964_2427_1_84 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ ec75964_2427_1_22 ec75964_2427_1_17 (ec75964_2427_1_62 q sa s)

@[reducible] noncomputable def ec75964_2427_1_93 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_84 q sa s)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Accounting
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integration for the two-cost comparison

We change variables (vertical reflection and scaling) so that the
conditioning cost cancels against part of the saving on the
completion side, and integrate a homogeneous majorant for their
sum plus the gain. This implements the crucial D₀ cancellation in
the manuscript without needing a symbol for D₀.

Use the two-cost comparison to get a lower bound for E(c(1+σ)). An affine
line which goes through this bound and the upper bound for E(c) also gives
a lower bound further right, by convexity.
-/

noncomputable section

open MeasureTheory OAI.NumberTheory.Transcendence.Tensor

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant

variable {q : ℕ} (p : Params q)

/-!
## Majorant estimate

The majorant only needs two errors relative to mirror data, near the
vertical and the diagonal. The latter costs O(c²): this precision is
possible because the excess here is itself O(c).
-/

/-! ## Cancellation and gain -/

/-! ## Combining -/

/-! ## Price secant -/

@[reducible] noncomputable def ec73359_12287_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 4)

@[reducible] noncomputable def ec73359_12287_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec73359_12287_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec73359_12287_1_21

@[reducible] noncomputable def ec73359_12287_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12287_1_21

@[reducible] noncomputable def ec73359_12287_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12287_1_22

@[reducible] noncomputable def ec73359_12287_1_49 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_18 q)

@[reducible] noncomputable def ec73359_12287_1_54 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_12287_1_22

@[reducible] noncomputable def ec73359_12287_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec73359_12287_1_46

@[reducible] noncomputable def ec73359_12287_1_75 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_49 q)

@[reducible] noncomputable def ec73359_12287_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec73359_12287_1_46

@[reducible] noncomputable def ec73359_12287_1_108 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12287_1_44 ec73359_12287_1_23

@[reducible] noncomputable def ec73359_12287_1_118 :
    Nat → Real → Real :=
  fun (q : Nat) ↦ ec73359_12287_1_61 (ec73359_12287_1_49 q)

@[reducible] noncomputable def ec73359_12287_1_133 :
    Nat → Real :=
  fun (q : Nat) ↦ ec73359_12287_1_118 q ec73359_12287_1_46

@[reducible] noncomputable def ec73359_12287_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_12287_1_139

@[reducible] noncomputable def ec73359_12287_1_159 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec73359_12287_1_146

@[reducible] noncomputable def ec73359_12287_1_161 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_151 q)

@[reducible] noncomputable def ec73359_12287_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec73359_12287_1_146

@[reducible] noncomputable def ec73359_12287_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec73359_12287_1_146

@[reducible] noncomputable def ec73359_12287_1_168 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12287_1_146

@[reducible] noncomputable def ec73359_12287_1_234 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_12287_1_225

@[reducible] noncomputable def ec73359_12287_1_269 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12287_1_264 q)

@[reducible] noncomputable def ec73359_12445_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec73359_12445_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_25

@[reducible] noncomputable def ec73359_12445_1_59 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_28 q)

@[reducible] noncomputable def ec73359_12445_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_12445_1_27

@[reducible] noncomputable def ec73359_12445_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_12445_1_27

@[reducible] noncomputable def ec73359_12445_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_12445_1_25

@[reducible] noncomputable def ec73359_12445_1_97 :
    Nat → Real → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_59 q)

@[reducible] noncomputable def ec73359_12445_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec73359_12445_1_58

@[reducible] noncomputable def ec73359_12445_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec73359_12445_1_58

@[reducible] noncomputable def ec73359_12445_1_111 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_59 q)

@[reducible] noncomputable def ec73359_12445_1_116 :
    Nat → Real → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_12445_1_111 q)

@[reducible] noncomputable def ec73359_12445_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_12445_1_57 ec73359_12445_1_29

@[reducible] noncomputable def ec73359_12445_1_167 :
    Nat → Real → Real :=
  fun (q : Nat) ↦ ec73359_12445_1_81 (ec73359_12445_1_59 q)

@[reducible] noncomputable def ec73359_12445_1_281 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_12445_1_272 q)

@[reducible] noncomputable def ec73359_12445_1_312 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_12445_1_301

@[reducible] noncomputable def ec73359_13280_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec73359_13280_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 2)

@[reducible] noncomputable def ec73359_13280_1_35 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_15 q)

@[reducible] noncomputable def ec73359_13280_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_13280_1_16

@[reducible] noncomputable def ec73359_13280_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec73359_13280_1_16

@[reducible] noncomputable def ec73359_13280_1_53 :
    Nat → Real → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec73359_13280_1_35 q)

@[reducible] noncomputable def ec73359_13280_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec73359_13280_1_39

@[reducible] noncomputable def ec73359_13280_1_64 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_35 q)

@[reducible] noncomputable def ec73359_13280_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_13280_1_39

@[reducible] noncomputable def ec73359_13280_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec73359_13280_1_39

@[reducible] noncomputable def ec73359_13280_1_129 :
    Nat → Real :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec73359_13280_1_126 q)

@[reducible] noncomputable def ec73359_13280_1_141 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec73359_13280_1_137

@[reducible] noncomputable def ec73359_14636_1_14 :
    Real → Real :=
  fun (τ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true τ

@[reducible] noncomputable def ec73359_14636_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec73359_14636_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec73359_14636_1_21

@[reducible] noncomputable def ec73359_14636_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_14636_1_20

@[reducible] noncomputable def ec73359_14636_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec73359_14636_1_22

@[reducible] noncomputable def ec73359_14636_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec73359_14636_1_21

@[reducible] noncomputable def ec73359_14636_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec73359_14636_1_21

@[reducible] noncomputable def ec73359_14636_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec73359_14636_1_19

@[reducible] noncomputable def ec73359_14636_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec73359_14636_1_45

@[reducible] noncomputable def ec73359_14636_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec73359_14636_1_45

@[reducible] noncomputable def ec73359_14636_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec73359_14636_1_45

@[reducible] noncomputable def ec73359_14636_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19125) ec73359_14636_1_45

@[reducible] noncomputable def ec73359_14636_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73359_14636_1_45

@[reducible] noncomputable def ec73359_14636_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73359_14636_1_76

@[reducible] noncomputable def ec73359_14636_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec73359_14636_1_43 ec73359_14636_1_19

@[reducible] noncomputable def ec73359_14636_1_273 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec73359_14636_1_265

@[reducible] noncomputable def ec73359_14636_1_279 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec73359_14636_1_273

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Seed_Extract
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Packet structure of a high seed

Extraction from the last fork. See "Geometry of the last multiplication".
-/

noncomputable section

/-! ## Numerical clock geometry -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ} (p : Params q)

@[reducible] noncomputable def _root_.ec4519_1151_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1151_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4519_1151_1_13

@[reducible] noncomputable def _root_.ec4519_1151_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec4519_1151_1_13

@[reducible] noncomputable def _root_.ec4519_1151_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_1151_1_13

@[reducible] noncomputable def _root_.ec4519_1151_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_1151_1_67

@[reducible] noncomputable def _root_.ec4519_1151_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_1151_1_82

@[reducible] noncomputable def _root_.ec4519_1231_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1231_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_1231_1_7

@[reducible] noncomputable def _root_.ec4519_1231_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec4519_1231_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_1231_1_62

@[reducible] noncomputable def _root_.ec4519_1313_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1313_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_1313_1_5

@[reducible] noncomputable def _root_.ec4519_1313_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec4519_1313_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_1313_1_58

@[reducible] noncomputable def _root_.ec4519_1690_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_1690_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4519_1690_1_16

@[reducible] noncomputable def _root_.ec4519_1690_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_1690_1_21

@[reducible] noncomputable def _root_.ec4519_1690_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_1690_1_16

@[reducible] noncomputable def _root_.ec4519_1690_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec4519_1690_1_21

@[reducible] noncomputable def _root_.ec4519_1690_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4519_1690_1_21

@[reducible] noncomputable def _root_.ec4519_1690_1_49 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_1690_1_34

@[reducible] noncomputable def _root_.ec4519_1690_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_1690_1_37 ec4519_1690_1_18

@[reducible] noncomputable def _root_.ec4519_1690_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec4519_1690_1_39 ec4519_1690_1_17

@[reducible] noncomputable def _root_.ec4519_1690_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_1690_1_129

@[reducible] noncomputable def _root_.ec4519_1690_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec4519_1690_1_139

@[reducible] noncomputable def _root_.ec4519_1690_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec4519_1690_1_139

@[reducible] noncomputable def _root_.ec4519_1690_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec4519_1690_1_139

@[reducible] noncomputable def _root_.ec4519_1690_1_224 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_1690_1_212

variable {p}

namespace Bin

@[reducible] noncomputable def _root_.ec4519_2161_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2161_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_2161_1_8

@[reducible] noncomputable def _root_.ec4519_2161_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec4519_2161_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_2161_1_62

@[reducible] noncomputable def _root_.ec4519_2720_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2720_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4519_2720_1_12

@[reducible] noncomputable def _root_.ec4519_2720_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_2720_1_12

@[reducible] noncomputable def _root_.ec4519_2720_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_2720_1_62

@[reducible] noncomputable def _root_.ec4519_2720_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_2720_1_79

@[reducible] noncomputable def _root_.ec4519_2930_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_2930_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_2930_1_8

@[reducible] noncomputable def _root_.ec4519_2930_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec4519_2930_1_60 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_2930_1_56

end Bin

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

/-! ## Packet certificates -/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {q m n C : ℕ} {p : Params q}
variable {E : Type} {V : View Plane E}

namespace Extract

@[reducible] noncomputable def _root_.ec4519_4562_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4562_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_4562_1_7

@[reducible] noncomputable def _root_.ec4519_4562_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec4519_4562_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_4562_1_64

@[reducible] noncomputable def _root_.ec4519_4721_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_9 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_4721_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_4721_1_10

@[reducible] noncomputable def _root_.ec4519_4721_1_52 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def _root_.ec4519_4721_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_4721_1_61

section Projection

open Filter

variable {k : Type} [Field k] {A : SpectralAlgebra k m} {t : CoreTest K A E} {P : Momentum}

@[reducible] noncomputable def _root_.ec4519_5863_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 25) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 100) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def _root_.ec4519_5863_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec4519_5863_1_16

@[reducible] noncomputable def _root_.ec4519_5863_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec4519_5863_1_19

@[reducible] noncomputable def _root_.ec4519_5863_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec4519_5863_1_17

@[reducible] noncomputable def _root_.ec4519_5863_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec4519_5863_1_18

@[reducible] noncomputable def _root_.ec4519_5863_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec4519_5863_1_34

@[reducible] noncomputable def _root_.ec4519_5863_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec4519_5863_1_34

@[reducible] noncomputable def _root_.ec4519_5863_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec4519_5863_1_34

@[reducible] noncomputable def _root_.ec4519_5863_1_62 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec4519_5863_1_34

@[reducible] noncomputable def _root_.ec4519_5863_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4194307) ec4519_5863_1_34

@[reducible] noncomputable def _root_.ec4519_5863_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec4519_5863_1_169

@[reducible] noncomputable def _root_.ec4519_5863_1_235 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec4519_5863_1_231

end Projection

end Extract

open Extract

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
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
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple
open OAI.NumberTheory.Transcendence.Tensor

variable {q M : ℝ} {Ix Iy Iw : ClockSector}

@[reducible] noncomputable def ec57982_3315_1_0 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M

@[reducible] noncomputable def ec57982_3315_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_6 :
    Real → Real :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true q

@[reducible] noncomputable def ec57982_3315_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_9 :
    Real → Real → Real :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3315_1_6 q)

@[reducible] noncomputable def ec57982_3315_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 500) (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_5

@[reducible] noncomputable def ec57982_3315_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec57982_3315_1_2

@[reducible] noncomputable def ec57982_3315_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_3315_1_1

@[reducible] noncomputable def ec57982_3315_1_17 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_14

@[reducible] noncomputable def ec57982_3315_1_18 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (q : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) q (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec57982_3315_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_16

@[reducible] noncomputable def ec57982_3315_1_20 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (q : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) q (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec57982_3315_1_22 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_12 M)

@[reducible] noncomputable def ec57982_3315_1_23 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_14

@[reducible] noncomputable def ec57982_3315_1_24 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_16

@[reducible] noncomputable def ec57982_3315_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57982_3315_1_8

@[reducible] noncomputable def ec57982_3315_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec57982_3315_1_8

@[reducible] noncomputable def ec57982_3315_1_29 :
    Nat :=
  ec57982_3315_1_19 (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_30 :
    Nat :=
  ec57982_3315_1_17 (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_31 :
    Nat :=
  ec57982_3315_1_23 (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_33 :
    Nat :=
  ec57982_3315_1_24 (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_13

@[reducible] noncomputable def ec57982_3315_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 84) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 84) (nat_lit 1) ec57982_3315_1_8 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 84))

@[reducible] noncomputable def ec57982_3315_1_36 :
    Nat :=
  ec57982_3315_1_23 ec57982_3315_1_2

@[reducible] noncomputable def ec57982_3315_1_37 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3315_1_29

@[reducible] noncomputable def ec57982_3315_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_34

@[reducible] noncomputable def ec57982_3315_1_39 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3315_1_31

@[reducible] noncomputable def ec57982_3315_1_40 :
    Nat :=
  Nat.mul (nat_lit 1000) ec57982_3315_1_30

@[reducible] noncomputable def ec57982_3315_1_41 :
    Nat :=
  ec57982_3315_1_24 ec57982_3315_1_1

@[reducible] noncomputable def ec57982_3315_1_42 :
    Nat :=
  Nat.add (nat_lit 0) ec57982_3315_1_33

@[reducible] noncomputable def ec57982_3315_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_38

@[reducible] noncomputable def ec57982_3315_1_49 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999)) ec57982_3315_1_39

@[reducible] noncomputable def ec57982_3315_1_51 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec57982_3315_1_42

@[reducible] noncomputable def ec57982_3315_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_47

@[reducible] noncomputable def ec57982_3315_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_53

@[reducible] noncomputable def ec57982_3315_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_55

@[reducible] noncomputable def ec57982_3315_1_59 :
    Nat :=
  Nat.add ec57982_3315_1_37 ec57982_3315_1_41

@[reducible] noncomputable def ec57982_3315_1_60 :
    Nat :=
  Nat.add ec57982_3315_1_40 ec57982_3315_1_36

@[reducible] noncomputable def ec57982_3315_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_57

@[reducible] noncomputable def ec57982_3315_1_65 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_56 M)

@[reducible] noncomputable def ec57982_3315_1_66 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_58 M)

@[reducible] noncomputable def ec57982_3315_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec57982_3315_1_61

@[reducible] noncomputable def ec57982_3315_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_63

@[reducible] noncomputable def ec57982_3315_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_68

@[reducible] noncomputable def ec57982_3315_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_69

@[reducible] noncomputable def ec57982_3315_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_70

@[reducible] noncomputable def ec57982_3315_1_76 :
    Real → Real :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_74 q)

@[reducible] noncomputable def ec57982_3315_1_77 :
    Real → Real :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_73 q)

@[reducible] noncomputable def ec57982_3315_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_75

@[reducible] noncomputable def ec57982_3315_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_79

@[reducible] noncomputable def ec57982_3315_1_83 :
    Real → Real :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_80 q)

@[reducible] noncomputable def ec57982_3315_1_84 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_82

@[reducible] noncomputable def ec57982_3315_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_84

@[reducible] noncomputable def ec57982_3315_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 84) ec57982_3315_1_86

@[reducible] noncomputable def ec57982_3315_1_89 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec57982_3315_1_1) :=
  fun (q : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec57982_3315_1_1 (ec57982_3315_1_74 q) (ec57982_3315_1_20 q)

@[reducible] noncomputable def ec57982_3315_1_90 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec57982_3315_1_2) :=
  fun (q : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec57982_3315_1_2 (ec57982_3315_1_73 q) (ec57982_3315_1_18 q)

@[reducible] noncomputable def ec57982_3315_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec57982_3315_1_87

@[reducible] noncomputable def ec57982_3315_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec57982_3315_1_87

@[reducible] noncomputable def ec57982_3315_1_93 :
    Nat :=
  ec57982_3315_1_92 (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_94 :
    Nat :=
  ec57982_3315_1_91 (nat_lit 1)

@[reducible] noncomputable def ec57982_3315_1_96 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_5

@[reducible] noncomputable def ec57982_3315_1_97 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3315_1_93

@[reducible] noncomputable def ec57982_3315_1_98 :
    Nat :=
  Nat.mul (nat_lit 3) ec57982_3315_1_94

@[reducible] noncomputable def ec57982_3315_1_99 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_5

@[reducible] noncomputable def ec57982_3315_1_102 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_13

@[reducible] noncomputable def ec57982_3315_1_103 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_13

@[reducible] noncomputable def ec57982_3315_1_106 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec57982_3315_1_16 (ec57982_3315_1_89 q)

@[reducible] noncomputable def ec57982_3315_1_110 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec57982_3315_1_14 (ec57982_3315_1_90 q)

@[reducible] noncomputable def ec57982_3315_1_111 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_34

@[reducible] noncomputable def ec57982_3315_1_112 :
    Real → Real :=
  fun (q : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3315_1_101 q)

@[reducible] noncomputable def ec57982_3315_1_113 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_34

@[reducible] noncomputable def ec57982_3315_1_115 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_38

@[reducible] noncomputable def ec57982_3315_1_116 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_38

@[reducible] noncomputable def ec57982_3315_1_117 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_47

@[reducible] noncomputable def ec57982_3315_1_118 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_47

@[reducible] noncomputable def ec57982_3315_1_119 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_53

@[reducible] noncomputable def ec57982_3315_1_120 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_53

@[reducible] noncomputable def ec57982_3315_1_121 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_55

@[reducible] noncomputable def ec57982_3315_1_122 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_55

@[reducible] noncomputable def ec57982_3315_1_123 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_57

@[reducible] noncomputable def ec57982_3315_1_124 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_57

@[reducible] noncomputable def ec57982_3315_1_126 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_63

@[reducible] noncomputable def ec57982_3315_1_127 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_63

@[reducible] noncomputable def ec57982_3315_1_128 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_68

@[reducible] noncomputable def ec57982_3315_1_129 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_68

@[reducible] noncomputable def ec57982_3315_1_131 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_69

@[reducible] noncomputable def ec57982_3315_1_132 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_69

@[reducible] noncomputable def ec57982_3315_1_134 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_70

@[reducible] noncomputable def ec57982_3315_1_135 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_70

@[reducible] noncomputable def ec57982_3315_1_136 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_75

@[reducible] noncomputable def ec57982_3315_1_137 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_75

@[reducible] noncomputable def ec57982_3315_1_138 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_79

@[reducible] noncomputable def ec57982_3315_1_139 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_79

@[reducible] noncomputable def ec57982_3315_1_140 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_82

@[reducible] noncomputable def ec57982_3315_1_141 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_82

@[reducible] noncomputable def ec57982_3315_1_142 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_84

@[reducible] noncomputable def ec57982_3315_1_143 :
    Nat :=
  Nat.mul (nat_lit 2) ec57982_3315_1_141

@[reducible] noncomputable def ec57982_3315_1_144 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_84

@[reducible] noncomputable def ec57982_3315_1_145 :
    Nat :=
  ec57982_3315_1_91 ec57982_3315_1_86

@[reducible] noncomputable def ec57982_3315_1_146 :
    Nat :=
  ec57982_3315_1_92 ec57982_3315_1_86

@[reducible] noncomputable def ec57982_3315_1_148 :
    Nat :=
  Nat.add ec57982_3315_1_113 ec57982_3315_1_118

@[reducible] noncomputable def ec57982_3315_1_149 :
    Nat :=
  Nat.add ec57982_3315_1_115 ec57982_3315_1_117

@[reducible] noncomputable def ec57982_3315_1_150 :
    Nat :=
  Nat.add ec57982_3315_1_97 ec57982_3315_1_126

@[reducible] noncomputable def ec57982_3315_1_151 :
    Nat :=
  Nat.add ec57982_3315_1_98 ec57982_3315_1_127

@[reducible] noncomputable def ec57982_3315_1_152 :
    Nat :=
  Nat.add ec57982_3315_1_99 ec57982_3315_1_134

@[reducible] noncomputable def ec57982_3315_1_153 :
    Nat :=
  Nat.add ec57982_3315_1_120 ec57982_3315_1_124

@[reducible] noncomputable def ec57982_3315_1_154 :
    Nat :=
  Nat.add ec57982_3315_1_129 ec57982_3315_1_119

@[reducible] noncomputable def ec57982_3315_1_156 :
    Nat :=
  Nat.add ec57982_3315_1_138 ec57982_3315_1_111

@[reducible] noncomputable def ec57982_3315_1_157 :
    Nat :=
  Nat.add ec57982_3315_1_136 ec57982_3315_1_116

@[reducible] noncomputable def ec57982_3315_1_158 :
    Nat :=
  Nat.add ec57982_3315_1_146 ec57982_3315_1_93

@[reducible] noncomputable def ec57982_3315_1_159 :
    Nat :=
  Nat.add ec57982_3315_1_102 ec57982_3315_1_140

@[reducible] noncomputable def ec57982_3315_1_161 :
    Nat :=
  Nat.add ec57982_3315_1_132 ec57982_3315_1_135

@[reducible] noncomputable def ec57982_3315_1_164 :
    Nat :=
  Nat.add ec57982_3315_1_145 ec57982_3315_1_121

@[reducible] noncomputable def ec57982_3315_1_165 :
    Nat :=
  Nat.add ec57982_3315_1_143 ec57982_3315_1_131

@[reducible] noncomputable def ec57982_3315_1_166 :
    Nat :=
  Nat.add ec57982_3315_1_140 ec57982_3315_1_139

@[reducible] noncomputable def ec57982_3315_1_167 :
    Nat :=
  Nat.add ec57982_3315_1_142 ec57982_3315_1_137

@[reducible] noncomputable def ec57982_3315_1_168 :
    Nat :=
  Nat.add ec57982_3315_1_149 ec57982_3315_1_96

@[reducible] noncomputable def ec57982_3315_1_170 :
    Nat :=
  Nat.add ec57982_3315_1_151 ec57982_3315_1_122

@[reducible] noncomputable def ec57982_3315_1_171 :
    Nat :=
  Nat.add ec57982_3315_1_123 ec57982_3315_1_150

@[reducible] noncomputable def ec57982_3315_1_172 :
    Nat :=
  Nat.add ec57982_3315_1_164 ec57982_3315_1_103

@[reducible] noncomputable def ec57982_3315_1_173 :
    Nat :=
  Nat.add ec57982_3315_1_144 ec57982_3315_1_158

@[reducible] noncomputable def ec57982_3315_1_174 :
    Nat :=
  Nat.add ec57982_3315_1_161 ec57982_3315_1_128

@[reducible] noncomputable def ec57982_3315_1_176 :
    Nat :=
  Nat.add ec57982_3315_1_148 ec57982_3315_1_156

@[reducible] noncomputable def ec57982_3315_1_178 :
    Nat :=
  Nat.add ec57982_3315_1_152 ec57982_3315_1_168

@[reducible] noncomputable def ec57982_3315_1_179 :
    Nat :=
  Nat.add ec57982_3315_1_157 ec57982_3315_1_166

@[reducible] noncomputable def ec57982_3315_1_181 :
    Nat :=
  Nat.add ec57982_3315_1_153 ec57982_3315_1_170

@[reducible] noncomputable def ec57982_3315_1_182 :
    Nat :=
  Nat.add ec57982_3315_1_171 ec57982_3315_1_159

@[reducible] noncomputable def ec57982_3315_1_183 :
    Nat :=
  Nat.add ec57982_3315_1_165 ec57982_3315_1_167

@[reducible] noncomputable def ec57982_3315_1_185 :
    Nat :=
  Nat.add ec57982_3315_1_154 ec57982_3315_1_174

@[reducible] noncomputable def ec57982_3315_1_188 :
    Nat :=
  Nat.add ec57982_3315_1_173 ec57982_3315_1_172

@[reducible] noncomputable def ec57982_3315_1_191 :
    Nat :=
  Nat.add ec57982_3315_1_176 ec57982_3315_1_179

@[reducible] noncomputable def ec57982_3315_1_194 :
    Nat :=
  Nat.add ec57982_3315_1_183 ec57982_3315_1_181

@[reducible] noncomputable def ec57982_3315_1_195 :
    Nat :=
  Nat.add ec57982_3315_1_178 ec57982_3315_1_185

@[reducible] noncomputable def ec57982_3315_1_198 :
    Nat :=
  Nat.add ec57982_3315_1_182 ec57982_3315_1_188

@[reducible] noncomputable def ec57982_3315_1_214 :
    Nat :=
  Nat.add ec57982_3315_1_191 ec57982_3315_1_194

@[reducible] noncomputable def ec57982_3315_1_215 :
    Nat :=
  Nat.add ec57982_3315_1_198 ec57982_3315_1_195

@[reducible] noncomputable def ec57982_3632_1_9 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true M

@[reducible] noncomputable def ec57982_3632_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec57982_3632_1_31 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec57982_3632_1_9 M)

@[reducible] noncomputable def ec57982_3632_1_39 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec57982_3632_1_9 M)

@[reducible] noncomputable def ec57982_3632_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec57982_3632_1_28

@[reducible] noncomputable def ec57982_3632_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57982_3632_1_28

@[reducible] noncomputable def ec57982_3632_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec57982_3632_1_26

@[reducible] noncomputable def ec57982_3632_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_3632_1_48 ec57982_3632_1_25

@[reducible] noncomputable def ec57982_3632_1_190 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_174 M)

@[reducible] noncomputable def ec57982_3632_1_191 :
    Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_3632_1_173 M)

@[reducible] noncomputable def ec57982_3632_1_192 :
    Real → Real → Real :=
  fun (M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_3632_1_190 M)

@[reducible] noncomputable def ec57982_3632_1_194 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec57982_3632_1_185

@[reducible] noncomputable def ec57982_3632_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec57982_3632_1_187

@[reducible] noncomputable def ec57982_3632_1_208 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec57982_3632_1_199

@[reducible] noncomputable def ec57982_3632_1_210 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec57982_3632_1_199

end OAI.NumberTheory.ExtendedRiemannHypothesis.ClockTriple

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

@[reducible] noncomputable def ec57982_10032_1_7 :
    Real → Real :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) threshold

@[reducible] noncomputable def ec57982_10032_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec57982_10032_1_83 :
    (predicate : Nat → Prop) → @Filter.Eventually Nat predicate ec57982_10032_1_55 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.mk Nat ec57982_10032_1_55

@[reducible] noncomputable def ec57982_10032_1_84 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.merge Nat ec57982_10032_1_55

theorem ec57982_10032_1_87 :
    @Filter.Tendsto Nat Nat (fun (x : Nat) ↦ x) ec57982_10032_1_55 ec57982_10032_1_55 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.idTendsto Nat ec57982_10032_1_55

@[reducible] noncomputable def ec57982_10032_1_132 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event.empty Nat ec57982_10032_1_55

@[reducible] noncomputable def ec57982_10032_1_141 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec57982_10032_1_73

@[reducible] noncomputable def ec57982_10032_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec57982_10032_1_73

@[reducible] noncomputable def ec57982_10032_1_143 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_78 C)

@[reducible] noncomputable def ec57982_10032_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3200) ec57982_10032_1_76

@[reducible] noncomputable def ec57982_10032_1_152 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec57982_10032_1_78 C)

@[reducible] noncomputable def ec57982_10032_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec57982_10032_1_72

@[reducible] noncomputable def ec57982_10032_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec57982_10032_1_75

@[reducible] noncomputable def ec57982_10032_1_159 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec57982_10032_1_72

@[reducible] noncomputable def ec57982_10032_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec57982_10032_1_73

@[reducible] noncomputable def ec57982_10032_1_163 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec57982_10032_1_75

@[reducible] noncomputable def ec57982_10032_1_224 :
    Nat → Real → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_143 C)

@[reducible] noncomputable def ec57982_10032_1_243 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048577) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_244 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2097152) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_247 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_251 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 163) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_254 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_255 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 540427832052940800) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_256 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_257 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) (ec57982_10032_1_143 C)

@[reducible] noncomputable def ec57982_10032_1_258 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 94446609070457407668224) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_260 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9609216) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_264 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1173) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_270 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 88) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_274 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_275 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_279 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 900713053421568000) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_282 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_283 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1441140885474508800) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_284 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_287 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9007130534215680) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_288 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_289 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_290 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 137437904896) ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_306 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec57982_10032_1_288

@[reducible] noncomputable def ec57982_10032_1_412 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 → @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  ec57982_10032_1_84 ec57982_10032_1_132

@[reducible] noncomputable def ec57982_10032_1_505 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_10032_1_159 ec57982_10032_1_76

@[reducible] noncomputable def ec57982_10032_1_575 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_78 C) ec57982_10032_1_291

@[reducible] noncomputable def ec57982_10032_1_663 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope (ec57982_10032_1_257 C) ec57982_10032_1_163

@[reducible] noncomputable def ec57982_10032_1_672 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  ec57982_10032_1_412 ec57982_10032_1_132

@[reducible] noncomputable def ec57982_10032_1_730 :
    Nat → Real :=
  fun (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec57982_10032_1_690 C)

@[reducible] noncomputable def ec57982_10032_1_788 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Asym.costOf (nat_lit 1048576) ec57982_10032_1_756

@[reducible] noncomputable def ec57982_10032_1_802 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec57982_10032_1_756

@[reducible] noncomputable def ec57982_10032_1_804 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec57982_10032_1_756

@[reducible] noncomputable def ec57982_10032_1_812 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec57982_10032_1_802

@[reducible] noncomputable def ec57982_10032_1_820 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec57982_10032_1_802

@[reducible] noncomputable def ec57982_10032_1_828 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec57982_10032_1_802

@[reducible] noncomputable def ec57982_10032_1_830 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) ec57982_10032_1_802

@[reducible] noncomputable def ec57982_10032_1_835 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec57982_10032_1_802

@[reducible] noncomputable def ec57982_10032_1_838 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec57982_10032_1_802

@[reducible] noncomputable def ec57982_10032_1_842 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) ec57982_10032_1_802

@[reducible] noncomputable def ec57982_10032_1_847 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9) ec57982_10032_1_802

@[reducible] noncomputable def ec57982_10032_1_859 :
    Nat → Real :=
  fun (C : Nat) ↦ ec57982_10032_1_306 (ec57982_10032_1_663 C)

@[reducible] noncomputable def ec57982_10032_1_884 :
    Real → Real :=
  fun (threshold : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.envelope ec57982_10032_1_788 (ec57982_10032_1_7 threshold)

@[reducible] noncomputable def ec57982_10032_1_1012 :
    Real :=
  ec57982_10032_1_306 ec57982_10032_1_788

@[reducible] noncomputable def ec57982_10032_1_1052 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec57982_10032_1_274 ec57982_10032_1_812

@[reducible] noncomputable def ec57982_10032_1_1109 :
    Real → Real :=
  fun (threshold : Real) ↦ ec57982_10032_1_306 (ec57982_10032_1_884 threshold)

@[reducible] noncomputable def ec57982_10032_1_1137 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  ec57982_10032_1_84 ec57982_10032_1_672 ec57982_10032_1_672

@[reducible] noncomputable def ec57982_10032_1_1562 :
    @OAI.NumberTheory.Transcendence.Shared.GenericPoint.Internal.Event Nat ec57982_10032_1_55 :=
  ec57982_10032_1_84 ec57982_10032_1_1137 ec57982_10032_1_1137

@[reducible] noncomputable def ec57982_10032_1_1892 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_57 m)

@[reducible] noncomputable def ec57982_10032_1_1893 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_57 m)

@[reducible] noncomputable def ec57982_10032_1_1903 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1892 m)

@[reducible] noncomputable def ec57982_10032_1_1908 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1881 m)

@[reducible] noncomputable def ec57982_10032_1_1910 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1893 m)

@[reducible] noncomputable def ec57982_10032_1_1912 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_180 (ec57982_10032_1_1893 m)

@[reducible] noncomputable def ec57982_10032_1_1916 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 88) (ec57982_10032_1_1893 m)

@[reducible] noncomputable def ec57982_10032_1_1918 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1893 m)

@[reducible] noncomputable def ec57982_10032_1_1920 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_1903 m ec57982_10032_1_282

@[reducible] noncomputable def ec57982_10032_1_1921 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_1912 m ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_1923 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_1910 m ec57982_10032_1_282

@[reducible] noncomputable def ec57982_10032_1_1924 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_483 C (ec57982_10032_1_1893 m)

@[reducible] noncomputable def ec57982_10032_1_1929 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1891 m)

@[reducible] noncomputable def ec57982_10032_1_1931 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1889 C m)

@[reducible] noncomputable def ec57982_10032_1_1935 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1889 C m)

@[reducible] noncomputable def ec57982_10032_1_1936 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1892 m)

@[reducible] noncomputable def ec57982_10032_1_1939 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec57982_10032_1_1893 m)

@[reducible] noncomputable def ec57982_10032_1_1940 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 512) (ec57982_10032_1_1893 m)

@[reducible] noncomputable def ec57982_10032_1_1941 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1891 m)

@[reducible] noncomputable def ec57982_10032_1_1942 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec57982_10032_1_1892 m)

@[reducible] noncomputable def ec57982_10032_1_1943 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_483 C (ec57982_10032_1_1892 m)

@[reducible] noncomputable def ec57982_10032_1_1956 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1918 m)

@[reducible] noncomputable def ec57982_10032_1_1957 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_483 C (ec57982_10032_1_1908 m)

@[reducible] noncomputable def ec57982_10032_1_1959 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec57982_10032_1_1901 C m)

@[reducible] noncomputable def ec57982_10032_1_1961 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1912 m (ec57982_10032_1_708 C)

@[reducible] noncomputable def ec57982_10032_1_1964 :
    Nat → Nat → Real → Prop :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec57982_10032_1_1915 C m)

@[reducible] noncomputable def ec57982_10032_1_1970 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1911 m)

@[reducible] noncomputable def ec57982_10032_1_1973 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_825 C (ec57982_10032_1_1908 m)

@[reducible] noncomputable def ec57982_10032_1_1974 :
    Nat → Real → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_180 (ec57982_10032_1_1918 m)

@[reducible] noncomputable def ec57982_10032_1_1975 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1901 C m)

@[reducible] noncomputable def ec57982_10032_1_1986 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec57982_10032_1_1924 C m)

@[reducible] noncomputable def ec57982_10032_1_1987 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec57982_10032_1_1918 m)

@[reducible] noncomputable def ec57982_10032_1_1988 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec57982_10032_1_1918 m)

@[reducible] noncomputable def ec57982_10032_1_1989 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_1974 m ec57982_10032_1_151

@[reducible] noncomputable def ec57982_10032_1_1990 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 163) (ec57982_10032_1_1918 m)

@[reducible] noncomputable def ec57982_10032_1_1992 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_1956 m ec57982_10032_1_847

@[reducible] noncomputable def ec57982_10032_1_1993 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1915 C m)

@[reducible] noncomputable def ec57982_10032_1_1995 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_1974 m ec57982_10032_1_291

@[reducible] noncomputable def ec57982_10032_1_1998 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1932 m)

@[reducible] noncomputable def ec57982_10032_1_2000 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1924 C m)

@[reducible] noncomputable def ec57982_10032_1_2001 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_224 C (ec57982_10032_1_1918 m)

@[reducible] noncomputable def ec57982_10032_1_2004 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1918 m)

@[reducible] noncomputable def ec57982_10032_1_2005 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec57982_10032_1_1936 m)

@[reducible] noncomputable def ec57982_10032_1_2006 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1936 m)

@[reducible] noncomputable def ec57982_10032_1_2010 :
    Nat → Real :=
  fun (m : Nat) ↦ ec57982_10032_1_1956 m ec57982_10032_1_282

@[reducible] noncomputable def ec57982_10032_1_2012 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1936 m) ec57982_10032_1_282

@[reducible] noncomputable def ec57982_10032_1_2019 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_1955 C m)

@[reducible] noncomputable def ec57982_10032_1_2020 :
    Nat → Nat → Real → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_2000 C m)

@[reducible] noncomputable def ec57982_10032_1_2022 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1974 m (ec57982_10032_1_989 C)

@[reducible] noncomputable def ec57982_10032_1_2024 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 15) (ec57982_10032_1_1973 C m)

@[reducible] noncomputable def ec57982_10032_1_2025 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1974 m (ec57982_10032_1_708 C)

@[reducible] noncomputable def ec57982_10032_1_2026 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1955 C m)

@[reducible] noncomputable def ec57982_10032_1_2028 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_1957 C m)

@[reducible] noncomputable def ec57982_10032_1_2032 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1975 C m) ec57982_10032_1_820

@[reducible] noncomputable def ec57982_10032_1_2035 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec57982_10032_1_2004 m)

@[reducible] noncomputable def ec57982_10032_1_2038 :
    Nat → Real :=
  fun (m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec57982_10032_1_2006 m)

@[reducible] noncomputable def ec57982_10032_1_2041 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1910 m (ec57982_10032_1_1931 C m)

@[reducible] noncomputable def ec57982_10032_1_2042 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1903 m (ec57982_10032_1_1935 C m)

@[reducible] noncomputable def ec57982_10032_1_2044 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec57982_10032_1_2026 C m)

@[reducible] noncomputable def ec57982_10032_1_2047 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec57982_10032_1_2019 C m)

@[reducible] noncomputable def ec57982_10032_1_2049 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2018 C m)

@[reducible] noncomputable def ec57982_10032_1_2052 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2018 C m)

@[reducible] noncomputable def ec57982_10032_1_2148 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2099 C m)

@[reducible] noncomputable def ec57982_10032_1_2151 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2099 C m)

@[reducible] noncomputable def ec57982_10032_1_2161 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1957 C m) (ec57982_10032_1_1995 m)

@[reducible] noncomputable def ec57982_10032_1_2168 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_2099 C m) ec57982_10032_1_282

@[reducible] noncomputable def ec57982_10032_1_2182 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2128 C m)

@[reducible] noncomputable def ec57982_10032_1_2185 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2167 C m)

@[reducible] noncomputable def ec57982_10032_1_2189 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2148 C m)

@[reducible] noncomputable def ec57982_10032_1_2196 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1929 m) (ec57982_10032_1_2049 C m)

@[reducible] noncomputable def ec57982_10032_1_2199 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec57982_10032_1_2151 C m)

@[reducible] noncomputable def ec57982_10032_1_2204 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1941 m) (ec57982_10032_1_2052 C m)

@[reducible] noncomputable def ec57982_10032_1_2206 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32768) (ec57982_10032_1_2173 C m)

@[reducible] noncomputable def ec57982_10032_1_2212 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2173 C m)

@[reducible] noncomputable def ec57982_10032_1_2216 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec57982_10032_1_2189 C m)

@[reducible] noncomputable def ec57982_10032_1_2222 :
    Nat → Nat → Real → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_2212 C m)

@[reducible] noncomputable def ec57982_10032_1_2225 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2198 C m)

@[reducible] noncomputable def ec57982_10032_1_2239 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec57982_10032_1_2217 C m)

@[reducible] noncomputable def ec57982_10032_1_2268 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec57982_10032_1_1901 C m) (ec57982_10032_1_2198 C m)

@[reducible] noncomputable def ec57982_10032_1_2293 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec57982_10032_1_2267 C m)

@[reducible] noncomputable def ec57982_10032_1_2924 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2019 C m

@[reducible] noncomputable def ec57982_10032_1_2933 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1935 C m

@[reducible] noncomputable def ec57982_10032_1_2937 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1943 C m

@[reducible] noncomputable def ec57982_10032_1_2944 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2049 C m

@[reducible] noncomputable def ec57982_10032_1_2954 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2199 C m

@[reducible] noncomputable def ec57982_10032_1_2962 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2151 C m

@[reducible] noncomputable def ec57982_10032_1_2998 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2049 C m

@[reducible] noncomputable def ec57982_10032_1_3006 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2151 C m

@[reducible] noncomputable def ec57982_10032_1_3066 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2001 C m

@[reducible] noncomputable def ec57982_10032_1_3067 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2028 C m

@[reducible] noncomputable def ec57982_10032_1_3079 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1957 C m

@[reducible] noncomputable def ec57982_10032_1_3093 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2052 C m

@[reducible] noncomputable def ec57982_10032_1_3094 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1975 C m

@[reducible] noncomputable def ec57982_10032_1_3100 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2000 C m

@[reducible] noncomputable def ec57982_10032_1_3102 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2148 C m

@[reducible] noncomputable def ec57982_10032_1_3109 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2026 C m

@[reducible] noncomputable def ec57982_10032_1_3112 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1924 C m

@[reducible] noncomputable def ec57982_10032_1_3132 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2049 C m

@[reducible] noncomputable def ec57982_10032_1_3134 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2239 C m

@[reducible] noncomputable def ec57982_10032_1_3135 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1935 C m

@[reducible] noncomputable def ec57982_10032_1_3138 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2019 C m

@[reducible] noncomputable def ec57982_10032_1_3139 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2151 C m

@[reducible] noncomputable def ec57982_10032_1_3147 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2204 C m

@[reducible] noncomputable def ec57982_10032_1_3160 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1961 C m

@[reducible] noncomputable def ec57982_10032_1_3167 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2216 C m

@[reducible] noncomputable def ec57982_10032_1_3171 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1993 C m

@[reducible] noncomputable def ec57982_10032_1_3172 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2189 C m

@[reducible] noncomputable def ec57982_10032_1_3175 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2052 C m

@[reducible] noncomputable def ec57982_10032_1_3182 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1931 C m

@[reducible] noncomputable def ec57982_10032_1_3187 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1986 C m

@[reducible] noncomputable def ec57982_10032_1_3189 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2041 C m

@[reducible] noncomputable def ec57982_10032_1_3191 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2148 C m

@[reducible] noncomputable def ec57982_10032_1_3196 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1973 C m

@[reducible] noncomputable def ec57982_10032_1_3205 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1924 C m

@[reducible] noncomputable def ec57982_10032_1_3223 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2212 C m

@[reducible] noncomputable def ec57982_10032_1_3243 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_1957 C m

@[reducible] noncomputable def ec57982_10032_1_3261 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2000 C m

@[reducible] noncomputable def ec57982_10032_1_3263 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2024 C m

@[reducible] noncomputable def ec57982_10032_1_3267 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2206 C m

@[reducible] noncomputable def ec57982_10032_1_3270 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2026 C m

@[reducible] noncomputable def ec57982_10032_1_3272 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2293 C m

@[reducible] noncomputable def ec57982_10032_1_3275 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_2044 C m

@[reducible] noncomputable def ec57982_10032_1_3292 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3172 C m

@[reducible] noncomputable def ec57982_10032_1_3298 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3160 C m

@[reducible] noncomputable def ec57982_10032_1_3310 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3275 C m

@[reducible] noncomputable def ec57982_10032_1_3311 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3270 C m

@[reducible] noncomputable def ec57982_10032_1_3328 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3187 C m

@[reducible] noncomputable def ec57982_10032_1_3336 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3261 C m

@[reducible] noncomputable def ec57982_10032_1_3339 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3205 C m

@[reducible] noncomputable def ec57982_10032_1_3343 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3182 C m

@[reducible] noncomputable def ec57982_10032_1_3345 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3175 C m

@[reducible] noncomputable def ec57982_10032_1_3347 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3263 C m

@[reducible] noncomputable def ec57982_10032_1_3351 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3196 C m

@[reducible] noncomputable def ec57982_10032_1_3370 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3223 C m

@[reducible] noncomputable def ec57982_10032_1_3374 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3189 C m

@[reducible] noncomputable def ec57982_10032_1_3378 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3147 C m

@[reducible] noncomputable def ec57982_10032_1_3381 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3191 C m

@[reducible] noncomputable def ec57982_10032_1_3384 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3243 C m

@[reducible] noncomputable def ec57982_10032_1_3385 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3272 C m

@[reducible] noncomputable def ec57982_10032_1_3399 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3171 C m

@[reducible] noncomputable def ec57982_10032_1_3427 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3223 C m

@[reducible] noncomputable def ec57982_10032_1_3436 :
    Nat → Nat → Real :=
  fun (C m : Nat) ↦ ec57982_10032_1_3172 C m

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

@[reducible] noncomputable def ec95076_9675_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec95076_9675_1_45

@[reducible] noncomputable def ec95076_9675_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 19125) ec95076_9675_1_45

@[reducible] noncomputable def ec95076_9675_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec95076_9675_1_45

@[reducible] noncomputable def ec95076_9675_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6375) ec95076_9675_1_45

@[reducible] noncomputable def ec95076_9675_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_9675_1_77

@[reducible] noncomputable def ec95076_9675_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_9675_1_68

@[reducible] noncomputable def ec95076_10076_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec95076_10076_1_55

@[reducible] noncomputable def ec95076_10076_1_98 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec95076_10076_1_55

@[reducible] noncomputable def ec95076_10076_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec95076_10076_1_55

@[reducible] noncomputable def ec95076_10076_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9007199254740992) ec95076_10076_1_55

@[reducible] noncomputable def ec95076_10076_1_105 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 166153499473114484112975882535043071) ec95076_10076_1_55

@[reducible] noncomputable def ec95076_10076_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_10076_1_102

@[reducible] noncomputable def ec95076_12065_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 692224) ec95076_12065_1_61

@[reducible] noncomputable def ec95076_12065_1_102 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec95076_12065_1_61

@[reducible] noncomputable def ec95076_12065_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec95076_12065_1_61

@[reducible] noncomputable def ec95076_12065_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9007199254740992) ec95076_12065_1_61

@[reducible] noncomputable def ec95076_12065_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec95076_12065_1_61

@[reducible] noncomputable def ec95076_12065_1_126 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec95076_12065_1_61

@[reducible] noncomputable def ec95076_12065_1_128 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 166153499473114484112975882535043071) ec95076_12065_1_61

@[reducible] noncomputable def ec95076_12065_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_12065_1_102

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Zones
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# More estimates on tangent zones

In particular:
* Momenta within zones satisfy the fraction tolerance.
* Even the weaker pin error bound ensures a summand is in its wider strip.
* At contact points in the target, the precision margin covers the boost.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} {p : Params q} (l : Tangent p p.psi)

variable {l} {i j : ℕ} {P Q : Plane}

@[reducible] noncomputable def ec64359_1088_1_255 :
    Nat → Nat → Real :=
  fun (q i : Nat) ↦ ec64359_1088_1_88 q i

@[reducible] noncomputable def ec64359_4088_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec64359_4088_1_109

@[reducible] noncomputable def ec64359_4088_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec64359_4088_1_109

@[reducible] noncomputable def ec64359_4088_1_153 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6379) ec64359_4088_1_109

@[reducible] noncomputable def ec64359_4088_1_154 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 425) ec64359_4088_1_109

@[reducible] noncomputable def ec64359_4088_1_161 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6375) ec64359_4088_1_109

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Boost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Frobenius and the boost

The exponent in the power computation is a power of q, so *before*
passing to the quotient we have an exact identity: the power of a
representative plus that of the remainder recovers the genuine
signal. (No Frobenius fixed-point property on general
formal vectors is needed.) We check depth after this rewrite on the
contact set of the tangent, then take the finite maximum.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ}
  {p : Params q}
  {l : Tangent p p.psi}
  {E : Type}
  {n : ℕ}
  {V : View Plane E}

variable {o u a : Sig n E (ZMod q)}

@[reducible] noncomputable def ec90730_1983_1_5 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 625) (nat_lit 1)

@[reducible] noncomputable def ec90730_1983_1_6 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec90730_1983_1_7 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)

@[reducible] noncomputable def ec90730_1983_1_8 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec90730_1983_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec90730_1983_1_8

@[reducible] noncomputable def ec90730_1983_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec90730_1983_1_16

@[reducible] noncomputable def ec90730_1983_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec90730_1983_1_13 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec90730_1983_1_63 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec90730_1983_1_59

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.SpectralBooks_FlatPatch
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Passing from interior tangent prices to the price of a Euclidean patch

At a positive dilation, the marginal bound at each occupied site involves its
normal cone. These cones partition the Gaussian directions up to null sets.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology RealInnerProductSpace Classical

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def marginal (S : Finset E) (v : E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ u in normalConeAtZero (centeredSites S v),
    max ⟪u, v⟫ 0 ∂stdGaussian E

end

end

end SpectralBooks
end LinearAlgebra
end OAI
end

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Gauge_Basic
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
/-!
# Basic gauge calculus
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith.Gauge

open Real
open Module (Basis finrank)
open scoped Classical TensorProduct

variable {P K : Type*} [Field K] [System P K]
variable {V W : Type*} [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
variable {ι : Type*}

/-! ## Archimedean losses -/

/-! ## Light functions -/

export Laws (light_arch light_log mean_mono mean_arch mean_mul mean_add product_formula)

/-! ## Local seminorms -/

/-! ## Local gauges -/

/-! ## Global gauges -/

/-! ## Sup and test gauges -/

/-! ## Estimates via a basis -/

end OAI.NumberTheory.Transcendence.Arith.Gauge
end
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_Batcher
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bitonic sorting

Modified port of parts of OAI/Computability/VPVNP/RAMSort*.lean from
OpenAI's November release under Apache License 2.0 (see LICENSE).
Corresponding files identified by section names
(e.g. section Network is from RAMSortNetwork.lean).
Changes include module mode, namespace, and combining files.
We also include an explicit layer API at the end.
-/

section

namespace OAI.NumberTheory.Transcendence.Batcher

/-!
# Batcher's bitonic sorting network

Lemma 10.1 of *VP and VNP differ over every field* sorts records by phases.
A phase on a block of size `2^(b+1)` compares its two halves at stride
`2^b`, then continues the merge in parallel in the two halves. The phase
begins with an ascending left half and a descending right half.
-/

/-!
# Record multiplicities in the bitonic network

Each comparator outputs its two inputs in one of the two orders. Consequently the
list of records in a whole block is permuted by the network, including repeated records.
-/

/-!
# Boolean bitonic sequences

A cyclic block of consecutive ones describes the thresholded input to a
bitonic merge. Comparing opposite positions splits the block into two
shorter blocks, independently of its starting position.
-/

/-!
# Correctness of the bitonic record sort

At any threshold a bitonic block has one cyclic interval of ones. Opposite
comparisons produce a smaller and a larger pulse. Recursing sorts these into
the two halves of the correct output, whose one counts are determined by
truncating the old one count at half the block size. Thresholding then lifts
the Boolean result to any linearly ordered record type.
-/

section Correct

def pulseBlock (b s k : ℕ) : Wires b Bool := fun i ↦ pulse (2 ^ b) s k i

end Correct

/-!
# Routing comparator layers between sites

In Lemma 10.1 of *VP and VNP differ over every field*, every site holds a block of
`2^h = 4H` consecutive positions. A comparator at stride `2^j` pairs positions whose
indices differ in bit `j`. When `j < h` this changes only the offset inside the block.
Otherwise every record in the block goes to the same other site with its offset preserved.
-/

/-!
# Addressed layers of the bitonic sorting network

Lemma 10.1 uses one XOR mask at every site of a layer. The layer definitions
below act on records indexed by natural numbers. Their restrictions to aligned
finite blocks agree with the recursive bitonic network. In particular the
result at each index of a finite array is independent of all records outside it.
-/

/-! ## Explicit-layer API -/

end OAI.NumberTheory.Transcendence.Batcher
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Fermion
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # State labels, fields, channel dimensions and the Pascal inverse

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks

section -- Fermion/FermionFactor

/-!
# Factoring the coefficients of the integral crossing identity

The two orders of the field product factor through different energy cutoffs.
A shared index records the cardinality and doubled energy of the second block,
the multiplier monomial, and the intermediate state. This gives an explicit
cubic polynomial overhead.
-/

noncomputable section
namespace Fermion

open Finset
open scoped BigOperators Classical

def tag {H : ℕ} (j : Label H) : BlockTag H :=
  (⟨j.val.card, Nat.lt_succ_of_le ((card_le_weight j.val).trans (label_weight_le j))⟩,
   ⟨weight j.val, Nat.lt_succ_of_le (label_weight_le j)⟩)

def split (Y : ModeMatrix) (H E : ℕ) (s : ℤ) :
    Factors (Label H) ↥(states (E : ℤ))
      (Channel H (PlusStates H E s)) (Channel H (MinusStates H E s)) where
  plusLeft i α k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      multiplier L k.2.1 * Y i.val (-s-1-L+k.2.1) α.val k.2.2.val else 0
  plusRight j β k :=
    if k.1 = tag j then Y j.val (s-k.2.1) k.2.2.val β.val else 0
  minusLeft i β k :=
    let L := order (weight i.val) k.1.2.val
    if i.val.card = k.1.1.val then
      -multiplier L k.2.1 * (-1)^(i.val.card*k.1.1.val) *
        Y i.val (-s-1-L+k.2.1) k.2.2.val β.val else 0
  minusRight j α k :=
    if k.1 = tag j then Y j.val (s-k.2.1) α.val k.2.2.val else 0

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Energy
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # Asymptotic state counts and dimensions

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/FermionScales

/-! # Logarithmic dimensions of the shifted fermionic crossing

At quadratic cutoffs the state-count asymptotic gives linear logarithmic
dimensions. Rounding the cutoffs and shifting the two intermediate energies
gives the two different square-root rates.
-/

noncomputable section

namespace Fermion

open Filter Real
open scoped Topology

abbrev countCoefficient : ℝ := 2 * √fermionFreeEnergy / log 2

def scaledCutoff (x : ℝ) (n : ℕ) : ℕ :=
  ⌊(2 * x ^ 2 / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋₊

def scaledShift (δ : ℝ) (n : ℕ) : ℤ :=
  ⌊(δ / countCoefficient ^ 2) * (n : ℝ) ^ 2⌋

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
end
end

section
-- module Solutions.OAIQ846ER.Transcendence_Shared_SpectralBooks_Kernel
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-! # The two tails of the Wick kernel

Part of the shifted crossing proof.
-/

section

namespace OAI.NumberTheory.Transcendence.Shared.SpectralBooks


section -- Fermion/WickApproximation

/-! # Stabilization of products of truncated fermionic kernels

The forward expansion is an ordinary polynomial approximation at zero. The
reverse expansion uses the reciprocal polynomial variable with the sign and
degree shift determined by the pole order. Truncated kernels multiply in
these two presentations, and their coefficients stabilize in each degree.
-/

noncomputable section
namespace Fermion
open Filter PowerSeries LaurentPolynomial
open scoped Polynomial PowerSeries BigOperators

def approxPoly (k : ℕ) (c : ℤ) (n : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range n, Polynomial.monomial t (c*forwardKernel k t)

end Fermion

end

end

end OAI.NumberTheory.Transcendence.Shared.SpectralBooks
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

section Fourier

open FourierTransform

def transform (k : ℕ) (y b : ℝ) := ∫ x : ℝ, twist b x * (G k y x:ℂ)

end Fourier

/-! ## Mellin transform -/

open Set

def mellin (k : ℕ) (s : ℂ) (x : ℝ) :=
  (G k 0 x:ℂ) * (Real.sign x:ℂ)^k * (↑|x|:ℂ)^(s-1)

end OAI.NumberTheory.Transcendence.Wave
end
end
end


