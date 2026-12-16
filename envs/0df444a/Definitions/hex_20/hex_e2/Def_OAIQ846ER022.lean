-- Prove2me | Definitions.hex_20.hex_e2.Def_OAIQ846ER022
-- name    : OAIQ846ER022
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:56:41.180645+00:00
-- url     : https://prove2.me/theorems/20e27756-cd1a-5bc2-9654-1c4f1b01eb48
-- title:
--   Definitions bundle OAIQ846ER022 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 3292 declarations of OpenAI's Lean: 3290 definitions and 2 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Bose.payload`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.cons`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.shift`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_162`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_163`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_164`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_166`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_167`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_168`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_169`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_170`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_171`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_175`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_176`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_178`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_195`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_206`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_213`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_215`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2258`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2260`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2266`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2267`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2268`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2270`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2275`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2285`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2288`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_230`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2300`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2301`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2306`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2308`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2309`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_231`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2320`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2323`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2324`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2326`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_2328` and 3250 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: `ExtendedRiemannHypothesis_DigitSum_Estimates`, `ExtendedRiemannHypothesis_Marginal_ThirdRead`, `ExtendedRiemannHypothesis_Pressure_Bose_Gates`, `ExtendedRiemannHypothesis_Pressure_Exchange_Paired`, `ExtendedRiemannHypothesis_Pressure_Exchange_Sides`, `ExtendedRiemannHypothesis_Pressure_Exchange_TagPressure`, `ExtendedRiemannHypothesis_Pressure_Sector_Kernel`, `ExtendedRiemannHypothesis_Price_Descent`, `ExtendedRiemannHypothesis_Price_HeightProfile`, `ExtendedRiemannHypothesis_Read_Baseline`, `ExtendedRiemannHypothesis_Read_FreshCost`, `ExtendedRiemannHypothesis_Reflection_Fan_Binary`, `ExtendedRiemannHypothesis_Reflection_Fan_Compose`, `ExtendedRiemannHypothesis_Reflection_Probes_ComparisonSector`, `ExtendedRiemannHypothesis_Resonance_Geometry_BinGeometry`, `ExtendedRiemannHypothesis_Resonance_Geometry_Fraction`, `ExtendedRiemannHypothesis_Resonance_Geometry_Mirror`, `ExtendedRiemannHypothesis_Resonance_Geometry_Support`, `ExtendedRiemannHypothesis_Resonance_Geometry_Wall`, `ExtendedRiemannHypothesis_Resonance_Propagate_Low`, `ExtendedRiemannHypothesis_Resonance_Propagate_LowBand`, `ExtendedRiemannHypothesis_Resonance_Propagate_Potential`, `ExtendedRiemannHypothesis_Resonance_Secant_Accounting`.
--
--   **Imports.** It imports the bundles `OAIQ846ER005`, `OAIQ846ER006`, `OAIQ846ER007`, `OAIQ846ER008`, `OAIQ846ER009` and `OAIQ846ER012` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER032` and `OAIQ846ER033`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.freshCost_cons_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.freshCost_shift_ge_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.le_freshCost_cons_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3954_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4082_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4083_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.freshCost_cons_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.freshCost_eq_value_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.freshCost_shift_ge_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.ColdPrice.le_freshCost_cons_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.low_polylog_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData.envelope_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.law_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Probes.rulebook_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Build.toolkit_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Retain.pin_of_near_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Retain.toClock_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Wall.sector_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.near_sector_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.priced_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.construct_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.digits_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Pi
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Pointwise.Set.BigOperators
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.MvPolynomial.Rename
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.IsIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Module.Normalize
import Mathlib.Analysis.Normed.Module.TransferInstance
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finsupp.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Gamma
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.PiTopology
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Isometry
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.UrysohnsLemma
import Definitions.hex_3a.hex_dc.Def_OAIQ846ER005
import Definitions.hex_d7.hex_26.Def_OAIQ846ER006
import Definitions.hex_db.hex_5d.Def_OAIQ846ER007
import Definitions.hex_1b.hex_51.Def_OAIQ846ER008
import Definitions.hex_b0.hex_49.Def_OAIQ846ER009
import Definitions.hex_84.hex_53.Def_OAIQ846ER012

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

@[reducible] noncomputable def ec81416_4995_1_94 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_4995_1_50 c)

@[reducible] noncomputable def ec81416_4995_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_134

@[reducible] noncomputable def ec81416_4995_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_120

@[reducible] noncomputable def ec81416_4995_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_4995_1_93

@[reducible] noncomputable def ec81416_4995_1_166 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4995_1_94 c)

@[reducible] noncomputable def ec81416_4995_1_167 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_127

@[reducible] noncomputable def ec81416_4995_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_124

@[reducible] noncomputable def ec81416_4995_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_105

@[reducible] noncomputable def ec81416_4995_1_170 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_4995_1_90

@[reducible] noncomputable def ec81416_4995_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_134

@[reducible] noncomputable def ec81416_4995_1_175 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_104

@[reducible] noncomputable def ec81416_4995_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_147

@[reducible] noncomputable def ec81416_4995_1_178 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_120

@[reducible] noncomputable def ec81416_4995_1_195 :
    Nat :=
  ec81416_4995_1_169 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_206 :
    Nat :=
  ec81416_4995_1_171 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_213 :
    Nat :=
  ec81416_4995_1_162 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_215 :
    Nat :=
  ec81416_4995_1_167 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_230 :
    Nat :=
  ec81416_4995_1_168 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_231 :
    Nat :=
  ec81416_4995_1_175 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_233 :
    Nat :=
  ec81416_4995_1_176 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_234 :
    Nat :=
  ec81416_4995_1_178 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_241 :
    Nat :=
  ec81416_4995_1_163 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_244 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_224

@[reducible] noncomputable def ec81416_4995_1_245 :
    Nat → Real :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_4995_1_174 D)

@[reducible] noncomputable def ec81416_4995_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_207

@[reducible] noncomputable def ec81416_4995_1_251 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_187

@[reducible] noncomputable def ec81416_4995_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_208

@[reducible] noncomputable def ec81416_4995_1_260 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_208

@[reducible] noncomputable def ec81416_4995_1_268 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_198

@[reducible] noncomputable def ec81416_4995_1_271 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_198

@[reducible] noncomputable def ec81416_4995_1_277 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_190

@[reducible] noncomputable def ec81416_4995_1_278 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_224

@[reducible] noncomputable def ec81416_4995_1_279 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_211

@[reducible] noncomputable def ec81416_4995_1_284 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_211

@[reducible] noncomputable def ec81416_4995_1_285 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_4995_1_190

@[reducible] noncomputable def ec81416_4995_1_287 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_207

@[reducible] noncomputable def ec81416_4995_1_290 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_4995_1_187

@[reducible] noncomputable def ec81416_4995_1_305 :
    Nat :=
  ec81416_4995_1_287 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_306 :
    Nat :=
  ec81416_4995_1_279 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_311 :
    Nat :=
  ec81416_4995_1_252 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_315 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_4995_1_215

@[reducible] noncomputable def ec81416_4995_1_316 :
    Nat :=
  Nat.mul (nat_lit 180142490440957957) ec81416_4995_1_231

@[reducible] noncomputable def ec81416_4995_1_318 :
    Nat :=
  ec81416_4995_1_285 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_322 :
    Nat :=
  ec81416_4995_1_169 ec81416_4995_1_12

@[reducible] noncomputable def ec81416_4995_1_323 :
    Nat :=
  ec81416_4995_1_268 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_329 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_4995_1_195

@[reducible] noncomputable def ec81416_4995_1_330 :
    Nat :=
  ec81416_4995_1_244 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_334 :
    Nat :=
  Nat.mul (nat_lit 69) ec81416_4995_1_213

@[reducible] noncomputable def ec81416_4995_1_335 :
    Nat :=
  ec81416_4995_1_278 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_340 :
    Nat :=
  ec81416_4995_1_290 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_341 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_4995_1_241

@[reducible] noncomputable def ec81416_4995_1_342 :
    Nat :=
  ec81416_4995_1_277 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_345 :
    Nat :=
  ec81416_4995_1_171 ec81416_4995_1_70

@[reducible] noncomputable def ec81416_4995_1_351 :
    Nat :=
  ec81416_4995_1_247 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_352 :
    Nat :=
  ec81416_4995_1_163 ec81416_4995_1_20

@[reducible] noncomputable def ec81416_4995_1_355 :
    Nat :=
  ec81416_4995_1_167 ec81416_4995_1_52

@[reducible] noncomputable def ec81416_4995_1_358 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_4995_1_195

@[reducible] noncomputable def ec81416_4995_1_360 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_4995_1_206

@[reducible] noncomputable def ec81416_4995_1_364 :
    Nat :=
  ec81416_4995_1_251 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_367 :
    Nat :=
  Nat.mul (nat_lit 20) ec81416_4995_1_234

@[reducible] noncomputable def ec81416_4995_1_372 :
    Nat :=
  Nat.mul (nat_lit 368934881474191032320) ec81416_4995_1_230

@[reducible] noncomputable def ec81416_4995_1_373 :
    Nat :=
  ec81416_4995_1_271 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_377 :
    Nat :=
  ec81416_4995_1_176 ec81416_4995_1_88

@[reducible] noncomputable def ec81416_4995_1_387 :
    Nat :=
  ec81416_4995_1_260 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_391 :
    Nat :=
  ec81416_4995_1_284 (nat_lit 1)

@[reducible] noncomputable def ec81416_4995_1_409 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_4995_1_351

@[reducible] noncomputable def ec81416_4995_1_414 :
    Nat :=
  ec81416_4995_1_247 ec81416_4995_1_48

@[reducible] noncomputable def ec81416_4995_1_419 :
    Nat :=
  ec81416_4995_1_244 ec81416_4995_1_49

@[reducible] noncomputable def ec81416_4995_1_420 :
    Nat :=
  ec81416_4995_1_268 ec81416_4995_1_58

@[reducible] noncomputable def ec81416_4995_1_425 :
    Nat :=
  ec81416_4995_1_271 ec81416_4995_1_58

@[reducible] noncomputable def ec81416_4995_1_426 :
    Nat :=
  Nat.mul (nat_lit 687189065728) ec81416_4995_1_335

@[reducible] noncomputable def ec81416_4995_1_427 :
    Nat :=
  Nat.mul (nat_lit 2748756262912) ec81416_4995_1_364

@[reducible] noncomputable def ec81416_4995_1_430 :
    Nat :=
  ec81416_4995_1_251 ec81416_4995_1_65

@[reducible] noncomputable def ec81416_4995_1_440 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_4995_1_377

@[reducible] noncomputable def ec81416_4995_1_442 :
    Nat :=
  ec81416_4995_1_260 ec81416_4995_1_68

@[reducible] noncomputable def ec81416_4995_1_443 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_4995_1_306

@[reducible] noncomputable def ec81416_4995_1_453 :
    Nat :=
  ec81416_4995_1_278 ec81416_4995_1_49

@[reducible] noncomputable def ec81416_4995_1_454 :
    Nat :=
  ec81416_4995_1_279 ec81416_4995_1_21

@[reducible] noncomputable def ec81416_4995_1_456 :
    Nat :=
  ec81416_4995_1_285 ec81416_4995_1_30

@[reducible] noncomputable def ec81416_4995_1_463 :
    Nat :=
  Nat.mul (nat_lit 20971513) ec81416_4995_1_323

@[reducible] noncomputable def ec81416_4995_1_480 :
    Nat :=
  Nat.mul (nat_lit 7) ec81416_4995_1_311

@[reducible] noncomputable def ec81416_4995_1_483 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_4995_1_322

@[reducible] noncomputable def ec81416_4995_1_484 :
    Nat :=
  ec81416_4995_1_290 ec81416_4995_1_65

@[reducible] noncomputable def ec81416_4995_1_486 :
    Nat :=
  Nat.mul (nat_lit 1374378131456) ec81416_4995_1_318

@[reducible] noncomputable def ec81416_4995_1_488 :
    Nat :=
  ec81416_4995_1_287 ec81416_4995_1_48

@[reducible] noncomputable def ec81416_4995_1_492 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_4995_1_322

@[reducible] noncomputable def ec81416_4995_1_500 :
    Nat :=
  Nat.mul (nat_lit 7) ec81416_4995_1_387

@[reducible] noncomputable def ec81416_4995_1_506 :
    Nat :=
  ec81416_4995_1_252 ec81416_4995_1_68

@[reducible] noncomputable def ec81416_4995_1_513 :
    Nat :=
  ec81416_4995_1_277 ec81416_4995_1_30

@[reducible] noncomputable def ec81416_4995_1_519 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_4995_1_345

@[reducible] noncomputable def ec81416_4995_1_523 :
    Nat :=
  ec81416_4995_1_284 ec81416_4995_1_21

@[reducible] noncomputable def ec81416_4995_1_525 :
    Nat :=
  ec81416_4995_1_79 ec81416_4995_1_341

@[reducible] noncomputable def ec81416_4995_1_530 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec81416_4995_1_360

@[reducible] noncomputable def ec81416_4995_1_534 :
    Nat :=
  ec81416_4995_1_287 ec81416_4995_1_97

@[reducible] noncomputable def ec81416_4995_1_541 :
    Nat :=
  ec81416_4995_1_277 ec81416_4995_1_136

@[reducible] noncomputable def ec81416_4995_1_543 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_4995_1_414

@[reducible] noncomputable def ec81416_4995_1_544 :
    Nat :=
  ec81416_4995_1_278 ec81416_4995_1_122

@[reducible] noncomputable def ec81416_4995_1_545 :
    Nat :=
  ec81416_4995_1_284 ec81416_4995_1_121

@[reducible] noncomputable def ec81416_4995_1_547 :
    Nat :=
  ec81416_4995_1_251 ec81416_4995_1_106

@[reducible] noncomputable def ec81416_4995_1_550 :
    Nat :=
  Nat.mul (nat_lit 10) ec81416_4995_1_425

@[reducible] noncomputable def ec81416_4995_1_558 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_4995_1_456

@[reducible] noncomputable def ec81416_4995_1_569 :
    Nat :=
  Nat.mul (nat_lit 10) ec81416_4995_1_506

@[reducible] noncomputable def ec81416_4995_1_582 :
    Nat :=
  ec81416_4995_1_252 ec81416_4995_1_129

@[reducible] noncomputable def ec81416_4995_1_589 :
    Nat :=
  ec81416_4995_1_260 ec81416_4995_1_129

@[reducible] noncomputable def ec81416_4995_1_604 :
    Nat :=
  Nat.mul (nat_lit 20) ec81416_4995_1_454

@[reducible] noncomputable def ec81416_4995_1_605 :
    Nat :=
  Nat.mul (nat_lit 5) ec81416_4995_1_513

@[reducible] noncomputable def ec81416_4995_1_606 :
    Nat :=
  ec81416_4995_1_271 ec81416_4995_1_133

@[reducible] noncomputable def ec81416_4995_1_607 :
    Nat :=
  ec81416_4995_1_290 ec81416_4995_1_106

@[reducible] noncomputable def ec81416_4995_1_609 :
    Nat :=
  ec81416_4995_1_268 ec81416_4995_1_133

@[reducible] noncomputable def ec81416_4995_1_611 :
    Nat :=
  ec81416_4995_1_244 ec81416_4995_1_122

@[reducible] noncomputable def ec81416_4995_1_616 :
    Nat :=
  ec81416_4995_1_285 ec81416_4995_1_136

@[reducible] noncomputable def ec81416_4995_1_619 :
    Nat :=
  ec81416_4995_1_74 ec81416_4995_1_492

@[reducible] noncomputable def ec81416_4995_1_625 :
    Nat :=
  Nat.mul (nat_lit 5) ec81416_4995_1_611

@[reducible] noncomputable def ec81416_4995_1_631 :
    Nat :=
  Nat.mul (nat_lit 5) ec81416_4995_1_607

@[reducible] noncomputable def ec81416_4995_1_655 :
    Nat :=
  Nat.mul (nat_lit 10) ec81416_4995_1_582

@[reducible] noncomputable def ec81416_4995_1_657 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_4995_1_544

@[reducible] noncomputable def ec81416_4995_1_738 :
    Nat :=
  Nat.add ec81416_4995_1_367 ec81416_4995_1_352

@[reducible] noncomputable def ec81416_4995_1_769 :
    Nat :=
  Nat.add ec81416_4995_1_334 ec81416_4995_1_519

@[reducible] noncomputable def ec81416_4995_1_800 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 54) ec81416_4995_1_763

@[reducible] noncomputable def ec81416_4995_1_801 :
    Nat :=
  Nat.add ec81416_4995_1_443 ec81416_4995_1_523

@[reducible] noncomputable def ec81416_4995_1_805 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec81416_4995_1_763

@[reducible] noncomputable def ec81416_4995_1_808 :
    Nat :=
  Nat.add ec81416_4995_1_409 ec81416_4995_1_488

@[reducible] noncomputable def ec81416_4995_1_814 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec81416_4995_1_763

@[reducible] noncomputable def ec81416_4995_1_815 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec81416_4995_1_763

@[reducible] noncomputable def ec81416_4995_1_819 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_4995_1_763

@[reducible] noncomputable def ec81416_4995_1_826 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec81416_4995_1_763

@[reducible] noncomputable def ec81416_4995_1_827 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec81416_4995_1_763

@[reducible] noncomputable def ec81416_4995_1_838 :
    Nat :=
  Nat.add ec81416_4995_1_582 ec81416_4995_1_442

@[reducible] noncomputable def ec81416_4995_1_845 :
    Nat :=
  Nat.add ec81416_4995_1_463 ec81416_4995_1_550

@[reducible] noncomputable def ec81416_4995_1_852 :
    Nat :=
  Nat.add ec81416_4995_1_486 ec81416_4995_1_605

@[reducible] noncomputable def ec81416_4995_1_854 :
    Nat :=
  Nat.add ec81416_4995_1_420 ec81416_4995_1_606

@[reducible] noncomputable def ec81416_4995_1_855 :
    Nat :=
  Nat.add ec81416_4995_1_589 ec81416_4995_1_442

@[reducible] noncomputable def ec81416_4995_1_856 :
    Nat :=
  Nat.add ec81416_4995_1_547 ec81416_4995_1_484

@[reducible] noncomputable def ec81416_4995_1_867 :
    Nat :=
  Nat.add ec81416_4995_1_569 ec81416_4995_1_500

@[reducible] noncomputable def ec81416_4995_1_871 :
    Nat :=
  ec81416_4995_1_79 ec81416_4995_1_801

@[reducible] noncomputable def ec81416_4995_1_872 :
    Nat :=
  ec81416_4995_1_45 ec81416_4995_1_808

@[reducible] noncomputable def ec81416_4995_1_877 :
    Nat :=
  Nat.add ec81416_4995_1_427 ec81416_4995_1_631

@[reducible] noncomputable def ec81416_4995_1_883 :
    Nat :=
  Nat.add ec81416_4995_1_657 ec81416_4995_1_419

@[reducible] noncomputable def ec81416_4995_1_887 :
    Nat :=
  Nat.add ec81416_4995_1_604 ec81416_4995_1_545

@[reducible] noncomputable def ec81416_4995_1_898 :
    Nat :=
  Nat.add ec81416_4995_1_426 ec81416_4995_1_625

@[reducible] noncomputable def ec81416_4995_1_904 :
    Nat :=
  Nat.add ec81416_4995_1_655 ec81416_4995_1_500

@[reducible] noncomputable def ec81416_4995_1_907 :
    Nat :=
  Nat.add ec81416_4995_1_558 ec81416_4995_1_541

@[reducible] noncomputable def ec81416_4995_1_908 :
    Nat :=
  Nat.add ec81416_4995_1_543 ec81416_4995_1_534

@[reducible] noncomputable def ec81416_4995_1_913 :
    Nat :=
  ec81416_4995_1_25 ec81416_4995_1_856

@[reducible] noncomputable def ec81416_4995_1_914 :
    Nat :=
  ec81416_4995_1_57 ec81416_4995_1_854

@[reducible] noncomputable def ec81416_4995_1_916 :
    Nat :=
  ec81416_4995_1_57 ec81416_4995_1_855

@[reducible] noncomputable def ec81416_4995_1_920 :
    Nat :=
  ec81416_4995_1_57 ec81416_4995_1_838

@[reducible] noncomputable def ec81416_4995_1_923 :
    Nat :=
  ec81416_4995_1_74 ec81416_4995_1_852

@[reducible] noncomputable def ec81416_4995_1_958 :
    Nat :=
  ec81416_4995_1_25 ec81416_4995_1_883

@[reducible] noncomputable def ec81416_4995_1_960 :
    Nat :=
  ec81416_4995_1_25 ec81416_4995_1_907

@[reducible] noncomputable def ec81416_4995_1_962 :
    Nat :=
  ec81416_4995_1_74 ec81416_4995_1_898

@[reducible] noncomputable def ec81416_4995_1_2258 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_4995_1_2235 k)

@[reducible] noncomputable def ec81416_4995_1_2260 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2235 k) ec81416_4995_1_827

@[reducible] noncomputable def ec81416_4995_1_2266 :
    Real → Real → Real :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_50 c) (ec81416_4995_1_2235 k)

@[reducible] noncomputable def ec81416_4995_1_2267 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_4995_1_2245 i)

@[reducible] noncomputable def ec81416_4995_1_2268 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add k (ec81416_4995_1_2245 i)

@[reducible] noncomputable def ec81416_4995_1_2270 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_4995_1_2245 i)

@[reducible] noncomputable def ec81416_4995_1_2275 :
    Real → Real → Real :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4995_1_2255 c k)

@[reducible] noncomputable def ec81416_4995_1_2285 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_4995_1_2272 i)

@[reducible] noncomputable def ec81416_4995_1_2288 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2272 i) ec81416_4995_1_827

@[reducible] noncomputable def ec81416_4995_1_2300 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec81416_4995_1_2272 i)

@[reducible] noncomputable def ec81416_4995_1_2301 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_4995_1_2265 i)

@[reducible] noncomputable def ec81416_4995_1_2306 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_4995_1_2279 i)

@[reducible] noncomputable def ec81416_4995_1_2308 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_4995_1_2281 i)

@[reducible] noncomputable def ec81416_4995_1_2309 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_4995_1_2279 i)

@[reducible] noncomputable def ec81416_4995_1_2320 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) (ec81416_4995_1_2276 i k)

@[reducible] noncomputable def ec81416_4995_1_2323 :
    Nat → Real → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2299 i)

@[reducible] noncomputable def ec81416_4995_1_2324 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_4995_1_2302 i)

@[reducible] noncomputable def ec81416_4995_1_2326 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_4995_1_2297 i)

@[reducible] noncomputable def ec81416_4995_1_2328 :
    Nat → Real :=
  fun (i : Nat) ↦ ec81416_4995_1_2323 i ec81416_4995_1_815

@[reducible] noncomputable def ec81416_4995_1_2331 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_4995_1_2302 i)

@[reducible] noncomputable def ec81416_4995_1_2337 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec81416_4995_1_2314 i)

@[reducible] noncomputable def ec81416_4995_1_2339 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec81416_4995_1_2311 i)

@[reducible] noncomputable def ec81416_4995_1_2349 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4995_1_2307 i)

@[reducible] noncomputable def ec81416_4995_1_2366 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_4995_1_2335 i)

@[reducible] noncomputable def ec81416_4995_1_2390 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2353 i k) ec81416_4995_1_292

@[reducible] noncomputable def ec81416_4995_1_2396 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2375 D i k) ec81416_4995_1_827

@[reducible] noncomputable def ec81416_4995_1_2403 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec81416_4995_1_2380 D i k)

@[reducible] noncomputable def ec81416_4995_1_2412 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4995_1_2383 i k)

@[reducible] noncomputable def ec81416_4995_1_2426 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2329 D i k) (ec81416_4995_1_2252 k)

@[reducible] noncomputable def ec81416_4995_1_2430 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_174 D) (ec81416_4995_1_2383 i k)

@[reducible] noncomputable def ec81416_4995_1_2437 :
    Nat → Nat → Real → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_4995_1_2414 D i k)

@[reducible] noncomputable def ec81416_4995_1_2442 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2437 D i k ec81416_4995_1_826

@[reducible] noncomputable def ec81416_4995_1_2447 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec81416_4995_1_2414 D i k)

@[reducible] noncomputable def ec81416_4995_1_2472 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_4995_1_2451 D i k)

@[reducible] noncomputable def ec81416_4995_1_3743 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2321 i k

@[reducible] noncomputable def ec81416_4995_1_3744 :
    Nat → Real → Real :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_2230 D c

@[reducible] noncomputable def ec81416_4995_1_3746 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2276 i k

@[reducible] noncomputable def ec81416_4995_1_3748 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2353 i k

@[reducible] noncomputable def ec81416_4995_1_3758 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2383 i k

@[reducible] noncomputable def ec81416_4995_1_3760 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2390 i k

@[reducible] noncomputable def ec81416_4995_1_3764 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_2412 i k

@[reducible] noncomputable def ec81416_4995_1_3774 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2451 D i k

@[reducible] noncomputable def ec81416_4995_1_3777 :
    Nat → Nat → Real → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2437 D i k

@[reducible] noncomputable def ec81416_4995_1_3778 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2414 D i k

@[reducible] noncomputable def ec81416_4995_1_3782 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2375 D i k

@[reducible] noncomputable def ec81416_4995_1_3789 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2380 D i k

@[reducible] noncomputable def ec81416_4995_1_3798 :
    Real → Nat → Real → Real :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_2351 c i k

@[reducible] noncomputable def ec81416_4995_1_3803 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2447 D i k

@[reducible] noncomputable def ec81416_4995_1_3813 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2396 D i k

@[reducible] noncomputable def ec81416_4995_1_3820 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2442 D i k

@[reducible] noncomputable def ec81416_4995_1_3833 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2430 D i k

@[reducible] noncomputable def ec81416_4995_1_3840 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_2403 D i k

@[reducible] noncomputable def ec81416_4995_1_3964 :
    Nat → Real → Real :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_3744 D c

@[reducible] noncomputable def ec81416_4995_1_3965 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3758 i k

@[reducible] noncomputable def ec81416_4995_1_3980 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3743 i k

@[reducible] noncomputable def ec81416_4995_1_3981 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3746 i k

@[reducible] noncomputable def ec81416_4995_1_3984 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3748 i k

@[reducible] noncomputable def ec81416_4995_1_3990 :
    Real → Nat → Real → Real :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3798 c i k

@[reducible] noncomputable def ec81416_4995_1_3994 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3833 D i k

@[reducible] noncomputable def ec81416_4995_1_3996 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3774 D i k

@[reducible] noncomputable def ec81416_4995_1_3997 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3782 D i k

@[reducible] noncomputable def ec81416_4995_1_4007 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3778 D i k

@[reducible] noncomputable def ec81416_4995_1_4013 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3813 D i k

@[reducible] noncomputable def ec81416_4995_1_4015 :
    Nat → Nat → Real → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3777 D i k

@[reducible] noncomputable def ec81416_4995_1_4018 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3789 D i k

@[reducible] noncomputable def ec81416_4995_1_4088 :
    Nat → Real → Real :=
  fun (D : Nat) (c : Real) ↦ ec81416_4995_1_3744 D c

@[reducible] noncomputable def ec81416_4995_1_4090 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3758 i k

@[reducible] noncomputable def ec81416_4995_1_4091 :
    Nat → Real → Real :=
  fun (i : Nat) (k : Real) ↦ ec81416_4995_1_3748 i k

@[reducible] noncomputable def ec81416_4995_1_4093 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3820 D i k

@[reducible] noncomputable def ec81416_4995_1_4103 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3803 D i k

@[reducible] noncomputable def ec81416_4995_1_4106 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3774 D i k

@[reducible] noncomputable def ec81416_4995_1_4107 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3782 D i k

@[reducible] noncomputable def ec81416_4995_1_4110 :
    Real → Nat → Real → Real :=
  fun (c : Real) (i : Nat) (k : Real) ↦ ec81416_4995_1_3798 c i k

@[reducible] noncomputable def ec81416_4995_1_4116 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3778 D i k

@[reducible] noncomputable def ec81416_4995_1_4122 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3813 D i k

@[reducible] noncomputable def ec81416_4995_1_4130 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3789 D i k

@[reducible] noncomputable def ec81416_4995_1_4131 :
    Nat → Nat → Real → Real :=
  fun (D i : Nat) (k : Real) ↦ ec81416_4995_1_3840 D i k

@[reducible] noncomputable def ec81416_5232_1_52 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec81416_5232_1_26 c)

@[reducible] noncomputable def ec81416_5232_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_70

@[reducible] noncomputable def ec81416_5232_1_88 :
    Real → Real :=
  fun (c : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) (ec81416_5232_1_52 c)

@[reducible] noncomputable def ec81416_5232_1_89 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_67

@[reducible] noncomputable def ec81416_5232_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_79

@[reducible] noncomputable def ec81416_5232_1_92 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_77

@[reducible] noncomputable def ec81416_5232_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_80

@[reducible] noncomputable def ec81416_5232_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_79

@[reducible] noncomputable def ec81416_5232_1_96 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_67

@[reducible] noncomputable def ec81416_5232_1_97 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_81

@[reducible] noncomputable def ec81416_5232_1_98 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_61

@[reducible] noncomputable def ec81416_5232_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_70

@[reducible] noncomputable def ec81416_5232_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_83

@[reducible] noncomputable def ec81416_5232_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_77

@[reducible] noncomputable def ec81416_5232_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_80

@[reducible] noncomputable def ec81416_5232_1_106 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_81

@[reducible] noncomputable def ec81416_5232_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_61

@[reducible] noncomputable def ec81416_5232_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_83

@[reducible] noncomputable def ec81416_5232_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_5232_1_51

@[reducible] noncomputable def ec81416_5232_1_112 :
    Nat :=
  ec81416_5232_1_100 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_116 :
    Nat :=
  ec81416_5232_1_87 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_118 :
    Nat :=
  ec81416_5232_1_105 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_119 :
    Nat :=
  ec81416_5232_1_94 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_123 :
    Nat :=
  ec81416_5232_1_92 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_125 :
    Nat :=
  ec81416_5232_1_107 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_126 :
    Nat :=
  ec81416_5232_1_91 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_128 :
    Nat :=
  ec81416_5232_1_89 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_132 :
    Nat :=
  ec81416_5232_1_98 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_134 :
    Nat :=
  ec81416_5232_1_103 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_139 :
    Nat :=
  ec81416_5232_1_97 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_140 :
    Nat :=
  ec81416_5232_1_106 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_142 :
    Nat :=
  ec81416_5232_1_102 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_145 :
    Nat :=
  ec81416_5232_1_110 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_148 :
    Nat :=
  ec81416_5232_1_96 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_113

@[reducible] noncomputable def ec81416_5232_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_129

@[reducible] noncomputable def ec81416_5232_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_115

@[reducible] noncomputable def ec81416_5232_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_131

@[reducible] noncomputable def ec81416_5232_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_129

@[reducible] noncomputable def ec81416_5232_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_147

@[reducible] noncomputable def ec81416_5232_1_157 :
    Nat → Real :=
  fun (D : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_109 D)

@[reducible] noncomputable def ec81416_5232_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_113

@[reducible] noncomputable def ec81416_5232_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_131

@[reducible] noncomputable def ec81416_5232_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_135

@[reducible] noncomputable def ec81416_5232_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_114

@[reducible] noncomputable def ec81416_5232_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_135

@[reducible] noncomputable def ec81416_5232_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_114

@[reducible] noncomputable def ec81416_5232_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_147

@[reducible] noncomputable def ec81416_5232_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_115

@[reducible] noncomputable def ec81416_5232_1_181 :
    Nat :=
  ec81416_5232_1_162 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_182 :
    Nat :=
  ec81416_5232_1_156 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_183 :
    Nat :=
  ec81416_5232_1_169 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_184 :
    Nat :=
  Nat.mul (nat_lit 2173) ec81416_5232_1_139

@[reducible] noncomputable def ec81416_5232_1_185 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_119

@[reducible] noncomputable def ec81416_5232_1_187 :
    Nat :=
  ec81416_5232_1_166 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_188 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_5232_1_118

@[reducible] noncomputable def ec81416_5232_1_190 :
    Nat :=
  ec81416_5232_1_103 ec81416_5232_1_28

@[reducible] noncomputable def ec81416_5232_1_193 :
    Nat :=
  ec81416_5232_1_106 ec81416_5232_1_29

@[reducible] noncomputable def ec81416_5232_1_194 :
    Nat :=
  ec81416_5232_1_107 ec81416_5232_1_7

@[reducible] noncomputable def ec81416_5232_1_195 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_125

@[reducible] noncomputable def ec81416_5232_1_197 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_128

@[reducible] noncomputable def ec81416_5232_1_198 :
    Nat :=
  ec81416_5232_1_150 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_199 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_148

@[reducible] noncomputable def ec81416_5232_1_202 :
    Nat :=
  ec81416_5232_1_174 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_203 :
    Nat :=
  Nat.mul (nat_lit 120892581961462917365760000) ec81416_5232_1_116

@[reducible] noncomputable def ec81416_5232_1_206 :
    Nat :=
  Nat.mul (nat_lit 69) ec81416_5232_1_123

@[reducible] noncomputable def ec81416_5232_1_207 :
    Nat :=
  ec81416_5232_1_149 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_209 :
    Nat :=
  ec81416_5232_1_110 ec81416_5232_1_45

@[reducible] noncomputable def ec81416_5232_1_210 :
    Nat :=
  Nat.mul (nat_lit 70) ec81416_5232_1_145

@[reducible] noncomputable def ec81416_5232_1_211 :
    Nat :=
  ec81416_5232_1_100 ec81416_5232_1_1

@[reducible] noncomputable def ec81416_5232_1_212 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_112

@[reducible] noncomputable def ec81416_5232_1_214 :
    Nat :=
  ec81416_5232_1_161 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_217 :
    Nat :=
  ec81416_5232_1_102 ec81416_5232_1_45

@[reducible] noncomputable def ec81416_5232_1_218 :
    Nat :=
  ec81416_5232_1_153 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_221 :
    Nat :=
  ec81416_5232_1_94 ec81416_5232_1_20

@[reducible] noncomputable def ec81416_5232_1_222 :
    Nat :=
  ec81416_5232_1_93 ec81416_5232_1_22

@[reducible] noncomputable def ec81416_5232_1_223 :
    Nat :=
  ec81416_5232_1_105 ec81416_5232_1_22

@[reducible] noncomputable def ec81416_5232_1_224 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_140

@[reducible] noncomputable def ec81416_5232_1_225 :
    Nat :=
  ec81416_5232_1_98 ec81416_5232_1_7

@[reducible] noncomputable def ec81416_5232_1_226 :
    Nat :=
  ec81416_5232_1_158 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_227 :
    Nat :=
  ec81416_5232_1_159 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_228 :
    Nat :=
  ec81416_5232_1_89 ec81416_5232_1_8

@[reducible] noncomputable def ec81416_5232_1_229 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_134

@[reducible] noncomputable def ec81416_5232_1_230 :
    Nat :=
  ec81416_5232_1_152 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_232 :
    Nat :=
  ec81416_5232_1_155 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_235 :
    Nat :=
  Nat.mul (nat_lit 24178516392292583473151993) ec81416_5232_1_126

@[reducible] noncomputable def ec81416_5232_1_236 :
    Nat :=
  ec81416_5232_1_171 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_238 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_180

@[reducible] noncomputable def ec81416_5232_1_239 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_234

@[reducible] noncomputable def ec81416_5232_1_240 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_200

@[reducible] noncomputable def ec81416_5232_1_241 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_233

@[reducible] noncomputable def ec81416_5232_1_242 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_234

@[reducible] noncomputable def ec81416_5232_1_243 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_231

@[reducible] noncomputable def ec81416_5232_1_245 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_189

@[reducible] noncomputable def ec81416_5232_1_246 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_215

@[reducible] noncomputable def ec81416_5232_1_247 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_180

@[reducible] noncomputable def ec81416_5232_1_248 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_231

@[reducible] noncomputable def ec81416_5232_1_249 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_189

@[reducible] noncomputable def ec81416_5232_1_250 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_200

@[reducible] noncomputable def ec81416_5232_1_251 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_215

@[reducible] noncomputable def ec81416_5232_1_252 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_233

@[reducible] noncomputable def ec81416_5232_1_254 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_225

@[reducible] noncomputable def ec81416_5232_1_256 :
    Nat :=
  ec81416_5232_1_250 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_257 :
    Nat :=
  ec81416_5232_1_241 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_260 :
    Nat :=
  ec81416_5232_1_248 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_264 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec81416_5232_1_183

@[reducible] noncomputable def ec81416_5232_1_265 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_182

@[reducible] noncomputable def ec81416_5232_1_268 :
    Nat :=
  Nat.mul (nat_lit 5) ec81416_5232_1_221

@[reducible] noncomputable def ec81416_5232_1_269 :
    Nat :=
  ec81416_5232_1_162 ec81416_5232_1_2

@[reducible] noncomputable def ec81416_5232_1_271 :
    Nat :=
  ec81416_5232_1_158 ec81416_5232_1_41

@[reducible] noncomputable def ec81416_5232_1_273 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec81416_5232_1_230

@[reducible] noncomputable def ec81416_5232_1_275 :
    Nat :=
  ec81416_5232_1_239 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_277 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_190

@[reducible] noncomputable def ec81416_5232_1_278 :
    Nat :=
  ec81416_5232_1_153 ec81416_5232_1_25

@[reducible] noncomputable def ec81416_5232_1_280 :
    Nat :=
  ec81416_5232_1_247 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_282 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_194

@[reducible] noncomputable def ec81416_5232_1_283 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_194

@[reducible] noncomputable def ec81416_5232_1_284 :
    Nat :=
  ec81416_5232_1_171 ec81416_5232_1_3

@[reducible] noncomputable def ec81416_5232_1_286 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_5232_1_214

@[reducible] noncomputable def ec81416_5232_1_287 :
    Nat :=
  ec81416_5232_1_249 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_288 :
    Nat :=
  ec81416_5232_1_161 ec81416_5232_1_46

@[reducible] noncomputable def ec81416_5232_1_289 :
    Nat :=
  ec81416_5232_1_240 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_292 :
    Nat :=
  Nat.mul (nat_lit 7) ec81416_5232_1_227

@[reducible] noncomputable def ec81416_5232_1_294 :
    Nat :=
  ec81416_5232_1_150 ec81416_5232_1_40

@[reducible] noncomputable def ec81416_5232_1_295 :
    Nat :=
  ec81416_5232_1_166 ec81416_5232_1_46

@[reducible] noncomputable def ec81416_5232_1_296 :
    Nat :=
  ec81416_5232_1_238 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_297 :
    Nat :=
  ec81416_5232_1_245 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_298 :
    Nat :=
  ec81416_5232_1_246 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_299 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_236

@[reducible] noncomputable def ec81416_5232_1_301 :
    Nat :=
  ec81416_5232_1_243 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_303 :
    Nat :=
  ec81416_5232_1_159 ec81416_5232_1_25

@[reducible] noncomputable def ec81416_5232_1_304 :
    Nat :=
  Nat.mul (nat_lit 24178516392292583473151993) ec81416_5232_1_232

@[reducible] noncomputable def ec81416_5232_1_306 :
    Nat :=
  ec81416_5232_1_251 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_307 :
    Nat :=
  ec81416_5232_1_156 ec81416_5232_1_3

@[reducible] noncomputable def ec81416_5232_1_308 :
    Nat :=
  Nat.mul (nat_lit 1208925819614629173657600) ec81416_5232_1_182

@[reducible] noncomputable def ec81416_5232_1_311 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_223

@[reducible] noncomputable def ec81416_5232_1_314 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_207

@[reducible] noncomputable def ec81416_5232_1_316 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_217

@[reducible] noncomputable def ec81416_5232_1_317 :
    Nat :=
  ec81416_5232_1_155 ec81416_5232_1_40

@[reducible] noncomputable def ec81416_5232_1_318 :
    Nat :=
  ec81416_5232_1_252 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_319 :
    Nat :=
  ec81416_5232_1_149 ec81416_5232_1_41

@[reducible] noncomputable def ec81416_5232_1_320 :
    Nat :=
  ec81416_5232_1_242 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_321 :
    Nat :=
  Nat.mul (nat_lit 50) ec81416_5232_1_193

@[reducible] noncomputable def ec81416_5232_1_323 :
    Nat :=
  ec81416_5232_1_174 ec81416_5232_1_35

@[reducible] noncomputable def ec81416_5232_1_326 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2172)) ec81416_5232_1_224

@[reducible] noncomputable def ec81416_5232_1_328 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24178424158572214925393912)) ec81416_5232_1_185

@[reducible] noncomputable def ec81416_5232_1_330 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 120892563514718843656208383)) ec81416_5232_1_212

@[reducible] noncomputable def ec81416_5232_1_332 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 68)) ec81416_5232_1_229

@[reducible] noncomputable def ec81416_5232_1_333 :
    Nat :=
  ec81416_5232_1_43 ec81416_5232_1_197

@[reducible] noncomputable def ec81416_5232_1_334 :
    Nat :=
  Nat.mul (nat_lit 1104) ec81416_5232_1_306

@[reducible] noncomputable def ec81416_5232_1_336 :
    Nat :=
  ec81416_5232_1_152 ec81416_5232_1_56

@[reducible] noncomputable def ec81416_5232_1_337 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_288

@[reducible] noncomputable def ec81416_5232_1_338 :
    Nat :=
  ec81416_5232_1_243 ec81416_5232_1_13

@[reducible] noncomputable def ec81416_5232_1_339 :
    Nat :=
  Nat.mul (nat_lit 2097152) ec81416_5232_1_297

@[reducible] noncomputable def ec81416_5232_1_340 :
    Nat :=
  Nat.mul (nat_lit 69) ec81416_5232_1_256

@[reducible] noncomputable def ec81416_5232_1_341 :
    Nat :=
  ec81416_5232_1_240 ec81416_5232_1_5

@[reducible] noncomputable def ec81416_5232_1_342 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_319

@[reducible] noncomputable def ec81416_5232_1_343 :
    Nat :=
  Nat.mul (nat_lit 7) ec81416_5232_1_298

@[reducible] noncomputable def ec81416_5232_1_344 :
    Nat :=
  ec81416_5232_1_249 ec81416_5232_1_31

@[reducible] noncomputable def ec81416_5232_1_345 :
    Nat :=
  ec81416_5232_1_169 ec81416_5232_1_68

@[reducible] noncomputable def ec81416_5232_1_346 :
    Nat :=
  Nat.mul (nat_lit 64) ec81416_5232_1_271

@[reducible] noncomputable def ec81416_5232_1_347 :
    Nat :=
  ec81416_5232_1_251 ec81416_5232_1_17

@[reducible] noncomputable def ec81416_5232_1_348 :
    Nat :=
  Nat.mul (nat_lit 2417851639229258347315200) ec81416_5232_1_280

@[reducible] noncomputable def ec81416_5232_1_349 :
    Nat :=
  ec81416_5232_1_155 ec81416_5232_1_85

@[reducible] noncomputable def ec81416_5232_1_350 :
    Nat :=
  ec81416_5232_1_159 ec81416_5232_1_66

@[reducible] noncomputable def ec81416_5232_1_351 :
    Nat :=
  ec81416_5232_1_246 ec81416_5232_1_17

@[reducible] noncomputable def ec81416_5232_1_353 :
    Nat :=
  ec81416_5232_1_239 ec81416_5232_1_0

@[reducible] noncomputable def ec81416_5232_1_355 :
    Nat :=
  ec81416_5232_1_242 ec81416_5232_1_0

@[reducible] noncomputable def ec81416_5232_1_356 :
    Nat :=
  Nat.mul (nat_lit 10) ec81416_5232_1_278

@[reducible] noncomputable def ec81416_5232_1_358 :
    Nat :=
  Nat.mul (nat_lit 2417851639229258347315200) ec81416_5232_1_320

@[reducible] noncomputable def ec81416_5232_1_359 :
    Nat :=
  Nat.mul (nat_lit 10) ec81416_5232_1_294

@[reducible] noncomputable def ec81416_5232_1_360 :
    Nat :=
  ec81416_5232_1_171 ec81416_5232_1_54

@[reducible] noncomputable def ec81416_5232_1_361 :
    Nat :=
  ec81416_5232_1_166 ec81416_5232_1_55

@[reducible] noncomputable def ec81416_5232_1_362 :
    Nat :=
  ec81416_5232_1_150 ec81416_5232_1_85

@[reducible] noncomputable def ec81416_5232_1_363 :
    Nat :=
  ec81416_5232_1_162 ec81416_5232_1_68

@[reducible] noncomputable def ec81416_5232_1_364 :
    Nat :=
  ec81416_5232_1_156 ec81416_5232_1_54

@[reducible] noncomputable def ec81416_5232_1_365 :
    Nat :=
  Nat.mul (nat_lit 7) ec81416_5232_1_287

@[reducible] noncomputable def ec81416_5232_1_367 :
    Nat :=
  ec81416_5232_1_238 ec81416_5232_1_2

@[reducible] noncomputable def ec81416_5232_1_368 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_257

@[reducible] noncomputable def ec81416_5232_1_369 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_5232_1_317

@[reducible] noncomputable def ec81416_5232_1_371 :
    Nat :=
  ec81416_5232_1_245 ec81416_5232_1_31

@[reducible] noncomputable def ec81416_5232_1_372 :
    Nat :=
  Nat.mul (nat_lit 24178516392292583473151993) ec81416_5232_1_260

@[reducible] noncomputable def ec81416_5232_1_373 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_287

@[reducible] noncomputable def ec81416_5232_1_374 :
    Nat :=
  ec81416_5232_1_250 ec81416_5232_1_5

@[reducible] noncomputable def ec81416_5232_1_375 :
    Nat :=
  ec81416_5232_1_248 ec81416_5232_1_13

@[reducible] noncomputable def ec81416_5232_1_377 :
    Nat :=
  ec81416_5232_1_149 ec81416_5232_1_74

@[reducible] noncomputable def ec81416_5232_1_378 :
    Nat :=
  ec81416_5232_1_153 ec81416_5232_1_66

@[reducible] noncomputable def ec81416_5232_1_379 :
    Nat :=
  ec81416_5232_1_174 ec81416_5232_1_56

@[reducible] noncomputable def ec81416_5232_1_380 :
    Nat :=
  ec81416_5232_1_252 ec81416_5232_1_21

@[reducible] noncomputable def ec81416_5232_1_381 :
    Nat :=
  Nat.mul (nat_lit 7) ec81416_5232_1_275

@[reducible] noncomputable def ec81416_5232_1_382 :
    Nat :=
  ec81416_5232_1_6 ec81416_5232_1_283

@[reducible] noncomputable def ec81416_5232_1_384 :
    Nat :=
  ec81416_5232_1_250 ec81416_5232_1_76

@[reducible] noncomputable def ec81416_5232_1_385 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_360

@[reducible] noncomputable def ec81416_5232_1_386 :
    Nat :=
  ec81416_5232_1_242 ec81416_5232_1_84

@[reducible] noncomputable def ec81416_5232_1_389 :
    Nat :=
  ec81416_5232_1_243 ec81416_5232_1_57

@[reducible] noncomputable def ec81416_5232_1_392 :
    Nat :=
  ec81416_5232_1_251 ec81416_5232_1_71

@[reducible] noncomputable def ec81416_5232_1_393 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_5232_1_345

@[reducible] noncomputable def ec81416_5232_1_394 :
    Nat :=
  ec81416_5232_1_246 ec81416_5232_1_71

@[reducible] noncomputable def ec81416_5232_1_395 :
    Nat :=
  ec81416_5232_1_241 ec81416_5232_1_82

@[reducible] noncomputable def ec81416_5232_1_396 :
    Nat :=
  ec81416_5232_1_240 ec81416_5232_1_76

@[reducible] noncomputable def ec81416_5232_1_397 :
    Nat :=
  ec81416_5232_1_247 ec81416_5232_1_68

@[reducible] noncomputable def ec81416_5232_1_398 :
    Nat :=
  ec81416_5232_1_245 ec81416_5232_1_75

@[reducible] noncomputable def ec81416_5232_1_399 :
    Nat :=
  ec81416_5232_1_249 ec81416_5232_1_75

@[reducible] noncomputable def ec81416_5232_1_400 :
    Nat :=
  ec81416_5232_1_238 ec81416_5232_1_68

@[reducible] noncomputable def ec81416_5232_1_401 :
    Nat :=
  ec81416_5232_1_239 ec81416_5232_1_84

@[reducible] noncomputable def ec81416_5232_1_403 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_341

@[reducible] noncomputable def ec81416_5232_1_404 :
    Nat :=
  ec81416_5232_1_248 ec81416_5232_1_57

@[reducible] noncomputable def ec81416_5232_1_405 :
    Nat :=
  Nat.add ec81416_5232_1_371 (nat_lit 0)

@[reducible] noncomputable def ec81416_5232_1_406 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_336

@[reducible] noncomputable def ec81416_5232_1_407 :
    Nat :=
  ec81416_5232_1_252 ec81416_5232_1_82

@[reducible] noncomputable def ec81416_5232_1_408 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 20971071)) ec81416_5232_1_373

@[reducible] noncomputable def ec81416_5232_1_409 :
    Nat :=
  ec81416_5232_1_44 ec81416_5232_1_342

@[reducible] noncomputable def ec81416_5232_1_410 :
    Nat :=
  Nat.mul (nat_lit 64) ec81416_5232_1_399

@[reducible] noncomputable def ec81416_5232_1_411 :
    Nat :=
  ec81416_5232_1_247 ec81416_5232_1_114

@[reducible] noncomputable def ec81416_5232_1_412 :
    Nat :=
  ec81416_5232_1_243 ec81416_5232_1_137

@[reducible] noncomputable def ec81416_5232_1_413 :
    Nat :=
  Nat.mul (nat_lit 64) ec81416_5232_1_384

@[reducible] noncomputable def ec81416_5232_1_414 :
    Nat :=
  Nat.mul (nat_lit 10) ec81416_5232_1_398

@[reducible] noncomputable def ec81416_5232_1_416 :
    Nat :=
  ec81416_5232_1_240 ec81416_5232_1_124

@[reducible] noncomputable def ec81416_5232_1_418 :
    Nat :=
  Nat.mul (nat_lit 1) ec81416_5232_1_394

@[reducible] noncomputable def ec81416_5232_1_419 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_400

@[reducible] noncomputable def ec81416_5232_1_420 :
    Nat :=
  ec81416_5232_1_238 ec81416_5232_1_114

@[reducible] noncomputable def ec81416_5232_1_421 :
    Nat :=
  ec81416_5232_1_241 ec81416_5232_1_143

@[reducible] noncomputable def ec81416_5232_1_422 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_396

@[reducible] noncomputable def ec81416_5232_1_423 :
    Nat :=
  Nat.mul (nat_lit 10) ec81416_5232_1_392

@[reducible] noncomputable def ec81416_5232_1_424 :
    Nat :=
  ec81416_5232_1_248 ec81416_5232_1_137

@[reducible] noncomputable def ec81416_5232_1_425 :
    Nat :=
  ec81416_5232_1_246 ec81416_5232_1_146

@[reducible] noncomputable def ec81416_5232_1_426 :
    Nat :=
  ec81416_5232_1_242 ec81416_5232_1_120

@[reducible] noncomputable def ec81416_5232_1_427 :
    Nat :=
  ec81416_5232_1_250 ec81416_5232_1_124

@[reducible] noncomputable def ec81416_5232_1_428 :
    Nat :=
  ec81416_5232_1_239 ec81416_5232_1_120

@[reducible] noncomputable def ec81416_5232_1_430 :
    Nat :=
  ec81416_5232_1_252 ec81416_5232_1_143

@[reducible] noncomputable def ec81416_5232_1_432 :
    Nat :=
  ec81416_5232_1_251 ec81416_5232_1_146

@[reducible] noncomputable def ec81416_5232_1_434 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_389

@[reducible] noncomputable def ec81416_5232_1_435 :
    Nat :=
  ec81416_5232_1_249 ec81416_5232_1_144

@[reducible] noncomputable def ec81416_5232_1_436 :
    Nat :=
  ec81416_5232_1_6 ec81416_5232_1_403

@[reducible] noncomputable def ec81416_5232_1_437 :
    Nat :=
  ec81416_5232_1_9 ec81416_5232_1_405

@[reducible] noncomputable def ec81416_5232_1_439 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_430

@[reducible] noncomputable def ec81416_5232_1_440 :
    Nat :=
  Nat.mul (nat_lit 5) ec81416_5232_1_412

@[reducible] noncomputable def ec81416_5232_1_442 :
    Nat :=
  Nat.add ec81416_5232_1_203 ec81416_5232_1_211

@[reducible] noncomputable def ec81416_5232_1_443 :
    Nat :=
  Nat.add ec81416_5232_1_199 ec81416_5232_1_228

@[reducible] noncomputable def ec81416_5232_1_444 :
    Nat :=
  Nat.add ec81416_5232_1_254 ec81416_5232_1_125

@[reducible] noncomputable def ec81416_5232_1_445 :
    Nat :=
  Nat.mul (nat_lit 25) ec81416_5232_1_425

@[reducible] noncomputable def ec81416_5232_1_446 :
    Nat :=
  Nat.add ec81416_5232_1_132 ec81416_5232_1_282

@[reducible] noncomputable def ec81416_5232_1_447 :
    Nat :=
  Nat.mul (nat_lit 10) ec81416_5232_1_426

@[reducible] noncomputable def ec81416_5232_1_453 :
    Nat :=
  Nat.add ec81416_5232_1_222 ec81416_5232_1_188

@[reducible] noncomputable def ec81416_5232_1_454 :
    Nat :=
  ec81416_5232_1_32 ec81416_5232_1_434

@[reducible] noncomputable def ec81416_5232_1_457 :
    Nat :=
  Nat.add ec81416_5232_1_206 ec81416_5232_1_277

@[reducible] noncomputable def ec81416_5232_1_462 :
    Nat :=
  Nat.add ec81416_5232_1_184 ec81416_5232_1_321

@[reducible] noncomputable def ec81416_5232_1_464 :
    Nat :=
  Nat.add ec81416_5232_1_235 ec81416_5232_1_268

@[reducible] noncomputable def ec81416_5232_1_465 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_5232_1_455

@[reducible] noncomputable def ec81416_5232_1_466 :
    Nat :=
  Nat.add ec81416_5232_1_286 ec81416_5232_1_295

@[reducible] noncomputable def ec81416_5232_1_467 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec81416_5232_1_455

@[reducible] noncomputable def ec81416_5232_1_470 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec81416_5232_1_455

@[reducible] noncomputable def ec81416_5232_1_471 :
    Nat :=
  Nat.add ec81416_5232_1_307 ec81416_5232_1_265

@[reducible] noncomputable def ec81416_5232_1_472 :
    Nat :=
  Nat.add ec81416_5232_1_226 ec81416_5232_1_346

@[reducible] noncomputable def ec81416_5232_1_473 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec81416_5232_1_455

@[reducible] noncomputable def ec81416_5232_1_476 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec81416_5232_1_455

@[reducible] noncomputable def ec81416_5232_1_480 :
    Nat :=
  Nat.add ec81416_5232_1_264 ec81416_5232_1_363

@[reducible] noncomputable def ec81416_5232_1_483 :
    Nat :=
  Nat.add ec81416_5232_1_378 ec81416_5232_1_303

@[reducible] noncomputable def ec81416_5232_1_484 :
    Nat :=
  Nat.add ec81416_5232_1_273 ec81416_5232_1_379

@[reducible] noncomputable def ec81416_5232_1_487 :
    Nat :=
  Nat.add ec81416_5232_1_304 ec81416_5232_1_359

@[reducible] noncomputable def ec81416_5232_1_488 :
    Nat :=
  Nat.add ec81416_5232_1_356 ec81416_5232_1_292

@[reducible] noncomputable def ec81416_5232_1_490 :
    Nat :=
  Nat.add ec81416_5232_1_299 ec81416_5232_1_364

@[reducible] noncomputable def ec81416_5232_1_491 :
    Nat :=
  ec81416_5232_1_43 ec81416_5232_1_466

@[reducible] noncomputable def ec81416_5232_1_493 :
    Nat :=
  Nat.add ec81416_5232_1_337 ec81416_5232_1_361

@[reducible] noncomputable def ec81416_5232_1_499 :
    Nat :=
  Nat.add ec81416_5232_1_406 ec81416_5232_1_323

@[reducible] noncomputable def ec81416_5232_1_500 :
    Nat :=
  Nat.add ec81416_5232_1_369 ec81416_5232_1_362

@[reducible] noncomputable def ec81416_5232_1_501 :
    Nat :=
  Nat.add ec81416_5232_1_393 ec81416_5232_1_269

@[reducible] noncomputable def ec81416_5232_1_502 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec81416_5232_1_490

@[reducible] noncomputable def ec81416_5232_1_503 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_495

@[reducible] noncomputable def ec81416_5232_1_504 :
    Nat :=
  ec81416_5232_1_34 ec81416_5232_1_480

@[reducible] noncomputable def ec81416_5232_1_505 :
    Nat :=
  ec81416_5232_1_9 ec81416_5232_1_483

@[reducible] noncomputable def ec81416_5232_1_506 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_495

@[reducible] noncomputable def ec81416_5232_1_507 :
    Nat :=
  ec81416_5232_1_6 ec81416_5232_1_484

@[reducible] noncomputable def ec81416_5232_1_508 :
    Nat :=
  ec81416_5232_1_34 ec81416_5232_1_487

@[reducible] noncomputable def ec81416_5232_1_512 :
    Nat :=
  Nat.add ec81416_5232_1_368 ec81416_5232_1_407

@[reducible] noncomputable def ec81416_5232_1_513 :
    Nat :=
  Nat.add ec81416_5232_1_358 ec81416_5232_1_401

@[reducible] noncomputable def ec81416_5232_1_514 :
    Nat :=
  ec81416_5232_1_506 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_515 :
    Nat :=
  ec81416_5232_1_503 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_517 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_510

@[reducible] noncomputable def ec81416_5232_1_518 :
    Nat :=
  ec81416_5232_1_9 ec81416_5232_1_500

@[reducible] noncomputable def ec81416_5232_1_519 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_510

@[reducible] noncomputable def ec81416_5232_1_521 :
    Nat :=
  Nat.mul (nat_lit 70) ec81416_5232_1_515

@[reducible] noncomputable def ec81416_5232_1_522 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_515

@[reducible] noncomputable def ec81416_5232_1_524 :
    Nat :=
  Nat.add ec81416_5232_1_351 ec81416_5232_1_418

@[reducible] noncomputable def ec81416_5232_1_525 :
    Nat :=
  Nat.add ec81416_5232_1_339 ec81416_5232_1_435

@[reducible] noncomputable def ec81416_5232_1_526 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_514

@[reducible] noncomputable def ec81416_5232_1_528 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_10

@[reducible] noncomputable def ec81416_5232_1_529 :
    Nat :=
  Nat.add ec81416_5232_1_414 ec81416_5232_1_365

@[reducible] noncomputable def ec81416_5232_1_530 :
    Nat :=
  Nat.add ec81416_5232_1_340 ec81416_5232_1_422

@[reducible] noncomputable def ec81416_5232_1_531 :
    Nat :=
  ec81416_5232_1_517 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_532 :
    Nat :=
  Nat.add ec81416_5232_1_374 ec81416_5232_1_413

@[reducible] noncomputable def ec81416_5232_1_534 :
    Nat :=
  Nat.add ec81416_5232_1_348 ec81416_5232_1_420

@[reducible] noncomputable def ec81416_5232_1_535 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_10

@[reducible] noncomputable def ec81416_5232_1_536 :
    Nat :=
  Nat.add ec81416_5232_1_353 ec81416_5232_1_428

@[reducible] noncomputable def ec81416_5232_1_537 :
    Nat :=
  Nat.add ec81416_5232_1_423 ec81416_5232_1_343

@[reducible] noncomputable def ec81416_5232_1_538 :
    Nat :=
  ec81416_5232_1_519 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_539 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_515

@[reducible] noncomputable def ec81416_5232_1_540 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec81416_5232_1_163 ec81416_5232_1_476

@[reducible] noncomputable def ec81416_5232_1_541 :
    Nat :=
  ec81416_5232_1_9 ec81416_5232_1_513

@[reducible] noncomputable def ec81416_5232_1_542 :
    Nat :=
  Nat.add ec81416_5232_1_397 ec81416_5232_1_411

@[reducible] noncomputable def ec81416_5232_1_543 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_528

@[reducible] noncomputable def ec81416_5232_1_544 :
    Nat :=
  Nat.mul (nat_lit 1) ec81416_5232_1_535

@[reducible] noncomputable def ec81416_5232_1_545 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_64

@[reducible] noncomputable def ec81416_5232_1_546 :
    Nat :=
  Nat.add ec81416_5232_1_447 ec81416_5232_1_381

@[reducible] noncomputable def ec81416_5232_1_547 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_64

@[reducible] noncomputable def ec81416_5232_1_548 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_36

@[reducible] noncomputable def ec81416_5232_1_549 :
    Nat :=
  Nat.add ec81416_5232_1_372 ec81416_5232_1_440

@[reducible] noncomputable def ec81416_5232_1_550 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_531

@[reducible] noncomputable def ec81416_5232_1_552 :
    Nat :=
  Nat.add ec81416_5232_1_334 ec81416_5232_1_445

@[reducible] noncomputable def ec81416_5232_1_553 :
    Nat :=
  Nat.add ec81416_5232_1_421 ec81416_5232_1_395

@[reducible] noncomputable def ec81416_5232_1_554 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_531

@[reducible] noncomputable def ec81416_5232_1_555 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_36

@[reducible] noncomputable def ec81416_5232_1_556 :
    Nat :=
  Nat.mul (nat_lit 70) ec81416_5232_1_531

@[reducible] noncomputable def ec81416_5232_1_557 :
    Nat :=
  Nat.mul (nat_lit 7) ec81416_5232_1_535

@[reducible] noncomputable def ec81416_5232_1_559 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_538

@[reducible] noncomputable def ec81416_5232_1_561 :
    Nat :=
  Nat.add ec81416_5232_1_404 ec81416_5232_1_424

@[reducible] noncomputable def ec81416_5232_1_562 :
    Nat :=
  ec81416_5232_1_9 ec81416_5232_1_525

@[reducible] noncomputable def ec81416_5232_1_563 :
    Nat :=
  ec81416_5232_1_44 ec81416_5232_1_529

@[reducible] noncomputable def ec81416_5232_1_564 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 136110869849631940989406006189959240744959)) ec81416_5232_1_539

@[reducible] noncomputable def ec81416_5232_1_565 :
    Nat :=
  ec81416_5232_1_38 ec81416_5232_1_537

@[reducible] noncomputable def ec81416_5232_1_566 :
    Nat :=
  ec81416_5232_1_44 ec81416_5232_1_530

@[reducible] noncomputable def ec81416_5232_1_567 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_130

@[reducible] noncomputable def ec81416_5232_1_568 :
    Nat :=
  Nat.mul (nat_lit 1) ec81416_5232_1_548

@[reducible] noncomputable def ec81416_5232_1_569 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_130

@[reducible] noncomputable def ec81416_5232_1_570 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_555

@[reducible] noncomputable def ec81416_5232_1_571 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_63

@[reducible] noncomputable def ec81416_5232_1_574 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_63

@[reducible] noncomputable def ec81416_5232_1_577 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_545

@[reducible] noncomputable def ec81416_5232_1_579 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_573

@[reducible] noncomputable def ec81416_5232_1_580 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_572

@[reducible] noncomputable def ec81416_5232_1_581 :
    Nat :=
  ec81416_5232_1_9 ec81416_5232_1_552

@[reducible] noncomputable def ec81416_5232_1_582 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 14538431203897514105933135540298711039)) ec81416_5232_1_550

@[reducible] noncomputable def ec81416_5232_1_583 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_573

@[reducible] noncomputable def ec81416_5232_1_584 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_572

@[reducible] noncomputable def ec81416_5232_1_588 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_121

@[reducible] noncomputable def ec81416_5232_1_589 :
    Nat :=
  ec81416_5232_1_580 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_590 :
    Nat :=
  ec81416_5232_1_584 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_591 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_121

@[reducible] noncomputable def ec81416_5232_1_592 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_201

@[reducible] noncomputable def ec81416_5232_1_594 :
    Nat :=
  ec81416_5232_1_583 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_595 :
    Nat :=
  Nat.add ec81416_5232_1_472 ec81416_5232_1_377

@[reducible] noncomputable def ec81416_5232_1_597 :
    Nat :=
  ec81416_5232_1_579 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_599 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_201

@[reducible] noncomputable def ec81416_5232_1_601 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_597

@[reducible] noncomputable def ec81416_5232_1_602 :
    Nat :=
  Nat.add ec81416_5232_1_385 ec81416_5232_1_471

@[reducible] noncomputable def ec81416_5232_1_603 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_42

@[reducible] noncomputable def ec81416_5232_1_604 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_220

@[reducible] noncomputable def ec81416_5232_1_606 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_220

@[reducible] noncomputable def ec81416_5232_1_607 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_315

@[reducible] noncomputable def ec81416_5232_1_608 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_590

@[reducible] noncomputable def ec81416_5232_1_609 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_589

@[reducible] noncomputable def ec81416_5232_1_610 :
    Nat :=
  Nat.mul (nat_lit 70) ec81416_5232_1_597

@[reducible] noncomputable def ec81416_5232_1_611 :
    Nat :=
  Nat.mul (nat_lit 70) ec81416_5232_1_589

@[reducible] noncomputable def ec81416_5232_1_612 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_588

@[reducible] noncomputable def ec81416_5232_1_613 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_27

@[reducible] noncomputable def ec81416_5232_1_614 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_27

@[reducible] noncomputable def ec81416_5232_1_615 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_315

@[reducible] noncomputable def ec81416_5232_1_616 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_594

@[reducible] noncomputable def ec81416_5232_1_618 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_597

@[reducible] noncomputable def ec81416_5232_1_619 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_589

@[reducible] noncomputable def ec81416_5232_1_620 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_5232_1_617

@[reducible] noncomputable def ec81416_5232_1_621 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_5232_1_617

@[reducible] noncomputable def ec81416_5232_1_622 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_72

@[reducible] noncomputable def ec81416_5232_1_623 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_607

@[reducible] noncomputable def ec81416_5232_1_624 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_354

@[reducible] noncomputable def ec81416_5232_1_625 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_53

@[reducible] noncomputable def ec81416_5232_1_626 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_53

@[reducible] noncomputable def ec81416_5232_1_627 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_606

@[reducible] noncomputable def ec81416_5232_1_628 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_300

@[reducible] noncomputable def ec81416_5232_1_629 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_300

@[reducible] noncomputable def ec81416_5232_1_630 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_354

@[reducible] noncomputable def ec81416_5232_1_631 :
    Nat :=
  ec81416_5232_1_620 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_632 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_72

@[reducible] noncomputable def ec81416_5232_1_633 :
    Nat :=
  ec81416_5232_1_621 (nat_lit 1)

@[reducible] noncomputable def ec81416_5232_1_634 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 47536867285413112149165306019839)) ec81416_5232_1_619

@[reducible] noncomputable def ec81416_5232_1_635 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63382499788265979654129781309039)) ec81416_5232_1_601

@[reducible] noncomputable def ec81416_5232_1_636 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_122

@[reducible] noncomputable def ec81416_5232_1_637 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_127

@[reducible] noncomputable def ec81416_5232_1_638 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_630

@[reducible] noncomputable def ec81416_5232_1_639 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_402

@[reducible] noncomputable def ec81416_5232_1_640 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_366

@[reducible] noncomputable def ec81416_5232_1_641 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_33

@[reducible] noncomputable def ec81416_5232_1_642 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_127

@[reducible] noncomputable def ec81416_5232_1_643 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec81416_5232_1_633

@[reducible] noncomputable def ec81416_5232_1_644 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_631

@[reducible] noncomputable def ec81416_5232_1_645 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_33

@[reducible] noncomputable def ec81416_5232_1_646 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_122

@[reducible] noncomputable def ec81416_5232_1_647 :
    Nat :=
  Nat.mul (nat_lit 70) ec81416_5232_1_631

@[reducible] noncomputable def ec81416_5232_1_648 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_631

@[reducible] noncomputable def ec81416_5232_1_649 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_366

@[reducible] noncomputable def ec81416_5232_1_650 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_402

@[reducible] noncomputable def ec81416_5232_1_659 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_642

@[reducible] noncomputable def ec81416_5232_1_660 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_192

@[reducible] noncomputable def ec81416_5232_1_661 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_431

@[reducible] noncomputable def ec81416_5232_1_662 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_60

@[reducible] noncomputable def ec81416_5232_1_663 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_649

@[reducible] noncomputable def ec81416_5232_1_664 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_383

@[reducible] noncomputable def ec81416_5232_1_666 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_196

@[reducible] noncomputable def ec81416_5232_1_667 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_196

@[reducible] noncomputable def ec81416_5232_1_668 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_383

@[reducible] noncomputable def ec81416_5232_1_670 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_192

@[reducible] noncomputable def ec81416_5232_1_671 :
    Nat :=
  Nat.mul (nat_lit 1) ec81416_5232_1_646

@[reducible] noncomputable def ec81416_5232_1_672 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_60

@[reducible] noncomputable def ec81416_5232_1_673 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_431

@[reducible] noncomputable def ec81416_5232_1_674 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_636

@[reducible] noncomputable def ec81416_5232_1_675 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_641

@[reducible] noncomputable def ec81416_5232_1_676 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63378631225643212840774095340639)) ec81416_5232_1_644

@[reducible] noncomputable def ec81416_5232_1_677 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_415

@[reducible] noncomputable def ec81416_5232_1_678 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_664

@[reducible] noncomputable def ec81416_5232_1_679 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_141

@[reducible] noncomputable def ec81416_5232_1_680 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_141

@[reducible] noncomputable def ec81416_5232_1_681 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_449

@[reducible] noncomputable def ec81416_5232_1_682 :
    Nat :=
  Nat.add ec81416_5232_1_386 ec81416_5232_1_536

@[reducible] noncomputable def ec81416_5232_1_683 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_293

@[reducible] noncomputable def ec81416_5232_1_684 :
    Nat :=
  Nat.add ec81416_5232_1_561 ec81416_5232_1_338

@[reducible] noncomputable def ec81416_5232_1_685 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_270

@[reducible] noncomputable def ec81416_5232_1_686 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_415

@[reducible] noncomputable def ec81416_5232_1_687 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_449

@[reducible] noncomputable def ec81416_5232_1_688 :
    Nat :=
  Nat.add ec81416_5232_1_542 ec81416_5232_1_367

@[reducible] noncomputable def ec81416_5232_1_689 :
    Nat :=
  Nat.mul (nat_lit 1) ec81416_5232_1_667

@[reducible] noncomputable def ec81416_5232_1_690 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_666

@[reducible] noncomputable def ec81416_5232_1_691 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_293

@[reducible] noncomputable def ec81416_5232_1_692 :
    Nat :=
  Nat.add ec81416_5232_1_553 ec81416_5232_1_380

@[reducible] noncomputable def ec81416_5232_1_693 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_270

@[reducible] noncomputable def ec81416_5232_1_696 :
    Nat :=
  Nat.add ec81416_5232_1_432 ec81416_5232_1_524

@[reducible] noncomputable def ec81416_5232_1_697 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_463

@[reducible] noncomputable def ec81416_5232_1_698 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_463

@[reducible] noncomputable def ec81416_5232_1_699 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_357

@[reducible] noncomputable def ec81416_5232_1_700 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_370

@[reducible] noncomputable def ec81416_5232_1_701 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_357

@[reducible] noncomputable def ec81416_5232_1_702 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_451

@[reducible] noncomputable def ec81416_5232_1_703 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_370

@[reducible] noncomputable def ec81416_5232_1_704 :
    Nat :=
  Nat.add ec81416_5232_1_532 ec81416_5232_1_416

@[reducible] noncomputable def ec81416_5232_1_705 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_208

@[reducible] noncomputable def ec81416_5232_1_706 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_451

@[reducible] noncomputable def ec81416_5232_1_707 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_681

@[reducible] noncomputable def ec81416_5232_1_708 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_208

@[reducible] noncomputable def ec81416_5232_1_710 :
    Nat :=
  ec81416_5232_1_9 ec81416_5232_1_682

@[reducible] noncomputable def ec81416_5232_1_711 :
    Nat :=
  ec81416_5232_1_32 ec81416_5232_1_684

@[reducible] noncomputable def ec81416_5232_1_713 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_468

@[reducible] noncomputable def ec81416_5232_1_714 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_267

@[reducible] noncomputable def ec81416_5232_1_715 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_391

@[reducible] noncomputable def ec81416_5232_1_716 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_391

@[reducible] noncomputable def ec81416_5232_1_717 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_267

@[reducible] noncomputable def ec81416_5232_1_718 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_390

@[reducible] noncomputable def ec81416_5232_1_719 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_461

@[reducible] noncomputable def ec81416_5232_1_720 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_390

@[reducible] noncomputable def ec81416_5232_1_721 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_461

@[reducible] noncomputable def ec81416_5232_1_723 :
    Nat :=
  Nat.add ec81416_5232_1_562 ec81416_5232_1_408

@[reducible] noncomputable def ec81416_5232_1_724 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_697

@[reducible] noncomputable def ec81416_5232_1_725 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_468

@[reducible] noncomputable def ec81416_5232_1_731 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249)) ec81416_5232_1_696

@[reducible] noncomputable def ec81416_5232_1_732 :
    Nat :=
  ec81416_5232_1_6 ec81416_5232_1_704

@[reducible] noncomputable def ec81416_5232_1_735 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_721

@[reducible] noncomputable def ec81416_5232_1_736 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_714

@[reducible] noncomputable def ec81416_5232_1_737 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_429

@[reducible] noncomputable def ec81416_5232_1_738 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_433

@[reducible] noncomputable def ec81416_5232_1_739 :
    Nat :=
  Nat.add ec81416_5232_1_437 ec81416_5232_1_563

@[reducible] noncomputable def ec81416_5232_1_740 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_433

@[reducible] noncomputable def ec81416_5232_1_741 :
    Nat :=
  ec81416_5232_1_503 ec81416_5232_1_486

@[reducible] noncomputable def ec81416_5232_1_742 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_475

@[reducible] noncomputable def ec81416_5232_1_743 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_335

@[reducible] noncomputable def ec81416_5232_1_745 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_335

@[reducible] noncomputable def ec81416_5232_1_746 :
    Nat :=
  ec81416_5232_1_506 ec81416_5232_1_486

@[reducible] noncomputable def ec81416_5232_1_747 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_429

@[reducible] noncomputable def ec81416_5232_1_748 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_475

@[reducible] noncomputable def ec81416_5232_1_749 :
    Nat :=
  Nat.add ec81416_5232_1_409 ec81416_5232_1_595

@[reducible] noncomputable def ec81416_5232_1_750 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_5232_1_740

@[reducible] noncomputable def ec81416_5232_1_751 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_5232_1_745

@[reducible] noncomputable def ec81416_5232_1_752 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_388

@[reducible] noncomputable def ec81416_5232_1_753 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_5232_1_747

@[reducible] noncomputable def ec81416_5232_1_754 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_482

@[reducible] noncomputable def ec81416_5232_1_755 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_482

@[reducible] noncomputable def ec81416_5232_1_756 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_452

@[reducible] noncomputable def ec81416_5232_1_757 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_448

@[reducible] noncomputable def ec81416_5232_1_759 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_452

@[reducible] noncomputable def ec81416_5232_1_760 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_388

@[reducible] noncomputable def ec81416_5232_1_761 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_746

@[reducible] noncomputable def ec81416_5232_1_762 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_448

@[reducible] noncomputable def ec81416_5232_1_764 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_459

@[reducible] noncomputable def ec81416_5232_1_765 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_417

@[reducible] noncomputable def ec81416_5232_1_768 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_760

@[reducible] noncomputable def ec81416_5232_1_769 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_459

@[reducible] noncomputable def ec81416_5232_1_770 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_458

@[reducible] noncomputable def ec81416_5232_1_771 :
    Nat :=
  ec81416_5232_1_519 ec81416_5232_1_498

@[reducible] noncomputable def ec81416_5232_1_773 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_458

@[reducible] noncomputable def ec81416_5232_1_775 :
    Nat :=
  ec81416_5232_1_517 ec81416_5232_1_498

@[reducible] noncomputable def ec81416_5232_1_776 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_417

@[reducible] noncomputable def ec81416_5232_1_779 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_477

@[reducible] noncomputable def ec81416_5232_1_780 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_770

@[reducible] noncomputable def ec81416_5232_1_781 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_474

@[reducible] noncomputable def ec81416_5232_1_782 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_477

@[reducible] noncomputable def ec81416_5232_1_783 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_438

@[reducible] noncomputable def ec81416_5232_1_784 :
    Nat :=
  Nat.mul (nat_lit 65536) ec81416_5232_1_764

@[reducible] noncomputable def ec81416_5232_1_785 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_438

@[reducible] noncomputable def ec81416_5232_1_786 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_474

@[reducible] noncomputable def ec81416_5232_1_787 :
    Nat :=
  Nat.mul (nat_lit 100) ec81416_5232_1_775

@[reducible] noncomputable def ec81416_5232_1_788 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_485

@[reducible] noncomputable def ec81416_5232_1_789 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_485

@[reducible] noncomputable def ec81416_5232_1_790 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_481

@[reducible] noncomputable def ec81416_5232_1_791 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_481

@[reducible] noncomputable def ec81416_5232_1_792 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_456

@[reducible] noncomputable def ec81416_5232_1_793 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_456

@[reducible] noncomputable def ec81416_5232_1_794 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_497

@[reducible] noncomputable def ec81416_5232_1_795 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_469

@[reducible] noncomputable def ec81416_5232_1_796 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_494

@[reducible] noncomputable def ec81416_5232_1_797 :
    Nat :=
  Nat.add (nat_lit 0) ec81416_5232_1_792

@[reducible] noncomputable def ec81416_5232_1_798 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_469

@[reducible] noncomputable def ec81416_5232_1_799 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_497

@[reducible] noncomputable def ec81416_5232_1_800 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_494

@[reducible] noncomputable def ec81416_5232_1_802 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_489

@[reducible] noncomputable def ec81416_5232_1_803 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_509

@[reducible] noncomputable def ec81416_5232_1_804 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_489

@[reducible] noncomputable def ec81416_5232_1_805 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_509

@[reducible] noncomputable def ec81416_5232_1_806 :
    Nat :=
  Nat.add ec81416_5232_1_543 ec81416_5232_1_521

@[reducible] noncomputable def ec81416_5232_1_807 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_516

@[reducible] noncomputable def ec81416_5232_1_808 :
    Nat :=
  Nat.add ec81416_5232_1_547 ec81416_5232_1_522

@[reducible] noncomputable def ec81416_5232_1_809 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_516

@[reducible] noncomputable def ec81416_5232_1_810 :
    Nat :=
  ec81416_5232_1_12 ec81416_5232_1_797

@[reducible] noncomputable def ec81416_5232_1_812 :
    Nat :=
  Nat.add ec81416_5232_1_569 ec81416_5232_1_522

@[reducible] noncomputable def ec81416_5232_1_813 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_533

@[reducible] noncomputable def ec81416_5232_1_814 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_496

@[reducible] noncomputable def ec81416_5232_1_815 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_496

@[reducible] noncomputable def ec81416_5232_1_816 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_533

@[reducible] noncomputable def ec81416_5232_1_817 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_523

@[reducible] noncomputable def ec81416_5232_1_818 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_523

@[reducible] noncomputable def ec81416_5232_1_819 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 73794857594186104831)) ec81416_5232_1_806

@[reducible] noncomputable def ec81416_5232_1_820 :
    Nat :=
  Nat.add ec81416_5232_1_502 ec81416_5232_1_602

@[reducible] noncomputable def ec81416_5232_1_821 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_813

@[reducible] noncomputable def ec81416_5232_1_822 :
    Nat :=
  Nat.add ec81416_5232_1_571 ec81416_5232_1_554

@[reducible] noncomputable def ec81416_5232_1_823 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_511

@[reducible] noncomputable def ec81416_5232_1_824 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_511

@[reducible] noncomputable def ec81416_5232_1_825 :
    Nat :=
  ec81416_5232_1_584 ec81416_5232_1_558

@[reducible] noncomputable def ec81416_5232_1_826 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_817

@[reducible] noncomputable def ec81416_5232_1_827 :
    Nat :=
  ec81416_5232_1_580 ec81416_5232_1_558

@[reducible] noncomputable def ec81416_5232_1_828 :
    Nat :=
  Nat.add ec81416_5232_1_570 ec81416_5232_1_556

@[reducible] noncomputable def ec81416_5232_1_829 :
    Nat :=
  ec81416_5232_1_579 ec81416_5232_1_551

@[reducible] noncomputable def ec81416_5232_1_830 :
    Nat :=
  ec81416_5232_1_583 ec81416_5232_1_551

@[reducible] noncomputable def ec81416_5232_1_831 :
    Nat :=
  Nat.add ec81416_5232_1_591 ec81416_5232_1_554

@[reducible] noncomputable def ec81416_5232_1_832 :
    Nat :=
  Nat.add ec81416_5232_1_599 ec81416_5232_1_544

@[reducible] noncomputable def ec81416_5232_1_833 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_527

@[reducible] noncomputable def ec81416_5232_1_834 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_527

@[reducible] noncomputable def ec81416_5232_1_835 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7881299347898367)) ec81416_5232_1_828

@[reducible] noncomputable def ec81416_5232_1_836 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_560

@[reducible] noncomputable def ec81416_5232_1_837 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec81416_5232_1_834

@[reducible] noncomputable def ec81416_5232_1_840 :
    Nat :=
  Nat.add ec81416_5232_1_604 ec81416_5232_1_554

@[reducible] noncomputable def ec81416_5232_1_842 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_560

@[reducible] noncomputable def ec81416_5232_1_844 :
    Nat :=
  Nat.mul (nat_lit 2) ec81416_5232_1_836

@[reducible] noncomputable def ec81416_5232_1_845 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_576

@[reducible] noncomputable def ec81416_5232_1_846 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_576

@[reducible] noncomputable def ec81416_5232_1_847 :
    Nat :=
  Nat.add ec81416_5232_1_661 ec81416_5232_1_522

@[reducible] noncomputable def ec81416_5232_1_848 :
    Nat :=
  ec81416_5232_1_621 ec81416_5232_1_587

@[reducible] noncomputable def ec81416_5232_1_849 :
    Nat :=
  Nat.add ec81416_5232_1_628 ec81416_5232_1_568

@[reducible] noncomputable def ec81416_5232_1_850 :
    Nat :=
  Nat.add ec81416_5232_1_512 ec81416_5232_1_692

@[reducible] noncomputable def ec81416_5232_1_851 :
    Nat :=
  ec81416_5232_1_620 ec81416_5232_1_587

@[reducible] noncomputable def ec81416_5232_1_852 :
    Nat :=
  Nat.add ec81416_5232_1_526 ec81416_5232_1_661

@[reducible] noncomputable def ec81416_5232_1_853 :
    Nat :=
  Nat.add ec81416_5232_1_603 ec81416_5232_1_618

@[reducible] noncomputable def ec81416_5232_1_854 :
    Nat :=
  Nat.add ec81416_5232_1_534 ec81416_5232_1_688

@[reducible] noncomputable def ec81416_5232_1_855 :
    Nat :=
  Nat.add ec81416_5232_1_577 ec81416_5232_1_650

@[reducible] noncomputable def ec81416_5232_1_856 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7378585039493134745574)) ec81416_5232_1_852

@[reducible] noncomputable def ec81416_5232_1_857 :
    Nat :=
  Nat.add ec81416_5232_1_698 ec81416_5232_1_522

@[reducible] noncomputable def ec81416_5232_1_858 :
    Nat :=
  Nat.add ec81416_5232_1_615 ec81416_5232_1_624

@[reducible] noncomputable def ec81416_5232_1_859 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 107374182399)) ec81416_5232_1_855

@[reducible] noncomputable def ec81416_5232_1_860 :
    Nat :=
  Nat.add ec81416_5232_1_559 ec81416_5232_1_702

@[reducible] noncomputable def ec81416_5232_1_861 :
    Nat :=
  Nat.add ec81416_5232_1_541 ec81416_5232_1_710

@[reducible] noncomputable def ec81416_5232_1_862 :
    Nat :=
  Nat.add ec81416_5232_1_702 ec81416_5232_1_554

@[reducible] noncomputable def ec81416_5232_1_863 :
    Nat :=
  Nat.add ec81416_5232_1_549 ec81416_5232_1_711

@[reducible] noncomputable def ec81416_5232_1_864 :
    Nat :=
  Nat.add ec81416_5232_1_613 ec81416_5232_1_671

@[reducible] noncomputable def ec81416_5232_1_865 :
    Nat :=
  Nat.add ec81416_5232_1_725 ec81416_5232_1_557

@[reducible] noncomputable def ec81416_5232_1_866 :
    Nat :=
  Nat.add ec81416_5232_1_674 ec81416_5232_1_611

@[reducible] noncomputable def ec81416_5232_1_867 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 788129934789836624)) ec81416_5232_1_860

@[reducible] noncomputable def ec81416_5232_1_868 :
    Nat :=
  Nat.add ec81416_5232_1_625 ec81416_5232_1_670

@[reducible] noncomputable def ec81416_5232_1_869 :
    Nat :=
  Nat.add ec81416_5232_1_612 ec81416_5232_1_686

@[reducible] noncomputable def ec81416_5232_1_870 :
    Nat :=
  Nat.add ec81416_5232_1_690 ec81416_5232_1_610

@[reducible] noncomputable def ec81416_5232_1_871 :
    Nat :=
  Nat.add ec81416_5232_1_566 ec81416_5232_1_732

@[reducible] noncomputable def ec81416_5232_1_872 :
    Nat :=
  ec81416_5232_1_18 ec81416_5232_1_866

@[reducible] noncomputable def ec81416_5232_1_873 :
    Nat :=
  Nat.add ec81416_5232_1_581 ec81416_5232_1_731

@[reducible] noncomputable def ec81416_5232_1_874 :
    Nat :=
  Nat.add ec81416_5232_1_662 ec81416_5232_1_648

@[reducible] noncomputable def ec81416_5232_1_875 :
    Nat :=
  Nat.add ec81416_5232_1_675 ec81416_5232_1_647

@[reducible] noncomputable def ec81416_5232_1_876 :
    Nat :=
  Nat.add ec81416_5232_1_640 ec81416_5232_1_668

@[reducible] noncomputable def ec81416_5232_1_877 :
    Nat :=
  Nat.add ec81416_5232_1_632 ec81416_5232_1_689

@[reducible] noncomputable def ec81416_5232_1_878 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_868

@[reducible] noncomputable def ec81416_5232_1_879 :
    Nat :=
  ec81416_5232_1_18 ec81416_5232_1_870

@[reducible] noncomputable def ec81416_5232_1_880 :
    Nat :=
  ec81416_5232_1_11 ec81416_5232_1_869

@[reducible] noncomputable def ec81416_5232_1_881 :
    Nat :=
  Nat.add ec81416_5232_1_639 ec81416_5232_1_687

@[reducible] noncomputable def ec81416_5232_1_883 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 262127)) ec81416_5232_1_875

@[reducible] noncomputable def ec81416_5232_1_884 :
    Nat :=
  Nat.add ec81416_5232_1_738 ec81416_5232_1_618

@[reducible] noncomputable def ec81416_5232_1_885 :
    Nat :=
  Nat.add ec81416_5232_1_737 ec81416_5232_1_609

@[reducible] noncomputable def ec81416_5232_1_886 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 107375820799)) ec81416_5232_1_881

@[reducible] noncomputable def ec81416_5232_1_887 :
    Nat :=
  Nat.add ec81416_5232_1_724 ec81416_5232_1_650

@[reducible] noncomputable def ec81416_5232_1_888 :
    Nat :=
  Nat.add ec81416_5232_1_574 ec81416_5232_1_787

@[reducible] noncomputable def ec81416_5232_1_889 :
    Nat :=
  Nat.add ec81416_5232_1_608 ec81416_5232_1_769

@[reducible] noncomputable def ec81416_5232_1_890 :
    Nat :=
  Nat.add ec81416_5232_1_616 ec81416_5232_1_773

@[reducible] noncomputable def ec81416_5232_1_891 :
    Nat :=
  Nat.add ec81416_5232_1_743 ec81416_5232_1_648

@[reducible] noncomputable def ec81416_5232_1_892 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 838860799)) ec81416_5232_1_888

@[reducible] noncomputable def ec81416_5232_1_893 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638399)) ec81416_5232_1_887

@[reducible] noncomputable def ec81416_5232_1_894 :
    Nat :=
  Nat.add ec81416_5232_1_677 ec81416_5232_1_719

@[reducible] noncomputable def ec81416_5232_1_895 :
    Nat :=
  Nat.add ec81416_5232_1_759 ec81416_5232_1_646

@[reducible] noncomputable def ec81416_5232_1_896 :
    Nat :=
  Nat.add ec81416_5232_1_741 ec81416_5232_1_661

@[reducible] noncomputable def ec81416_5232_1_897 :
    Nat :=
  Nat.add ec81416_5232_1_643 ec81416_5232_1_752

@[reducible] noncomputable def ec81416_5232_1_898 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3435972198399)) ec81416_5232_1_890

@[reducible] noncomputable def ec81416_5232_1_899 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2576978739199)) ec81416_5232_1_889

@[reducible] noncomputable def ec81416_5232_1_900 :
    Nat :=
  Nat.add ec81416_5232_1_693 ec81416_5232_1_738

@[reducible] noncomputable def ec81416_5232_1_904 :
    Nat :=
  Nat.add ec81416_5232_1_757 ec81416_5232_1_667

@[reducible] noncomputable def ec81416_5232_1_907 :
    Nat :=
  Nat.add ec81416_5232_1_765 ec81416_5232_1_645

@[reducible] noncomputable def ec81416_5232_1_908 :
    Nat :=
  Nat.add ec81416_5232_1_691 ec81416_5232_1_737

@[reducible] noncomputable def ec81416_5232_1_909 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_895

@[reducible] noncomputable def ec81416_5232_1_912 :
    Nat :=
  ec81416_5232_1_11 ec81416_5232_1_894

@[reducible] noncomputable def ec81416_5232_1_913 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3435762483199)) ec81416_5232_1_897

@[reducible] noncomputable def ec81416_5232_1_914 :
    Nat :=
  Nat.add ec81416_5232_1_705 ec81416_5232_1_743

@[reducible] noncomputable def ec81416_5232_1_915 :
    Nat :=
  Nat.add ec81416_5232_1_564 ec81416_5232_1_819

@[reducible] noncomputable def ec81416_5232_1_916 :
    Nat :=
  Nat.add ec81416_5232_1_788 ec81416_5232_1_626

@[reducible] noncomputable def ec81416_5232_1_917 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_904

@[reducible] noncomputable def ec81416_5232_1_918 :
    Nat :=
  ec81416_5232_1_38 ec81416_5232_1_908

@[reducible] noncomputable def ec81416_5232_1_919 :
    Nat :=
  ec81416_5232_1_38 ec81416_5232_1_900

@[reducible] noncomputable def ec81416_5232_1_920 :
    Nat :=
  ec81416_5232_1_12 ec81416_5232_1_907

@[reducible] noncomputable def ec81416_5232_1_921 :
    Nat :=
  Nat.add ec81416_5232_1_790 ec81416_5232_1_637

@[reducible] noncomputable def ec81416_5232_1_922 :
    Nat :=
  ec81416_5232_1_38 ec81416_5232_1_914

@[reducible] noncomputable def ec81416_5232_1_923 :
    Nat :=
  Nat.add ec81416_5232_1_623 ec81416_5232_1_808

@[reducible] noncomputable def ec81416_5232_1_924 :
    Nat :=
  Nat.add ec81416_5232_1_786 ec81416_5232_1_700

@[reducible] noncomputable def ec81416_5232_1_925 :
    Nat :=
  Nat.add ec81416_5232_1_779 ec81416_5232_1_699

@[reducible] noncomputable def ec81416_5232_1_926 :
    Nat :=
  Nat.add ec81416_5232_1_742 ec81416_5232_1_754

@[reducible] noncomputable def ec81416_5232_1_927 :
    Nat :=
  ec81416_5232_1_30 ec81416_5232_1_923

@[reducible] noncomputable def ec81416_5232_1_928 :
    Nat :=
  Nat.add ec81416_5232_1_638 ec81416_5232_1_812

@[reducible] noncomputable def ec81416_5232_1_929 :
    Nat :=
  Nat.add ec81416_5232_1_771 ec81416_5232_1_748

@[reducible] noncomputable def ec81416_5232_1_930 :
    Nat :=
  Nat.add ec81416_5232_1_627 ec81416_5232_1_822

@[reducible] noncomputable def ec81416_5232_1_931 :
    Nat :=
  Nat.add ec81416_5232_1_798 ec81416_5232_1_679

@[reducible] noncomputable def ec81416_5232_1_932 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_924

@[reducible] noncomputable def ec81416_5232_1_933 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_925

@[reducible] noncomputable def ec81416_5232_1_934 :
    Nat :=
  ec81416_5232_1_14 ec81416_5232_1_926

@[reducible] noncomputable def ec81416_5232_1_935 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 183500799)) ec81416_5232_1_930

@[reducible] noncomputable def ec81416_5232_1_936 :
    Nat :=
  ec81416_5232_1_14 ec81416_5232_1_929

@[reducible] noncomputable def ec81416_5232_1_937 :
    Nat :=
  ec81416_5232_1_30 ec81416_5232_1_928

@[reducible] noncomputable def ec81416_5232_1_938 :
    Nat :=
  ec81416_5232_1_12 ec81416_5232_1_931

@[reducible] noncomputable def ec81416_5232_1_939 :
    Nat :=
  Nat.add ec81416_5232_1_807 ec81416_5232_1_720

@[reducible] noncomputable def ec81416_5232_1_940 :
    Nat :=
  Nat.add ec81416_5232_1_826 ec81416_5232_1_685

@[reducible] noncomputable def ec81416_5232_1_941 :
    Nat :=
  Nat.add ec81416_5232_1_821 ec81416_5232_1_683

@[reducible] noncomputable def ec81416_5232_1_942 :
    Nat :=
  Nat.add ec81416_5232_1_673 ec81416_5232_1_832

@[reducible] noncomputable def ec81416_5232_1_943 :
    Nat :=
  Nat.add ec81416_5232_1_805 ec81416_5232_1_715

@[reducible] noncomputable def ec81416_5232_1_944 :
    Nat :=
  Nat.add ec81416_5232_1_663 ec81416_5232_1_831

@[reducible] noncomputable def ec81416_5232_1_945 :
    Nat :=
  Nat.add ec81416_5232_1_753 ec81416_5232_1_800

@[reducible] noncomputable def ec81416_5232_1_946 :
    Nat :=
  Nat.add ec81416_5232_1_592 ec81416_5232_1_858

@[reducible] noncomputable def ec81416_5232_1_947 :
    Nat :=
  Nat.add ec81416_5232_1_750 ec81416_5232_1_794

@[reducible] noncomputable def ec81416_5232_1_948 :
    Nat :=
  ec81416_5232_1_38 ec81416_5232_1_941

@[reducible] noncomputable def ec81416_5232_1_949 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_939

@[reducible] noncomputable def ec81416_5232_1_950 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_943

@[reducible] noncomputable def ec81416_5232_1_951 :
    Nat :=
  ec81416_5232_1_38 ec81416_5232_1_940

@[reducible] noncomputable def ec81416_5232_1_952 :
    Nat :=
  ec81416_5232_1_24 ec81416_5232_1_944

@[reducible] noncomputable def ec81416_5232_1_953 :
    Nat :=
  ec81416_5232_1_15 ec81416_5232_1_942

@[reducible] noncomputable def ec81416_5232_1_954 :
    Nat :=
  Nat.add ec81416_5232_1_793 ec81416_5232_1_783

@[reducible] noncomputable def ec81416_5232_1_955 :
    Nat :=
  Nat.add ec81416_5232_1_567 ec81416_5232_1_865

@[reducible] noncomputable def ec81416_5232_1_956 :
    Nat :=
  Nat.add ec81416_5232_1_678 ec81416_5232_1_840

@[reducible] noncomputable def ec81416_5232_1_957 :
    Nat :=
  Nat.add ec81416_5232_1_824 ec81416_5232_1_717

@[reducible] noncomputable def ec81416_5232_1_958 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_945

@[reducible] noncomputable def ec81416_5232_1_959 :
    Nat :=
  ec81416_5232_1_15 ec81416_5232_1_946

@[reducible] noncomputable def ec81416_5232_1_960 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_947

@[reducible] noncomputable def ec81416_5232_1_961 :
    Nat :=
  Nat.add ec81416_5232_1_751 ec81416_5232_1_815

@[reducible] noncomputable def ec81416_5232_1_962 :
    Nat :=
  Nat.add ec81416_5232_1_837 ec81416_5232_1_708

@[reducible] noncomputable def ec81416_5232_1_965 :
    Nat :=
  ec81416_5232_1_12 ec81416_5232_1_954

@[reducible] noncomputable def ec81416_5232_1_966 :
    Nat :=
  ec81416_5232_1_30 ec81416_5232_1_955

@[reducible] noncomputable def ec81416_5232_1_967 :
    Nat :=
  ec81416_5232_1_24 ec81416_5232_1_956

@[reducible] noncomputable def ec81416_5232_1_968 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_957

@[reducible] noncomputable def ec81416_5232_1_969 :
    Nat :=
  Nat.add ec81416_5232_1_827 ec81416_5232_1_756

@[reducible] noncomputable def ec81416_5232_1_970 :
    Nat :=
  Nat.add ec81416_5232_1_829 ec81416_5232_1_762

@[reducible] noncomputable def ec81416_5232_1_971 :
    Nat :=
  Nat.add ec81416_5232_1_789 ec81416_5232_1_796

@[reducible] noncomputable def ec81416_5232_1_972 :
    Nat :=
  Nat.add ec81416_5232_1_791 ec81416_5232_1_799

@[reducible] noncomputable def ec81416_5232_1_973 :
    Nat :=
  Nat.add ec81416_5232_1_659 ec81416_5232_1_853

@[reducible] noncomputable def ec81416_5232_1_974 :
    Nat :=
  Nat.add ec81416_5232_1_785 ec81416_5232_1_804

@[reducible] noncomputable def ec81416_5232_1_975 :
    Nat :=
  ec81416_5232_1_12 ec81416_5232_1_961

@[reducible] noncomputable def ec81416_5232_1_976 :
    Nat :=
  ec81416_5232_1_38 ec81416_5232_1_962

@[reducible] noncomputable def ec81416_5232_1_977 :
    Nat :=
  Nat.add ec81416_5232_1_706 ec81416_5232_1_849

@[reducible] noncomputable def ec81416_5232_1_978 :
    Nat :=
  Nat.add ec81416_5232_1_707 ec81416_5232_1_847

@[reducible] noncomputable def ec81416_5232_1_979 :
    Nat :=
  ec81416_5232_1_39 ec81416_5232_1_973

@[reducible] noncomputable def ec81416_5232_1_980 :
    Nat :=
  ec81416_5232_1_12 ec81416_5232_1_974

@[reducible] noncomputable def ec81416_5232_1_981 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1638424)) ec81416_5232_1_978

@[reducible] noncomputable def ec81416_5232_1_982 :
    Nat :=
  ec81416_5232_1_37 ec81416_5232_1_977

@[reducible] noncomputable def ec81416_5232_1_983 :
    Nat :=
  Nat.add ec81416_5232_1_629 ec81416_5232_1_876

@[reducible] noncomputable def ec81416_5232_1_984 :
    Nat :=
  Nat.add ec81416_5232_1_836 ec81416_5232_1_776

@[reducible] noncomputable def ec81416_5232_1_985 :
    Nat :=
  Nat.add ec81416_5232_1_802 ec81416_5232_1_814

@[reducible] noncomputable def ec81416_5232_1_986 :
    Nat :=
  ec81416_5232_1_37 ec81416_5232_1_983

@[reducible] noncomputable def ec81416_5232_1_987 :
    Nat :=
  Nat.add ec81416_5232_1_718 ec81416_5232_1_864

@[reducible] noncomputable def ec81416_5232_1_988 :
    Nat :=
  Nat.add ec81416_5232_1_818 ec81416_5232_1_830

@[reducible] noncomputable def ec81416_5232_1_989 :
    Nat :=
  Nat.add ec81416_5232_1_816 ec81416_5232_1_825

@[reducible] noncomputable def ec81416_5232_1_990 :
    Nat :=
  Nat.add ec81416_5232_1_735 ec81416_5232_1_862

@[reducible] noncomputable def ec81416_5232_1_991 :
    Nat :=
  Nat.add ec81416_5232_1_761 ec81416_5232_1_857

@[reducible] noncomputable def ec81416_5232_1_992 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 174)) ec81416_5232_1_990

@[reducible] noncomputable def ec81416_5232_1_993 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1717986918399)) ec81416_5232_1_991

@[reducible] noncomputable def ec81416_5232_1_994 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_987

@[reducible] noncomputable def ec81416_5232_1_995 :
    Nat :=
  Nat.add ec81416_5232_1_716 ec81416_5232_1_877

@[reducible] noncomputable def ec81416_5232_1_996 :
    Nat :=
  Nat.add ec81416_5232_1_614 ec81416_5232_1_916

@[reducible] noncomputable def ec81416_5232_1_997 :
    Nat :=
  Nat.add ec81416_5232_1_736 ec81416_5232_1_874

@[reducible] noncomputable def ec81416_5232_1_998 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_995

@[reducible] noncomputable def ec81416_5232_1_999 :
    Nat :=
  Nat.add ec81416_5232_1_833 ec81416_5232_1_842

@[reducible] noncomputable def ec81416_5232_1_1000 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_996

@[reducible] noncomputable def ec81416_5232_1_1001 :
    Nat :=
  ec81416_5232_1_39 ec81416_5232_1_997

@[reducible] noncomputable def ec81416_5232_1_1002 :
    Nat :=
  Nat.add ec81416_5232_1_918 ec81416_5232_1_634

@[reducible] noncomputable def ec81416_5232_1_1003 :
    Nat :=
  Nat.add ec81416_5232_1_622 ec81416_5232_1_921

@[reducible] noncomputable def ec81416_5232_1_1004 :
    Nat :=
  Nat.add ec81416_5232_1_919 ec81416_5232_1_635

@[reducible] noncomputable def ec81416_5232_1_1005 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_1003

@[reducible] noncomputable def ec81416_5232_1_1008 :
    Nat :=
  Nat.add ec81416_5232_1_713 ec81416_5232_1_896

@[reducible] noncomputable def ec81416_5232_1_1009 :
    Nat :=
  Nat.add ec81416_5232_1_784 ec81416_5232_1_885

@[reducible] noncomputable def ec81416_5232_1_1010 :
    Nat :=
  Nat.add ec81416_5232_1_846 ec81416_5232_1_851

@[reducible] noncomputable def ec81416_5232_1_1011 :
    Nat :=
  Nat.add ec81416_5232_1_848 ec81416_5232_1_844

@[reducible] noncomputable def ec81416_5232_1_1012 :
    Nat :=
  Nat.add ec81416_5232_1_780 ec81416_5232_1_884

@[reducible] noncomputable def ec81416_5232_1_1013 :
    Nat :=
  Nat.add ec81416_5232_1_922 ec81416_5232_1_676

@[reducible] noncomputable def ec81416_5232_1_1014 :
    Nat :=
  ec81416_5232_1_30 ec81416_5232_1_1008

@[reducible] noncomputable def ec81416_5232_1_1015 :
    Nat :=
  Nat.add ec81416_5232_1_768 ec81416_5232_1_891

@[reducible] noncomputable def ec81416_5232_1_1016 :
    Nat :=
  ec81416_5232_1_16 ec81416_5232_1_1011

@[reducible] noncomputable def ec81416_5232_1_1017 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 52428774)) ec81416_5232_1_1012

@[reducible] noncomputable def ec81416_5232_1_1018 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 39321574)) ec81416_5232_1_1009

@[reducible] noncomputable def ec81416_5232_1_1019 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 52425574)) ec81416_5232_1_1015

@[reducible] noncomputable def ec81416_5232_1_1021 :
    Nat :=
  Nat.add ec81416_5232_1_703 ec81416_5232_1_969

@[reducible] noncomputable def ec81416_5232_1_1022 :
    Nat :=
  Nat.add ec81416_5232_1_701 ec81416_5232_1_970

@[reducible] noncomputable def ec81416_5232_1_1023 :
    Nat :=
  Nat.add ec81416_5232_1_886 ec81416_5232_1_859

@[reducible] noncomputable def ec81416_5232_1_1024 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_1022

@[reducible] noncomputable def ec81416_5232_1_1025 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_1021

@[reducible] noncomputable def ec81416_5232_1_1026 :
    Nat :=
  Nat.add ec81416_5232_1_680 ec81416_5232_1_984

@[reducible] noncomputable def ec81416_5232_1_1027 :
    Nat :=
  ec81416_5232_1_12 ec81416_5232_1_1026

@[reducible] noncomputable def ec81416_5232_1_1028 :
    Nat :=
  Nat.add ec81416_5232_1_972 ec81416_5232_1_782

@[reducible] noncomputable def ec81416_5232_1_1029 :
    Nat :=
  Nat.add ec81416_5232_1_971 ec81416_5232_1_781

@[reducible] noncomputable def ec81416_5232_1_1030 :
    Nat :=
  Nat.add ec81416_5232_1_835 ec81416_5232_1_936

@[reducible] noncomputable def ec81416_5232_1_1031 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_1028

@[reducible] noncomputable def ec81416_5232_1_1032 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_1029

@[reducible] noncomputable def ec81416_5232_1_1033 :
    Nat :=
  Nat.add ec81416_5232_1_892 ec81416_5232_1_880

@[reducible] noncomputable def ec81416_5232_1_1034 :
    Nat :=
  Nat.add ec81416_5232_1_878 ec81416_5232_1_909

@[reducible] noncomputable def ec81416_5232_1_1035 :
    Nat :=
  Nat.add ec81416_5232_1_985 ec81416_5232_1_795

@[reducible] noncomputable def ec81416_5232_1_1036 :
    Nat :=
  Nat.add ec81416_5232_1_672 ec81416_5232_1_1010

@[reducible] noncomputable def ec81416_5232_1_1037 :
    Nat :=
  ec81416_5232_1_12 ec81416_5232_1_1035

@[reducible] noncomputable def ec81416_5232_1_1038 :
    Nat :=
  ec81416_5232_1_16 ec81416_5232_1_1036

@[reducible] noncomputable def ec81416_5232_1_1039 :
    Nat :=
  Nat.add ec81416_5232_1_893 ec81416_5232_1_915

@[reducible] noncomputable def ec81416_5232_1_1040 :
    Nat :=
  Nat.add ec81416_5232_1_989 ec81416_5232_1_809

@[reducible] noncomputable def ec81416_5232_1_1041 :
    Nat :=
  Nat.add ec81416_5232_1_988 ec81416_5232_1_803

@[reducible] noncomputable def ec81416_5232_1_1042 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_1040

@[reducible] noncomputable def ec81416_5232_1_1043 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_1041

@[reducible] noncomputable def ec81416_5232_1_1045 :
    Nat :=
  Nat.add ec81416_5232_1_872 ec81416_5232_1_958

@[reducible] noncomputable def ec81416_5232_1_1046 :
    Nat :=
  Nat.add ec81416_5232_1_867 ec81416_5232_1_967

@[reducible] noncomputable def ec81416_5232_1_1047 :
    Nat :=
  Nat.add ec81416_5232_1_879 ec81416_5232_1_960

@[reducible] noncomputable def ec81416_5232_1_1048 :
    Nat :=
  Nat.add ec81416_5232_1_999 ec81416_5232_1_823

@[reducible] noncomputable def ec81416_5232_1_1049 :
    Nat :=
  Nat.add ec81416_5232_1_912 ec81416_5232_1_934

@[reducible] noncomputable def ec81416_5232_1_1050 :
    Nat :=
  ec81416_5232_1_47 ec81416_5232_1_1048

@[reducible] noncomputable def ec81416_5232_1_1052 :
    Nat :=
  Nat.add ec81416_5232_1_883 ec81416_5232_1_980

@[reducible] noncomputable def ec81416_5232_1_1053 :
    Nat :=
  Nat.add ec81416_5232_1_582 ec81416_5232_1_1030

@[reducible] noncomputable def ec81416_5232_1_1054 :
    Nat :=
  Nat.add ec81416_5232_1_917 ec81416_5232_1_951

@[reducible] noncomputable def ec81416_5232_1_1055 :
    Nat :=
  Nat.add ec81416_5232_1_856 ec81416_5232_1_1014

@[reducible] noncomputable def ec81416_5232_1_1056 :
    Nat :=
  Nat.add ec81416_5232_1_937 ec81416_5232_1_959

@[reducible] noncomputable def ec81416_5232_1_1057 :
    Nat :=
  Nat.add ec81416_5232_1_933 ec81416_5232_1_979

@[reducible] noncomputable def ec81416_5232_1_1058 :
    Nat :=
  Nat.add ec81416_5232_1_953 ec81416_5232_1_966

@[reducible] noncomputable def ec81416_5232_1_1059 :
    Nat :=
  Nat.add ec81416_5232_1_1001 ec81416_5232_1_913

@[reducible] noncomputable def ec81416_5232_1_1060 :
    Nat :=
  Nat.add ec81416_5232_1_993 ec81416_5232_1_927

@[reducible] noncomputable def ec81416_5232_1_1062 :
    Nat :=
  Nat.add ec81416_5232_1_992 ec81416_5232_1_935

@[reducible] noncomputable def ec81416_5232_1_1063 :
    Nat :=
  Nat.add ec81416_5232_1_1016 ec81416_5232_1_920

@[reducible] noncomputable def ec81416_5232_1_1064 :
    Nat :=
  Nat.add ec81416_5232_1_986 ec81416_5232_1_982

@[reducible] noncomputable def ec81416_5232_1_1065 :
    Nat :=
  Nat.add ec81416_5232_1_948 ec81416_5232_1_1018

@[reducible] noncomputable def ec81416_5232_1_1067 :
    Nat :=
  Nat.add ec81416_5232_1_976 ec81416_5232_1_1019

@[reducible] noncomputable def ec81416_5232_1_1068 :
    Nat :=
  Nat.add ec81416_5232_1_1000 ec81416_5232_1_994

@[reducible] noncomputable def ec81416_5232_1_1070 :
    Nat :=
  Nat.add ec81416_5232_1_1005 ec81416_5232_1_998

@[reducible] noncomputable def ec81416_5232_1_1071 :
    Nat :=
  Nat.add ec81416_5232_1_1025 ec81416_5232_1_949

@[reducible] noncomputable def ec81416_5232_1_1072 :
    Nat :=
  Nat.add ec81416_5232_1_1024 ec81416_5232_1_950

@[reducible] noncomputable def ec81416_5232_1_1073 :
    Nat :=
  Nat.add ec81416_5232_1_1032 ec81416_5232_1_932

@[reducible] noncomputable def ec81416_5232_1_1074 :
    Nat :=
  Nat.add ec81416_5232_1_1042 ec81416_5232_1_899

@[reducible] noncomputable def ec81416_5232_1_1075 :
    Nat :=
  Nat.add ec81416_5232_1_1043 ec81416_5232_1_898

@[reducible] noncomputable def ec81416_5232_1_1076 :
    Nat :=
  Nat.add ec81416_5232_1_1027 ec81416_5232_1_968

@[reducible] noncomputable def ec81416_5232_1_1077 :
    Nat :=
  Nat.add ec81416_5232_1_1037 ec81416_5232_1_938

@[reducible] noncomputable def ec81416_5232_1_1078 :
    Nat :=
  Nat.add ec81416_5232_1_965 ec81416_5232_1_1038

@[reducible] noncomputable def ec81416_5232_1_1081 :
    Nat :=
  Nat.add ec81416_5232_1_1017 ec81416_5232_1_1031

@[reducible] noncomputable def ec81416_5232_1_1082 :
    Nat :=
  Nat.add ec81416_5232_1_1002 ec81416_5232_1_1045

@[reducible] noncomputable def ec81416_5232_1_1083 :
    Nat :=
  Nat.add ec81416_5232_1_1004 ec81416_5232_1_1047

@[reducible] noncomputable def ec81416_5232_1_1084 :
    Nat :=
  Nat.add ec81416_5232_1_981 ec81416_5232_1_1055

@[reducible] noncomputable def ec81416_5232_1_1085 :
    Nat :=
  Nat.add ec81416_5232_1_1013 ec81416_5232_1_1052

@[reducible] noncomputable def ec81416_5232_1_1086 :
    Nat :=
  Nat.add ec81416_5232_1_952 ec81416_5232_1_1062

@[reducible] noncomputable def ec81416_5232_1_1087 :
    Nat :=
  Nat.add ec81416_5232_1_810 ec81416_5232_1_1077

@[reducible] noncomputable def ec81416_5232_1_1088 :
    Nat :=
  Nat.add ec81416_5232_1_975 ec81416_5232_1_1063

@[reducible] noncomputable def ec81416_5232_1_1089 :
    Nat :=
  Nat.add ec81416_5232_1_1049 ec81416_5232_1_1033

@[reducible] noncomputable def ec81416_5232_1_1091 :
    Nat :=
  Nat.add ec81416_5232_1_1023 ec81416_5232_1_1060

@[reducible] noncomputable def ec81416_5232_1_1092 :
    Nat :=
  Nat.add ec81416_5232_1_1050 ec81416_5232_1_1059

@[reducible] noncomputable def ec81416_5232_1_1093 :
    Nat :=
  Nat.add ec81416_5232_1_1034 ec81416_5232_1_1065

@[reducible] noncomputable def ec81416_5232_1_1094 :
    Nat :=
  Nat.add ec81416_5232_1_1046 ec81416_5232_1_1064

@[reducible] noncomputable def ec81416_5232_1_1095 :
    Nat :=
  Nat.add ec81416_5232_1_1056 ec81416_5232_1_1058

@[reducible] noncomputable def ec81416_5232_1_1096 :
    Nat :=
  Nat.add ec81416_5232_1_1057 ec81416_5232_1_1072

@[reducible] noncomputable def ec81416_5232_1_1097 :
    Nat :=
  Nat.add ec81416_5232_1_1054 ec81416_5232_1_1081

@[reducible] noncomputable def ec81416_5232_1_1098 :
    Nat :=
  Nat.add ec81416_5232_1_1074 ec81416_5232_1_1068

@[reducible] noncomputable def ec81416_5232_1_1099 :
    Nat :=
  Nat.add ec81416_5232_1_1073 ec81416_5232_1_1071

@[reducible] noncomputable def ec81416_5232_1_1100 :
    Nat :=
  Nat.add ec81416_5232_1_1075 ec81416_5232_1_1070

@[reducible] noncomputable def ec81416_5232_1_1101 :
    Nat :=
  Nat.add ec81416_5232_1_1053 ec81416_5232_1_1089

@[reducible] noncomputable def ec81416_5232_1_1102 :
    Nat :=
  Nat.add ec81416_5232_1_1039 ec81416_5232_1_1091

@[reducible] noncomputable def ec81416_5232_1_1103 :
    Nat :=
  Nat.add ec81416_5232_1_1067 ec81416_5232_1_1087

@[reducible] noncomputable def ec81416_5232_1_1104 :
    Nat :=
  Nat.add ec81416_5232_1_1078 ec81416_5232_1_1088

@[reducible] noncomputable def ec81416_5232_1_1105 :
    Nat :=
  Nat.add ec81416_5232_1_1076 ec81416_5232_1_1092

@[reducible] noncomputable def ec81416_5232_1_1106 :
    Nat :=
  Nat.add ec81416_5232_1_1082 ec81416_5232_1_1093

@[reducible] noncomputable def ec81416_5232_1_1107 :
    Nat :=
  Nat.add ec81416_5232_1_1084 ec81416_5232_1_1095

@[reducible] noncomputable def ec81416_5232_1_1108 :
    Nat :=
  Nat.add ec81416_5232_1_1086 ec81416_5232_1_1094

@[reducible] noncomputable def ec81416_5232_1_1109 :
    Nat :=
  Nat.add ec81416_5232_1_1083 ec81416_5232_1_1097

@[reducible] noncomputable def ec81416_5232_1_1111 :
    Nat :=
  Nat.add ec81416_5232_1_1085 ec81416_5232_1_1104

@[reducible] noncomputable def ec81416_5232_1_1112 :
    Nat :=
  Nat.add ec81416_5232_1_1096 ec81416_5232_1_1100

@[reducible] noncomputable def ec81416_5232_1_1113 :
    Nat :=
  Nat.add ec81416_5232_1_1099 ec81416_5232_1_1098

@[reducible] noncomputable def ec81416_5232_1_1114 :
    Nat :=
  Nat.add ec81416_5232_1_1103 ec81416_5232_1_1105

@[reducible] noncomputable def ec81416_5232_1_1137 :
    Real → Real → Real :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1121 m)

@[reducible] noncomputable def ec81416_5232_1_1148 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_5232_1_1124 i)

@[reducible] noncomputable def ec81416_5232_1_1153 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1118 k) ec81416_5232_1_51

@[reducible] noncomputable def ec81416_5232_1_1156 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec81416_5232_1_1118 k)

@[reducible] noncomputable def ec81416_5232_1_1157 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec81416_5232_1_1118 k)

@[reducible] noncomputable def ec81416_5232_1_1159 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1124 i) ec81416_5232_1_151

@[reducible] noncomputable def ec81416_5232_1_1160 :
    Real → Real :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec81416_5232_1_1121 m)

@[reducible] noncomputable def ec81416_5232_1_1168 :
    Real → Real → Real :=
  fun (c k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_26 c) (ec81416_5232_1_1118 k)

@[reducible] noncomputable def ec81416_5232_1_1174 :
    Real → Real :=
  fun (k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5) (ec81416_5232_1_1147 k)

@[reducible] noncomputable def ec81416_5232_1_1177 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1149 i) ec81416_5232_1_151

@[reducible] noncomputable def ec81416_5232_1_1179 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_1149 i)

@[reducible] noncomputable def ec81416_5232_1_1186 :
    Nat → Real → Real :=
  fun (J : Nat) (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_99 J) (ec81416_5232_1_1149 i)

@[reducible] noncomputable def ec81416_5232_1_1192 :
    Real → Real → Real :=
  fun (i m : Real) ↦ ec81416_5232_1_1137 m (ec81416_5232_1_1151 i)

@[reducible] noncomputable def ec81416_5232_1_1193 :
    Real → Real :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1176 m) ec81416_5232_1_151

@[reducible] noncomputable def ec81416_5232_1_1201 :
    Real → Real :=
  fun (i : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_1172 i)

@[reducible] noncomputable def ec81416_5232_1_1211 :
    Real → Real :=
  fun (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec81416_5232_1_1198 m)

@[reducible] noncomputable def ec81416_5232_1_1215 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_109 D) (ec81416_5232_1_1198 m)

@[reducible] noncomputable def ec81416_5232_1_1217 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 50) (ec81416_5232_1_1206 D m)

@[reducible] noncomputable def ec81416_5232_1_1219 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1137 m (ec81416_5232_1_1185 D m)

@[reducible] noncomputable def ec81416_5232_1_1221 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1206 D m) ec81416_5232_1_467

@[reducible] noncomputable def ec81416_5232_1_1234 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1208 D m) ec81416_5232_1_467

@[reducible] noncomputable def ec81416_5232_1_1239 :
    Nat → Real → Real → Real :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_5232_1_1182 D m) (ec81416_5232_1_1147 k)

@[reducible] noncomputable def ec81416_5232_1_1284 :
    Nat → Real → Real → Real :=
  fun (D : Nat) (m k : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 25) (ec81416_5232_1_1267 D m k)

@[reducible] noncomputable def ec81416_5232_1_1768 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1217 D m

@[reducible] noncomputable def ec81416_5232_1_1779 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1208 D m

@[reducible] noncomputable def ec81416_5232_1_1780 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1219 D m

@[reducible] noncomputable def ec81416_5232_1_1782 :
    Nat → Real → Real :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1184 J i

@[reducible] noncomputable def ec81416_5232_1_1784 :
    Nat → Real → Real :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1164 J i

@[reducible] noncomputable def ec81416_5232_1_1787 :
    Real → Real → Real :=
  fun (i m : Real) ↦ ec81416_5232_1_1173 i m

@[reducible] noncomputable def ec81416_5232_1_1788 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1185 D m

@[reducible] noncomputable def ec81416_5232_1_1789 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1206 D m

@[reducible] noncomputable def ec81416_5232_1_1794 :
    Nat → Real → Real :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1186 J i

@[reducible] noncomputable def ec81416_5232_1_1803 :
    Real → Real → Real :=
  fun (c k : Real) ↦ ec81416_5232_1_1152 c k

@[reducible] noncomputable def ec81416_5232_1_1806 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1196 D m

@[reducible] noncomputable def ec81416_5232_1_1807 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1234 D m

@[reducible] noncomputable def ec81416_5232_1_1810 :
    Nat → Real → Real :=
  fun (J : Nat) (i : Real) ↦ ec81416_5232_1_1150 J i

@[reducible] noncomputable def ec81416_5232_1_1814 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1221 D m

@[reducible] noncomputable def ec81416_5232_1_1815 :
    Nat → Real → Real :=
  fun (D : Nat) (m : Real) ↦ ec81416_5232_1_1215 D m

@[reducible] noncomputable def ec81416_5232_1_1829 :
    Nat → Real → Real → Real :=
  fun (D : Nat) (m k : Real) ↦ ec81416_5232_1_1267 D m k

@[reducible] noncomputable def ec81416_6656_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec81416_6656_1_19

@[reducible] noncomputable def ec81416_6656_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_6656_1_20

@[reducible] noncomputable def ec81416_6656_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_6656_1_19

@[reducible] noncomputable def ec81416_6656_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec81416_6656_1_54

@[reducible] noncomputable def ec81416_6656_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec81416_6656_1_54

@[reducible] noncomputable def ec81416_6656_1_82 :
    Nat :=
  ec81416_6656_1_66 (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_83 :
    Nat :=
  ec81416_6656_1_71 (nat_lit 1)

@[reducible] noncomputable def ec81416_6656_1_119 :
    Nat :=
  ec81416_6656_1_71 ec81416_6656_1_7

@[reducible] noncomputable def ec81416_6656_1_122 :
    Nat :=
  Nat.mul (nat_lit 7) ec81416_6656_1_82

@[reducible] noncomputable def ec81416_6656_1_124 :
    Nat :=
  ec81416_6656_1_66 ec81416_6656_1_7

@[reducible] noncomputable def ec81416_6656_1_129 :
    Nat :=
  Nat.mul (nat_lit 7) ec81416_6656_1_83

@[reducible] noncomputable def ec81416_6656_1_135 :
    Nat :=
  ec81416_6656_1_66 ec81416_6656_1_29

@[reducible] noncomputable def ec81416_6656_1_143 :
    Nat :=
  ec81416_6656_1_71 ec81416_6656_1_29

@[reducible] noncomputable def ec81416_6656_1_149 :
    Nat :=
  Nat.mul (nat_lit 10) ec81416_6656_1_124

@[reducible] noncomputable def ec81416_6656_1_184 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec81416_6656_1_181

@[reducible] noncomputable def ec81416_6656_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec81416_6656_1_181

@[reducible] noncomputable def ec81416_6656_1_187 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec81416_6656_1_181

@[reducible] noncomputable def ec81416_6656_1_189 :
    Nat :=
  Nat.add ec81416_6656_1_135 ec81416_6656_1_119

@[reducible] noncomputable def ec81416_6656_1_190 :
    Nat :=
  Nat.add ec81416_6656_1_149 ec81416_6656_1_129

@[reducible] noncomputable def ec81416_6656_1_191 :
    Nat :=
  Nat.add ec81416_6656_1_119 ec81416_6656_1_143

@[reducible] noncomputable def ec81416_6656_1_195 :
    Nat → Nat :=
  Nat.add ec81416_6656_1_190

@[reducible] noncomputable def ec81416_6656_1_198 :
    Nat :=
  ec81416_6656_1_17 ec81416_6656_1_191

@[reducible] noncomputable def ec81416_6656_1_199 :
    Nat :=
  ec81416_6656_1_17 ec81416_6656_1_189

@[reducible] noncomputable def ec81416_6656_1_206 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec81416_6656_1_65 ec81416_6656_1_186

@[reducible] noncomputable def ec81416_6656_1_461 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec81416_6656_1_457 i) ec81416_6656_1_20

@[reducible] noncomputable def ec81416_6656_1_469 :
    Nat → Real :=
  fun (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) (ec81416_6656_1_463 i)

@[reducible] noncomputable def ec81416_6903_1_489 :
    Real → Real → Real → Real → Prop :=
  fun (r t v : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.Wide Bool.false (ec81416_6903_1_471 r t v) (nat_lit 3)

@[reducible] noncomputable def ec81416_6903_1_515 :
    Real → Real → Real → Nat → Prop :=
  fun (r t v : Real) (i : Nat) ↦ ec81416_6903_1_489 r t v (ec81416_6903_1_27 i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Marginal_ThirdRead
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Comparing a third read with the fresh context

Application of the marginal lemma. For a fresh z,
consider its three reads. Instead of the paper's choice of coordinates
(z and all-but-one shares in each list), we use redundant variables:
a tuple indexed by *all* the fresh labelings, giving coefficients for a
linear combination of those labelings. The resulting parametrization is
linear (for the shares) and surjective (unit vectors). Nothing is lost,
since pulling back a centered view along a surjective relabeling does not
change its price.
-/

noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

namespace Marginal

variable {E ι κ ν : Type} [Finite ι] [Finite κ] [Finite ν] {q e : ℕ}
local notation "G" => ZMod (q ^ e)

/-! ## Fresh labelings -/

variable (ι κ ν) in
/-- Labelings for three reads. -/
abbrev Triple (x : E → G) :=
  Shares ν (fun z : Shares κ (fun w : Shares ι x => x w.base) => x z.base.base)

local notation "A" => Triple ι κ ν ((fun z => z) : G → G)

/-- Project to a fresh labeling. -/
def fresh (x : E → G) : Triple ι κ ν x → A :=
  let f := Shares.mapBase (ι := ι) x (x := id)
  let g := Shares.mapBase (ι := κ) f (x := Shares.base)
  Shares.mapBase (ι := ν) g (x := fun z => z.base.base)

theorem share_combo {α : Type} [Fintype α] (w : α → G)
    {x : E → G} (z : α → Shares ι x) :
    ∑ᶠ i, ∑ a, (z a).part i * w a = ∑ a, x (z a).base * w a := by
  let := Fintype.ofFinite ι
  rw [finsum_eq_sum_of_fintype, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_mul, ← finsum_eq_sum_of_fintype, Shares.sum_part]

/-- Parametrize by linear combinations of labelings. -/
def combo [Fintype A] (w : A → G) : A :=
  { base :=
      { base :=
          { base := ∑ a, a.base.base.base * w a
            part := fun i => ∑ a, a.base.base.part i * w a
            sum_part := share_combo w (fun a => a.base.base) }
        part := fun j => ∑ a, a.base.part j * w a
        sum_part := share_combo w Shares.base }
    part := fun k => ∑ a, a.part k * w a
    sum_part := share_combo w (fun a => a) }

/-! ## Copying the linear shares -/

/-! ## Third read -/

end Marginal

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Bose_Gates
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local operations on taps

We bound the pressure with certain taps (held classical values, row variables,
products and sums) in terms of the pressure with just the taps needed
to produce them. We use the coefficient-level branching rule. In every
case except addition we can make deterministic requests. Addition branches
by binomial expansion.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Bose

open OAI.NumberTheory.Transcendence.Tensor Graded

-- To reduce tap-index type projections
attribute [local implicit_reducible] addTap addTaps

variable {R K L X : Type} [CommRing R] [Field K]
  (T : Bose R L X) (P : Pricing R K) (t : ℝ) (w : BoseWeight K L X)

/-! ## Single-tap formulas -/

/-- Payload series: the coefficients at fixed tap degrees.
Ignores the row part of its argument. -/
def payload (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * series P l (T.powers d.2)

/-! ## Held values -/

/-! ## Row variables -/

/-! ## Products -/

/-! ## Sums -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Bose
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Sides
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exchanging rows with taps

This file prepares the two sides of the exchange and demonstrates
the transposition identity: a mask with one tap and rows indexed by Y
turns into one row, taps indexed by Y and an exponential phase in the
weight. The coefficients agree up to legwise diagonal maps. No
positions, intercepts, absolute values etc. are needed for the
identity itself. We give formulas connecting the scores in terms
of the intercepts on both sides.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open Graded Pressure.Exchange

variable {R K L X I Y : Type} [CommRing R] [Field K]

namespace LocalData

variable {p : ℕ} (D : LocalData R K p)

/-! ## Diagonal maps -/

/-! ## Comparing arrays -/

variable [Finite X] [Fintype Y] (T : Bose R L X) (t : ℝ) (n : ℕ)
    (a : Pair) (r : Y → Pair) (b : Pair) (s : Y → Pair)
    (z : Signal R L X) (w : BoseWeight K L X)

open Bose MvPowerSeries
open OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks

-- Common factor in both arrays
def common (l : L) (d : Deg X T.I) : MvPowerSeries X K :=
  w l * D.image l (T.powers d.2)

attribute [local implicit_reducible] addTap addTaps addRows maskSide phaseSide Bose.map

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_Paired
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_finite _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.BoseInsertion.box_nonempty _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

-- The exchange happens on top of row u, with signal -u.
def base (T : Bose R L X) (A J : Pair) : Bose R L (X ⊕ Unit) :=
  (T.addRows (fun _ => A)).addTap J (Signal.var (.inr ()))

abbrev noRows : Empty → Pair := Empty.elim

-- The dummy mask. Its head tap is at dual B.
abbrev dummy {A J B : Pair} (hJ : J.b < A.b) (hB : -B.b < A.b) : Mask where
  Y := Unit
  I := Unit
  J := fun _ => Unit
  row := fun _ => A
  head := fun _ => B.dual
  side := fun _ _ => J
  head_lt := fun _ _ => hB
  side_lt := fun _ _ => hJ

end OAI.NumberTheory.ExtendedRiemannHypothesis.LocalData
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Exchange_TagPressure
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section

variable (D : LocalData R K p) (T : Bose R L X) (F : SimpleMask) (n : ℕ)

-- Swapped system, with fresh row U. Use with D.phaseWeight n.
def swapped : Bose R L (X ⊕ Unit) :=
  T.phaseSide (D.loweredDual n F.head) (fun y => D.loweredDual n (F.row y))

end

/-! ## Exchanging one member of a family of masks -/

/-! ## Induction -/

end LocalData
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Pressure_Sector_Kernel
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.Arith.instSubsingletonPPlaceRat _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Specializing the comparison lemma

The same-label kernel comparison, and repetition
(the identity kernel has only one possible source total).
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

variable {K L X I Y J : Type} [Field K] [Finite X] [Finite I] [Finite Y] [Finite J]
    {v : AbsoluteValue K ℝ} (p : PlanePrice v)

section
variable (a : Graded K L X I) (b : Graded K L Y J)
    {R : Type} [CommSemiring R] (φ : R →+* K) (hv : ∀ x, v (φ x) ≤ 1)
    (U : L → Deg X I → Deg Y J → R)
    (hl : b.label.center ≤ a.label.center)
    (hp : (a.label.center.prod (a.degreeView.prod b.degreeView)).Pure
      (fun z => U z.1 z.2.1 z.2.2))
    (hfin : ∀ l e, (Function.support (fun d => a.coeff l d * φ (U l d e))).Finite)
    (hcoeff : ∀ l e, b.coeff l e = ∑ᶠ d, a.coeff l d * φ (U l d e))
    {η : ℝ}
    (hscore : ∀ l d e, a.coeff l d * φ (U l d e) ≠ 0 → b.score e ≤ a.score d + η)

open scoped Classical in
noncomputable def simple : Transform v a b η R Unit where
  φ := φ
  hv := hv
  f := id
  B := a.label.center
  hf := le_rfl
  s := 0
  g := fun _ => ()
  hl := hl.trans le_sup_left
  U := fun l d e _ => U l d e
  hp := by
    exact hp.pull (f := fun z : L × Deg X I × Deg Y J × Unit => (z.1, z.2.1, z.2.2.1))
      (fun _ _ _ h => ⟨h.1, h.2.1, h.2.2.1⟩)
  hfin := fun l e _ => hfin l e
  hcoeff l e j := by
    rw [ite_eq_left (Subsingleton.elim ..), hcoeff, finsum_eq_single _ (⟨l, rfl⟩ : {l' // id l' = l})]
    exact fun x h => (h (Subtype.ext x.property)).elim
  hscore := fun l d e _ => hscore l d e

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_Descent
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instMonoidHomClassIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instBorelSpaceUnitsCompletion _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instMeasurableSpaceCompletion _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Global price, conditionally on the AH input

This is the ultralimit step of r:input. Choose price data over
successively larger totally imaginary number fields. Instead of an
enumeration we index by a directed set of fields; Stage construction
adapted with modifications from `OAI.NumberTheory.Transcendence.Arith.Adelic.Defs`
(its private `Stage`).

At each sufficiently large stage, test a fixed tensor over a fixed
number field, and choose samples for places **above** that field by
the finite descent theorem. Their valuations on the algebraic
closure, pointwise, make sense eventually and even stabilize along
the ultrafilter (only finitely many possible values for each field
element). This lets us get samples in the limit valued on all of the
algebraic closure. We get the inequality by just passing to the
limit, all sums being finite.

`Price.LocalProductFormula.global` is the resulting existence theorem.
-/

noncomputable section

/-!
## Finite descent of the product formula property

If the product formula holds over a number field, then we can also test it on tensors
over any subfield at finite places *downstairs*: we get thermal samples
on the original field extending each base place and satisfying the
estimate with the weights for the subfield.

This is the descent step of r:input. Weight compatibility and
normalizations are from the Place library. The archimedean term is
exactly invariant (also for real places becoming complex). For finite
places we keep, on each fiber, the sample with largest price for the
test tensor.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence Tensor Arith NumberField

variable {K F X : Type} [Field K] [NumberField K] [Field F] [NumberField F]

namespace Price

def logArch (T : X → K) : Place K → ℝ
  | .inf v => Real.log (archEu v T)
  | .fin _ => 0

end Price

end OAI.NumberTheory.ExtendedRiemannHypothesis

/-! ## Global model -/
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Price_HeightProfile
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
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

variable {X I : Type}
  [Fintype I]

variable [Finite X]

lemma exp_scaleBot {a : ℝ} (ha : 0 < a) (x : WithBot ℝ) :
    expBot (scaleBot a x) = expBot x ^ a := by
  induction x with
  | bot => simp [ha.ne']
  | coe x =>
    rw [scaleBot_coe, expBot_coe, expBot_coe, ← Real.exp_mul, mul_comm]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Height
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_FreshCost
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Exact identities for fresh reads

A read received by a fresh label gives independent diagonals. So:

* Baseline plus normalized fresh cost equals an explicit sum (total diagonal value).
* Reading `t` in the context `fresh + read s` (same value) costs exactly
  the fresh cost of `t` minus that of `s ++ t`.

For the second identity, the raw final tensor is precisely the baseline tensor
of the concatenated mask, after negating the second tuple of shares. This will
serve both in proving the baseline formula itself and in the knowledge maximum rule.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor

/-! ## Single share = copies -/

/-! ## Values -/

/-! ## Concatenation trick -/

section

variable {ι κ G : Type} [Fintype ι] [Fintype κ] [AddCommGroup G]

/-- Two tuples with common sum → zero-sum tuple. -/
def concat
    (a : Shares κ (Shares.base : Shares ι (id : G → G) → G)) :
    Shares (ι ⊕ κ) (fun _ : Unit => (0 : G)) where
  base := ()
  part := Sum.elim a.base.part (fun j => -a.part j)
  sum_part := by
    rw [finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    simp [← finsum_eq_sum_of_fintype, Shares.sum_part]

end

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Read_Baseline
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fresh cost equals profile value

This is the baseline formula (`t:baseline`), in terms of the complementary
quantity `F(s)` = fresh cost of a mask `s`. The value `v` is profile mass times
log alphabet size.

We use both inequalities in a single length induction. Take a list `x :: t`
and write `X` and `T` for the profiles of its head and tail. Translating by
the concatenation identity, the target is
`C(x,t) = v(X ∨ T) − v(X)`
for the normalized cost `C` of reading on the diagonal at `x` via mask `t`.

* To bound `C` above, adjoin `x` to every share location of `t`.
* For the other direction, if `T` itself is the support of some cell, one can
  compare to just reading the single share on that cell! This avoids
  the chain of replacements in the manuscript.
* To reduce to that convex case we retain the manuscript's common-addition
  argument. This is where subadditivity in site placement matters.

The upper bound on `C` corresponds to the lower bound on `F`, upper bound
on baseline.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open OAI.NumberTheory.Transcendence.Tensor
open Profile
open scoped Pointwise

variable {K E ι κ : Type} [Field K] [Finite ι] [Finite κ]

/-! ## Grouping monotonicity -/

namespace ColdPrice

variable (p : ColdPrice K) [Nonempty ι] [Nonempty κ]

variable (G : Type) [AddCommGroup G] [Finite G]

/-! ## Minkowski addition -/

def shift (z x : Finset Plane) : Finset Plane := insert 0 x + insert 0 z

/-! ## Inductive step -/

def cons (x : Finset Plane) (t : ι → Finset Plane) :
    Unit ⊕ ι → Finset Plane := Sum.elim (fun _ => x) t

end ColdPrice
end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Binary
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The binary split

As in the exact split lemma. Fix a lattice pad with efficient alphabets.
Against any context, copy the two pieces out to `A` and `B` (the old holding
cell augmented with a wall on each side).

* Lower bound via the two-share read in the pad group. One direction of the
  binary baseline formula suffices, from the diagonal.
* Upper bound by starting with a diagonal on `A` and revealing the second
  piece, which is already available on the old cell.

This gives a birth by the fresh criterion. All estimates are uniform in
the old cell and in the context.
-/

noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

variable {K : Type} [Field K] {Q h : ℝ} (P : Pad K Q h)
variable {E : Type} (x : E → 𝓞 K) (A B : Cell)

/-! ## The gadget -/

/-! ## The lower bound -/

/-- Diagonal labels inside the read giving the baseline. -/
def zeroShares {G : Type} [AddCommGroup G] (g : G) :
    Shares (Fin 2) (fun _ : Unit => (0 : G)) where
  base := ()
  part := ![g, -g]
  sum_part := by simp [finsum_eq_sum_of_fintype, Fin.sum_univ_two]

/-! ## Numerics -/

/-! ## Price estimates -/

/-! ## Birth -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Fan_Compose
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Composition of binary splits along the fan

This is the recursive step of “A partition into angular sectors” in the
paper. Each leaf can pick a bin and the current value is already held on
all of that bin's required walls. Different leaves are even free to pick
the same bin; we add their values.
-/

noncomputable section

open NumberField Real
open OAI.NumberTheory.Transcendence.Tensor (Plane)

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Fan

open Birth

variable {n : ℕ} {Q : ℝ}

/-! ## The recursive step -/

def place (Q : ℝ) (U : Cell) (path : Finset Plane) : Cell :=
  U ⊔ path.sup (wall Q)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Fan
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Reflection_Probes_ComparisonSector
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Finite reads in sectors

Lifting the baseline lower bound for a finite read up to pressures,
as used for `t:prules` part (3).
In one sector (from `n` copies with fixed degree totals) we perform the
`n` reads as a single vector read; the baseline therefore scales by `n`.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Graded

open OAI.NumberTheory.Transcendence.Tensor

variable {K L X I G ι : Type} [AddCommGroup G] [Finite ι]

/-- Same indexing for performing the read before or after
taking a sector. -/
def interleave (ι : Type) [Finite ι] (z : L → G) (n : ℕ) (D : Type) :
    ((Fin n → Shares ι z) × D) ≃ Shares ι (batch (n := n) (D := D) z) where
  toFun x :=
    ⟨(fun j => (x.1 j).base, x.2), fun i j => (x.1 j).part i, by
      funext j
      rw [finsum_apply (Set.toFinite _) j]
      exact (x.1 j).sum_part⟩
  invFun y :=
    (fun j => ⟨y.base.1 j, fun i => y.part i j, by
      rw [← finsum_apply (Set.toFinite _) j, y.sum_part]; rfl⟩, y.base.2)
  left_inv _ := rfl
  right_inv _ := rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.Graded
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

@[reducible] noncomputable def ec5220_1133_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec5220_1133_1_36

@[reducible] noncomputable def ec5220_1133_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_68

@[reducible] noncomputable def ec5220_1133_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_68

@[reducible] noncomputable def ec5220_1133_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_66

@[reducible] noncomputable def ec5220_1133_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_48

@[reducible] noncomputable def ec5220_1133_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec5220_1133_1_37

@[reducible] noncomputable def ec5220_1133_1_76 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_66

@[reducible] noncomputable def ec5220_1133_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec5220_1133_1_37

@[reducible] noncomputable def ec5220_1133_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec5220_1133_1_35

@[reducible] noncomputable def ec5220_1133_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_52

@[reducible] noncomputable def ec5220_1133_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_42

@[reducible] noncomputable def ec5220_1133_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_42

@[reducible] noncomputable def ec5220_1133_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_52

@[reducible] noncomputable def ec5220_1133_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec5220_1133_1_34

@[reducible] noncomputable def ec5220_1133_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec5220_1133_1_37

@[reducible] noncomputable def ec5220_1133_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_48

@[reducible] noncomputable def ec5220_1133_1_88 :
    Nat :=
  ec5220_1133_1_76 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_94 :
    Nat :=
  ec5220_1133_1_72 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_97 :
    Nat :=
  ec5220_1133_1_79 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_100 :
    Nat :=
  ec5220_1133_1_81 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_102 :
    Nat :=
  ec5220_1133_1_74 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_104 :
    Nat :=
  ec5220_1133_1_86 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_111 :
    Nat :=
  ec5220_1133_1_73 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_115 :
    Nat :=
  ec5220_1133_1_82 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_116 :
    Nat :=
  ec5220_1133_1_83 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_118 :
    Nat :=
  ec5220_1133_1_71 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_99

@[reducible] noncomputable def ec5220_1133_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_89

@[reducible] noncomputable def ec5220_1133_1_123 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_95

@[reducible] noncomputable def ec5220_1133_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_117

@[reducible] noncomputable def ec5220_1133_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_87

@[reducible] noncomputable def ec5220_1133_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_113

@[reducible] noncomputable def ec5220_1133_1_128 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_107

@[reducible] noncomputable def ec5220_1133_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_112

@[reducible] noncomputable def ec5220_1133_1_130 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_93

@[reducible] noncomputable def ec5220_1133_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_119

@[reducible] noncomputable def ec5220_1133_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_117

@[reducible] noncomputable def ec5220_1133_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_105

@[reducible] noncomputable def ec5220_1133_1_136 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_120

@[reducible] noncomputable def ec5220_1133_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_107

@[reducible] noncomputable def ec5220_1133_1_140 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_101

@[reducible] noncomputable def ec5220_1133_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_105

@[reducible] noncomputable def ec5220_1133_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_93

@[reducible] noncomputable def ec5220_1133_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_99

@[reducible] noncomputable def ec5220_1133_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_87

@[reducible] noncomputable def ec5220_1133_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_113

@[reducible] noncomputable def ec5220_1133_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_95

@[reducible] noncomputable def ec5220_1133_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_119

@[reducible] noncomputable def ec5220_1133_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_112

@[reducible] noncomputable def ec5220_1133_1_156 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_120

@[reducible] noncomputable def ec5220_1133_1_157 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_101

@[reducible] noncomputable def ec5220_1133_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_89

@[reducible] noncomputable def ec5220_1133_1_161 :
    Nat :=
  ec5220_1133_1_129 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_162 :
    Nat :=
  ec5220_1133_1_124 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_163 :
    Nat :=
  ec5220_1133_1_151 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_164 :
    Nat :=
  ec5220_1133_1_134 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_167 :
    Nat :=
  Nat.mul (nat_lit 3) ec5220_1133_1_118

@[reducible] noncomputable def ec5220_1133_1_168 :
    Nat :=
  ec5220_1133_1_76 ec5220_1133_1_27

@[reducible] noncomputable def ec5220_1133_1_169 :
    Nat :=
  ec5220_1133_1_153 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_170 :
    Nat :=
  ec5220_1133_1_148 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_172 :
    Nat :=
  ec5220_1133_1_79 ec5220_1133_1_24

@[reducible] noncomputable def ec5220_1133_1_174 :
    Nat :=
  ec5220_1133_1_82 ec5220_1133_1_0

@[reducible] noncomputable def ec5220_1133_1_175 :
    Nat :=
  ec5220_1133_1_121 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_176 :
    Nat :=
  ec5220_1133_1_132 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_178 :
    Nat :=
  ec5220_1133_1_146 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_179 :
    Nat :=
  Nat.mul (nat_lit 10000) ec5220_1133_1_102

@[reducible] noncomputable def ec5220_1133_1_180 :
    Nat :=
  ec5220_1133_1_149 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_183 :
    Nat :=
  Nat.mul (nat_lit 659406848) ec5220_1133_1_111

@[reducible] noncomputable def ec5220_1133_1_184 :
    Nat :=
  ec5220_1133_1_86 ec5220_1133_1_18

@[reducible] noncomputable def ec5220_1133_1_185 :
    Nat :=
  ec5220_1133_1_140 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_188 :
    Nat :=
  ec5220_1133_1_152 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_189 :
    Nat :=
  ec5220_1133_1_122 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_192 :
    Nat :=
  ec5220_1133_1_133 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_195 :
    Nat :=
  ec5220_1133_1_156 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_197 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1133_1_94

@[reducible] noncomputable def ec5220_1133_1_198 :
    Nat :=
  ec5220_1133_1_125 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_203 :
    Nat :=
  ec5220_1133_1_155 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_204 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1133_1_88

@[reducible] noncomputable def ec5220_1133_1_206 :
    Nat :=
  ec5220_1133_1_72 ec5220_1133_1_8

@[reducible] noncomputable def ec5220_1133_1_207 :
    Nat :=
  ec5220_1133_1_138 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_208 :
    Nat :=
  ec5220_1133_1_157 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_210 :
    Nat :=
  Nat.mul (nat_lit 330573821) ec5220_1133_1_100

@[reducible] noncomputable def ec5220_1133_1_211 :
    Nat :=
  ec5220_1133_1_136 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_212 :
    Nat :=
  ec5220_1133_1_83 ec5220_1133_1_24

@[reducible] noncomputable def ec5220_1133_1_213 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1133_1_104

@[reducible] noncomputable def ec5220_1133_1_214 :
    Nat :=
  ec5220_1133_1_159 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_215 :
    Nat :=
  ec5220_1133_1_123 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_216 :
    Nat :=
  ec5220_1133_1_128 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_217 :
    Nat :=
  ec5220_1133_1_127 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_218 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1133_1_115

@[reducible] noncomputable def ec5220_1133_1_220 :
    Nat :=
  ec5220_1133_1_141 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_222 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_187

@[reducible] noncomputable def ec5220_1133_1_223 :
    Nat → Nat :=
  Nat.add ec5220_1133_1_163

@[reducible] noncomputable def ec5220_1133_1_224 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_187

@[reducible] noncomputable def ec5220_1133_1_225 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_221

@[reducible] noncomputable def ec5220_1133_1_226 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_221

@[reducible] noncomputable def ec5220_1133_1_227 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_181

@[reducible] noncomputable def ec5220_1133_1_228 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_181

@[reducible] noncomputable def ec5220_1133_1_229 :
    Nat :=
  ec5220_1133_1_136 ec5220_1133_1_29

@[reducible] noncomputable def ec5220_1133_1_230 :
    Nat :=
  Nat.mul (nat_lit 425) ec5220_1133_1_164

@[reducible] noncomputable def ec5220_1133_1_231 :
    Nat :=
  ec5220_1133_1_128 ec5220_1133_1_30

@[reducible] noncomputable def ec5220_1133_1_233 :
    Nat :=
  Nat.mul (nat_lit 53125) ec5220_1133_1_216

@[reducible] noncomputable def ec5220_1133_1_234 :
    Nat :=
  ec5220_1133_1_140 ec5220_1133_1_16

@[reducible] noncomputable def ec5220_1133_1_235 :
    Nat :=
  ec5220_1133_1_226 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_237 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec5220_1133_1_170

@[reducible] noncomputable def ec5220_1133_1_238 :
    Nat :=
  Nat.mul (nat_lit 425) ec5220_1133_1_198

@[reducible] noncomputable def ec5220_1133_1_240 :
    Nat :=
  Nat.mul (nat_lit 297) ec5220_1133_1_192

@[reducible] noncomputable def ec5220_1133_1_241 :
    Nat :=
  ec5220_1133_1_122 ec5220_1133_1_17

@[reducible] noncomputable def ec5220_1133_1_242 :
    Nat :=
  ec5220_1133_1_153 ec5220_1133_1_25

@[reducible] noncomputable def ec5220_1133_1_243 :
    Nat :=
  ec5220_1133_1_156 ec5220_1133_1_29

@[reducible] noncomputable def ec5220_1133_1_244 :
    Nat :=
  ec5220_1133_1_125 ec5220_1133_1_6

@[reducible] noncomputable def ec5220_1133_1_245 :
    Nat :=
  Nat.mul (nat_lit 425) ec5220_1133_1_176

@[reducible] noncomputable def ec5220_1133_1_246 :
    Nat :=
  ec5220_1133_1_134 ec5220_1133_1_2

@[reducible] noncomputable def ec5220_1133_1_247 :
    Nat :=
  ec5220_1133_1_224 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_248 :
    Nat :=
  ec5220_1133_1_149 ec5220_1133_1_6

@[reducible] noncomputable def ec5220_1133_1_249 :
    Nat :=
  ec5220_1133_1_132 ec5220_1133_1_25

@[reducible] noncomputable def ec5220_1133_1_251 :
    Nat :=
  Nat.mul (nat_lit 425) ec5220_1133_1_220

@[reducible] noncomputable def ec5220_1133_1_252 :
    Nat :=
  Nat.mul (nat_lit 53125) ec5220_1133_1_207

@[reducible] noncomputable def ec5220_1133_1_254 :
    Nat :=
  ec5220_1133_1_130 ec5220_1133_1_24

@[reducible] noncomputable def ec5220_1133_1_256 :
    Nat :=
  ec5220_1133_1_148 ec5220_1133_1_12

@[reducible] noncomputable def ec5220_1133_1_259 :
    Nat :=
  Nat.mul (nat_lit 659406848) ec5220_1133_1_161

@[reducible] noncomputable def ec5220_1133_1_260 :
    Nat :=
  Nat.mul (nat_lit 329703424) ec5220_1133_1_195

@[reducible] noncomputable def ec5220_1133_1_261 :
    Nat :=
  ec5220_1133_1_155 ec5220_1133_1_26

@[reducible] noncomputable def ec5220_1133_1_262 :
    Nat :=
  ec5220_1133_1_227 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_263 :
    Nat :=
  ec5220_1133_1_228 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_264 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1133_1_203

@[reducible] noncomputable def ec5220_1133_1_265 :
    Nat :=
  Nat.mul (nat_lit 161925) ec5220_1133_1_208

@[reducible] noncomputable def ec5220_1133_1_268 :
    Nat :=
  Nat.mul (nat_lit 3) ec5220_1133_1_203

@[reducible] noncomputable def ec5220_1133_1_269 :
    Nat :=
  ec5220_1133_1_222 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_271 :
    Nat :=
  Nat.mul (nat_lit 425) ec5220_1133_1_189

@[reducible] noncomputable def ec5220_1133_1_272 :
    Nat :=
  ec5220_1133_1_133 ec5220_1133_1_4

@[reducible] noncomputable def ec5220_1133_1_273 :
    Nat :=
  ec5220_1133_1_151 ec5220_1133_1_8

@[reducible] noncomputable def ec5220_1133_1_278 :
    Nat :=
  ec5220_1133_1_159 ec5220_1133_1_17

@[reducible] noncomputable def ec5220_1133_1_279 :
    Nat :=
  ec5220_1133_1_141 ec5220_1133_1_2

@[reducible] noncomputable def ec5220_1133_1_280 :
    Nat :=
  ec5220_1133_1_127 ec5220_1133_1_8

@[reducible] noncomputable def ec5220_1133_1_281 :
    Nat :=
  ec5220_1133_1_225 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_282 :
    Nat :=
  Nat.mul (nat_lit 40375) ec5220_1133_1_175

@[reducible] noncomputable def ec5220_1133_1_283 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec5220_1133_1_185

@[reducible] noncomputable def ec5220_1133_1_284 :
    Nat :=
  ec5220_1133_1_124 ec5220_1133_1_4

@[reducible] noncomputable def ec5220_1133_1_285 :
    Nat :=
  ec5220_1133_1_146 ec5220_1133_1_24

@[reducible] noncomputable def ec5220_1133_1_287 :
    Nat :=
  ec5220_1133_1_152 ec5220_1133_1_11

@[reducible] noncomputable def ec5220_1133_1_289 :
    Nat :=
  ec5220_1133_1_123 ec5220_1133_1_11

@[reducible] noncomputable def ec5220_1133_1_291 :
    Nat :=
  ec5220_1133_1_138 ec5220_1133_1_30

@[reducible] noncomputable def ec5220_1133_1_292 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec5220_1133_1_70 ec5220_1133_1_35

@[reducible] noncomputable def ec5220_1133_1_294 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1133_1_172

@[reducible] noncomputable def ec5220_1133_1_296 :
    Nat :=
  Nat.mul (nat_lit 2) ec5220_1133_1_212

@[reducible] noncomputable def ec5220_1133_1_299 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec5220_1133_1_213

@[reducible] noncomputable def ec5220_1133_1_300 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 330573820)) ec5220_1133_1_218

@[reducible] noncomputable def ec5220_1133_1_302 :
    Nat → Nat :=
  Nat.add ec5220_1133_1_280

@[reducible] noncomputable def ec5220_1133_1_303 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec5220_1133_1_197

@[reducible] noncomputable def ec5220_1133_1_304 :
    Nat → Nat :=
  Nat.add ec5220_1133_1_230

@[reducible] noncomputable def ec5220_1133_1_305 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 659406846)) ec5220_1133_1_204

@[reducible] noncomputable def ec5220_1133_1_307 :
    Nat :=
  Nat.mul (nat_lit 330573824) ec5220_1133_1_235

@[reducible] noncomputable def ec5220_1133_1_308 :
    Nat :=
  ec5220_1133_1_141 ec5220_1133_1_51

@[reducible] noncomputable def ec5220_1133_1_309 :
    Nat :=
  ec5220_1133_1_224 ec5220_1133_1_1

@[reducible] noncomputable def ec5220_1133_1_310 :
    Nat :=
  ec5220_1133_1_130 ec5220_1133_1_52

@[reducible] noncomputable def ec5220_1133_1_311 :
    Nat :=
  ec5220_1133_1_148 ec5220_1133_1_64

@[reducible] noncomputable def ec5220_1133_1_312 :
    Nat :=
  ec5220_1133_1_159 ec5220_1133_1_67

@[reducible] noncomputable def ec5220_1133_1_313 :
    Nat :=
  ec5220_1133_1_222 ec5220_1133_1_1

@[reducible] noncomputable def ec5220_1133_1_314 :
    Nat :=
  ec5220_1133_1_149 ec5220_1133_1_47

@[reducible] noncomputable def ec5220_1133_1_316 :
    Nat :=
  ec5220_1133_1_140 ec5220_1133_1_45

@[reducible] noncomputable def ec5220_1133_1_317 :
    Nat :=
  Nat.mul (nat_lit 32) ec5220_1133_1_279

@[reducible] noncomputable def ec5220_1133_1_318 :
    Nat :=
  ec5220_1133_1_138 ec5220_1133_1_54

@[reducible] noncomputable def ec5220_1133_1_319 :
    Nat :=
  ec5220_1133_1_146 ec5220_1133_1_52

@[reducible] noncomputable def ec5220_1133_1_320 :
    Nat :=
  Nat.mul (nat_lit 297) ec5220_1133_1_262

@[reducible] noncomputable def ec5220_1133_1_321 :
    Nat :=
  Nat.mul (nat_lit 2) ec5220_1133_1_243

@[reducible] noncomputable def ec5220_1133_1_322 :
    Nat :=
  ec5220_1133_1_157 ec5220_1133_1_45

@[reducible] noncomputable def ec5220_1133_1_323 :
    Nat :=
  ec5220_1133_1_132 ec5220_1133_1_49

@[reducible] noncomputable def ec5220_1133_1_324 :
    Nat :=
  ec5220_1133_1_152 ec5220_1133_1_62

@[reducible] noncomputable def ec5220_1133_1_325 :
    Nat :=
  ec5220_1133_1_133 ec5220_1133_1_56

@[reducible] noncomputable def ec5220_1133_1_326 :
    Nat :=
  Nat.mul (nat_lit 3) ec5220_1133_1_281

@[reducible] noncomputable def ec5220_1133_1_327 :
    Nat :=
  ec5220_1133_1_136 ec5220_1133_1_53

@[reducible] noncomputable def ec5220_1133_1_328 :
    Nat :=
  ec5220_1133_1_128 ec5220_1133_1_54

@[reducible] noncomputable def ec5220_1133_1_329 :
    Nat :=
  ec5220_1133_1_123 ec5220_1133_1_62

@[reducible] noncomputable def ec5220_1133_1_330 :
    Nat :=
  ec5220_1133_1_134 ec5220_1133_1_51

@[reducible] noncomputable def ec5220_1133_1_331 :
    Nat :=
  ec5220_1133_1_228 ec5220_1133_1_13

@[reducible] noncomputable def ec5220_1133_1_332 :
    Nat :=
  Nat.mul (nat_lit 2) ec5220_1133_1_273

@[reducible] noncomputable def ec5220_1133_1_333 :
    Nat :=
  ec5220_1133_1_129 ec5220_1133_1_38

@[reducible] noncomputable def ec5220_1133_1_334 :
    Nat :=
  ec5220_1133_1_125 ec5220_1133_1_47

@[reducible] noncomputable def ec5220_1133_1_335 :
    Nat :=
  ec5220_1133_1_121 ec5220_1133_1_64

@[reducible] noncomputable def ec5220_1133_1_336 :
    Nat :=
  Nat.mul (nat_lit 53125) ec5220_1133_1_247

@[reducible] noncomputable def ec5220_1133_1_337 :
    Nat :=
  ec5220_1133_1_124 ec5220_1133_1_56

@[reducible] noncomputable def ec5220_1133_1_338 :
    Nat :=
  ec5220_1133_1_227 ec5220_1133_1_13

@[reducible] noncomputable def ec5220_1133_1_339 :
    Nat :=
  ec5220_1133_1_226 ec5220_1133_1_19

@[reducible] noncomputable def ec5220_1133_1_340 :
    Nat :=
  ec5220_1133_1_225 ec5220_1133_1_19

@[reducible] noncomputable def ec5220_1133_1_341 :
    Nat :=
  ec5220_1133_1_153 ec5220_1133_1_49

@[reducible] noncomputable def ec5220_1133_1_342 :
    Nat :=
  Nat.mul (nat_lit 27625) ec5220_1133_1_247

@[reducible] noncomputable def ec5220_1133_1_343 :
    Nat :=
  ec5220_1133_1_122 ec5220_1133_1_67

@[reducible] noncomputable def ec5220_1133_1_344 :
    Nat :=
  ec5220_1133_1_151 ec5220_1133_1_68

@[reducible] noncomputable def ec5220_1133_1_346 :
    Nat :=
  Nat.mul (nat_lit 594) ec5220_1133_1_289

@[reducible] noncomputable def ec5220_1133_1_347 :
    Nat :=
  ec5220_1133_1_127 ec5220_1133_1_68

@[reducible] noncomputable def ec5220_1133_1_348 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1133_1_285

@[reducible] noncomputable def ec5220_1133_1_352 :
    Nat → Nat :=
  Nat.add ec5220_1133_1_344

@[reducible] noncomputable def ec5220_1133_1_353 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 659406844)) ec5220_1133_1_264

@[reducible] noncomputable def ec5220_1133_1_354 :
    Nat :=
  ec5220_1133_1_9 ec5220_1133_1_294

@[reducible] noncomputable def ec5220_1133_1_358 :
    Nat :=
  Nat.mul (nat_lit 256) ec5220_1133_1_324

@[reducible] noncomputable def ec5220_1133_1_359 :
    Nat :=
  ec5220_1133_1_225 ec5220_1133_1_40

@[reducible] noncomputable def ec5220_1133_1_360 :
    Nat :=
  Nat.mul (nat_lit 250) ec5220_1133_1_323

@[reducible] noncomputable def ec5220_1133_1_361 :
    Nat :=
  Nat.mul (nat_lit 32) ec5220_1133_1_316

@[reducible] noncomputable def ec5220_1133_1_362 :
    Nat :=
  ec5220_1133_1_228 ec5220_1133_1_46

@[reducible] noncomputable def ec5220_1133_1_364 :
    Nat :=
  Nat.mul (nat_lit 16) ec5220_1133_1_328

@[reducible] noncomputable def ec5220_1133_1_365 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1133_1_319

@[reducible] noncomputable def ec5220_1133_1_366 :
    Nat :=
  Nat.mul (nat_lit 16) ec5220_1133_1_313

@[reducible] noncomputable def ec5220_1133_1_367 :
    Nat :=
  Nat.mul (nat_lit 16) ec5220_1133_1_318

@[reducible] noncomputable def ec5220_1133_1_368 :
    Nat :=
  ec5220_1133_1_227 ec5220_1133_1_46

@[reducible] noncomputable def ec5220_1133_1_369 :
    Nat :=
  Nat.mul (nat_lit 65536) ec5220_1133_1_335

@[reducible] noncomputable def ec5220_1133_1_370 :
    Nat :=
  Nat.mul (nat_lit 130) ec5220_1133_1_334

@[reducible] noncomputable def ec5220_1133_1_371 :
    Nat :=
  Nat.mul (nat_lit 32) ec5220_1133_1_341

@[reducible] noncomputable def ec5220_1133_1_372 :
    Nat :=
  Nat.mul (nat_lit 65536) ec5220_1133_1_322

@[reducible] noncomputable def ec5220_1133_1_373 :
    Nat :=
  Nat.mul (nat_lit 8) ec5220_1133_1_311

@[reducible] noncomputable def ec5220_1133_1_374 :
    Nat :=
  Nat.mul (nat_lit 32) ec5220_1133_1_314

@[reducible] noncomputable def ec5220_1133_1_375 :
    Nat :=
  Nat.mul (nat_lit 32) ec5220_1133_1_308

@[reducible] noncomputable def ec5220_1133_1_376 :
    Nat :=
  Nat.mul (nat_lit 381) ec5220_1133_1_343

@[reducible] noncomputable def ec5220_1133_1_378 :
    Nat :=
  Nat.mul (nat_lit 32) ec5220_1133_1_312

@[reducible] noncomputable def ec5220_1133_1_379 :
    Nat :=
  Nat.mul (nat_lit 128) ec5220_1133_1_337

@[reducible] noncomputable def ec5220_1133_1_380 :
    Nat :=
  ec5220_1133_1_222 ec5220_1133_1_57

@[reducible] noncomputable def ec5220_1133_1_381 :
    Nat :=
  ec5220_1133_1_224 ec5220_1133_1_57

@[reducible] noncomputable def ec5220_1133_1_382 :
    Nat :=
  Nat.mul (nat_lit 4) ec5220_1133_1_325

@[reducible] noncomputable def ec5220_1133_1_383 :
    Nat :=
  ec5220_1133_1_228 ec5220_1133_1_91

@[reducible] noncomputable def ec5220_1133_1_384 :
    Nat :=
  Nat.mul (nat_lit 16) ec5220_1133_1_380

@[reducible] noncomputable def ec5220_1133_1_385 :
    Nat :=
  ec5220_1133_1_227 ec5220_1133_1_91

@[reducible] noncomputable def ec5220_1133_1_386 :
    Nat :=
  ec5220_1133_1_225 ec5220_1133_1_98

@[reducible] noncomputable def ec5220_1133_1_387 :
    Nat :=
  ec5220_1133_1_226 ec5220_1133_1_98

@[reducible] noncomputable def ec5220_1133_1_388 :
    Nat :=
  Nat.mul (nat_lit 4) ec5220_1133_1_368

@[reducible] noncomputable def ec5220_1133_1_389 :
    Nat :=
  ec5220_1133_1_224 ec5220_1133_1_106

@[reducible] noncomputable def ec5220_1133_1_390 :
    Nat :=
  ec5220_1133_1_222 ec5220_1133_1_106

@[reducible] noncomputable def ec5220_1133_1_392 :
    Nat :=
  Nat.add ec5220_1133_1_183 ec5220_1133_1_168

@[reducible] noncomputable def ec5220_1133_1_393 :
    Nat :=
  Nat.add ec5220_1133_1_296 ec5220_1133_1_97

@[reducible] noncomputable def ec5220_1133_1_394 :
    Nat :=
  Nat.add ec5220_1133_1_210 ec5220_1133_1_174

@[reducible] noncomputable def ec5220_1133_1_395 :
    Nat :=
  Nat.add ec5220_1133_1_167 ec5220_1133_1_206

@[reducible] noncomputable def ec5220_1133_1_398 :
    Nat :=
  Nat.add ec5220_1133_1_179 ec5220_1133_1_184

@[reducible] noncomputable def ec5220_1133_1_400 :
    Nat :=
  Nat.mul (nat_lit 32) ec5220_1133_1_383

@[reducible] noncomputable def ec5220_1133_1_408 :
    Nat :=
  Nat.add ec5220_1133_1_215 ec5220_1133_1_287

@[reducible] noncomputable def ec5220_1133_1_409 :
    Nat :=
  ec5220_1133_1_223 ec5220_1133_1_280

@[reducible] noncomputable def ec5220_1133_1_410 :
    Nat :=
  ec5220_1133_1_302 ec5220_1133_1_217

@[reducible] noncomputable def ec5220_1133_1_420 :
    Nat :=
  Nat.add ec5220_1133_1_256 ec5220_1133_1_237

@[reducible] noncomputable def ec5220_1133_1_421 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec5220_1133_1_411

@[reducible] noncomputable def ec5220_1133_1_422 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec5220_1133_1_411

@[reducible] noncomputable def ec5220_1133_1_423 :
    Nat :=
  Nat.add ec5220_1133_1_259 ec5220_1133_1_261

@[reducible] noncomputable def ec5220_1133_1_424 :
    Nat :=
  Nat.add ec5220_1133_1_260 ec5220_1133_1_229

@[reducible] noncomputable def ec5220_1133_1_427 :
    Nat :=
  Nat.add ec5220_1133_1_234 ec5220_1133_1_283

@[reducible] noncomputable def ec5220_1133_1_433 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec5220_1133_1_408

@[reducible] noncomputable def ec5220_1133_1_435 :
    Nat :=
  Nat.add ec5220_1133_1_333 ec5220_1133_1_268

@[reducible] noncomputable def ec5220_1133_1_436 :
    Nat :=
  ec5220_1133_1_352 ec5220_1133_1_280

@[reducible] noncomputable def ec5220_1133_1_437 :
    Nat :=
  Nat.add ec5220_1133_1_231 ec5220_1133_1_328

@[reducible] noncomputable def ec5220_1133_1_438 :
    Nat :=
  Nat.add ec5220_1133_1_318 ec5220_1133_1_291

@[reducible] noncomputable def ec5220_1133_1_439 :
    Nat :=
  Nat.add ec5220_1133_1_246 ec5220_1133_1_308

@[reducible] noncomputable def ec5220_1133_1_441 :
    Nat :=
  Nat.add ec5220_1133_1_254 ec5220_1133_1_310

@[reducible] noncomputable def ec5220_1133_1_443 :
    Nat :=
  Nat.add ec5220_1133_1_330 ec5220_1133_1_279

@[reducible] noncomputable def ec5220_1133_1_444 :
    Nat :=
  ec5220_1133_1_304 ec5220_1133_1_317

@[reducible] noncomputable def ec5220_1133_1_446 :
    Nat :=
  ec5220_1133_1_302 ec5220_1133_1_347

@[reducible] noncomputable def ec5220_1133_1_450 :
    Nat :=
  ec5220_1133_1_9 ec5220_1133_1_424

@[reducible] noncomputable def ec5220_1133_1_452 :
    Nat :=
  Nat.add ec5220_1133_1_360 ec5220_1133_1_242

@[reducible] noncomputable def ec5220_1133_1_453 :
    Nat :=
  Nat.add ec5220_1133_1_370 ec5220_1133_1_248

@[reducible] noncomputable def ec5220_1133_1_454 :
    Nat :=
  Nat.add ec5220_1133_1_321 ec5220_1133_1_327

@[reducible] noncomputable def ec5220_1133_1_455 :
    Nat :=
  Nat.add ec5220_1133_1_271 ec5220_1133_1_378

@[reducible] noncomputable def ec5220_1133_1_456 :
    Nat :=
  Nat.add ec5220_1133_1_282 ec5220_1133_1_373

@[reducible] noncomputable def ec5220_1133_1_457 :
    Nat :=
  Nat.add ec5220_1133_1_240 ec5220_1133_1_379

@[reducible] noncomputable def ec5220_1133_1_459 :
    Nat :=
  Nat.add ec5220_1133_1_265 ec5220_1133_1_361

@[reducible] noncomputable def ec5220_1133_1_461 :
    Nat :=
  Nat.add ec5220_1133_1_233 ec5220_1133_1_367

@[reducible] noncomputable def ec5220_1133_1_462 :
    Nat :=
  Nat.add ec5220_1133_1_307 ec5220_1133_1_340

@[reducible] noncomputable def ec5220_1133_1_463 :
    Nat :=
  Nat.add ec5220_1133_1_238 ec5220_1133_1_374

@[reducible] noncomputable def ec5220_1133_1_464 :
    Nat :=
  Nat.add ec5220_1133_1_245 ec5220_1133_1_371

@[reducible] noncomputable def ec5220_1133_1_465 :
    Nat :=
  Nat.add ec5220_1133_1_382 ec5220_1133_1_284

@[reducible] noncomputable def ec5220_1133_1_466 :
    Nat :=
  Nat.add ec5220_1133_1_376 ec5220_1133_1_278

@[reducible] noncomputable def ec5220_1133_1_467 :
    Nat :=
  ec5220_1133_1_304 ec5220_1133_1_375

@[reducible] noncomputable def ec5220_1133_1_468 :
    Nat :=
  Nat.add ec5220_1133_1_262 ec5220_1133_1_362

@[reducible] noncomputable def ec5220_1133_1_469 :
    Nat :=
  Nat.add ec5220_1133_1_364 ec5220_1133_1_233

@[reducible] noncomputable def ec5220_1133_1_471 :
    Nat :=
  ec5220_1133_1_32 ec5220_1133_1_438

@[reducible] noncomputable def ec5220_1133_1_472 :
    Nat :=
  ec5220_1133_1_32 ec5220_1133_1_437

@[reducible] noncomputable def ec5220_1133_1_474 :
    Nat :=
  ec5220_1133_1_31 ec5220_1133_1_439

@[reducible] noncomputable def ec5220_1133_1_475 :
    Nat :=
  ec5220_1133_1_31 ec5220_1133_1_443

@[reducible] noncomputable def ec5220_1133_1_476 :
    Nat :=
  Nat.add ec5220_1133_1_309 ec5220_1133_1_381

@[reducible] noncomputable def ec5220_1133_1_477 :
    Nat :=
  Nat.add ec5220_1133_1_336 ec5220_1133_1_366

@[reducible] noncomputable def ec5220_1133_1_479 :
    Nat :=
  Nat.add ec5220_1133_1_346 ec5220_1133_1_358

@[reducible] noncomputable def ec5220_1133_1_481 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 380)) ec5220_1133_1_455

@[reducible] noncomputable def ec5220_1133_1_482 :
    Nat :=
  ec5220_1133_1_5 ec5220_1133_1_465

@[reducible] noncomputable def ec5220_1133_1_483 :
    Nat :=
  ec5220_1133_1_31 ec5220_1133_1_453

@[reducible] noncomputable def ec5220_1133_1_484 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec5220_1133_1_457

@[reducible] noncomputable def ec5220_1133_1_485 :
    Nat :=
  ec5220_1133_1_3 ec5220_1133_1_456

@[reducible] noncomputable def ec5220_1133_1_486 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 249)) ec5220_1133_1_464

@[reducible] noncomputable def ec5220_1133_1_487 :
    Nat :=
  ec5220_1133_1_3 ec5220_1133_1_459

@[reducible] noncomputable def ec5220_1133_1_488 :
    Nat :=
  ec5220_1133_1_31 ec5220_1133_1_452

@[reducible] noncomputable def ec5220_1133_1_489 :
    Nat :=
  ec5220_1133_1_31 ec5220_1133_1_466

@[reducible] noncomputable def ec5220_1133_1_490 :
    Nat :=
  ec5220_1133_1_5 ec5220_1133_1_468

@[reducible] noncomputable def ec5220_1133_1_491 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 129)) ec5220_1133_1_463

@[reducible] noncomputable def ec5220_1133_1_497 :
    Nat :=
  Nat.add ec5220_1133_1_387 ec5220_1133_1_326

@[reducible] noncomputable def ec5220_1133_1_498 :
    Nat :=
  Nat.add ec5220_1133_1_342 ec5220_1133_1_384

@[reducible] noncomputable def ec5220_1133_1_502 :
    Nat :=
  ec5220_1133_1_32 ec5220_1133_1_477

@[reducible] noncomputable def ec5220_1133_1_504 :
    Nat :=
  Nat.add ec5220_1133_1_359 ec5220_1133_1_386

@[reducible] noncomputable def ec5220_1133_1_505 :
    Nat :=
  Nat.add ec5220_1133_1_320 ec5220_1133_1_400

@[reducible] noncomputable def ec5220_1133_1_508 :
    Nat :=
  Nat.add ec5220_1133_1_354 ec5220_1133_1_393

@[reducible] noncomputable def ec5220_1133_1_509 :
    Nat :=
  ec5220_1133_1_32 ec5220_1133_1_498

@[reducible] noncomputable def ec5220_1133_1_510 :
    Nat :=
  ec5220_1133_1_223 ec5220_1133_1_446

@[reducible] noncomputable def ec5220_1133_1_511 :
    Nat :=
  ec5220_1133_1_352 ec5220_1133_1_410

@[reducible] noncomputable def ec5220_1133_1_512 :
    Nat :=
  Nat.add ec5220_1133_1_441 ec5220_1133_1_178

@[reducible] noncomputable def ec5220_1133_1_513 :
    Nat :=
  Nat.add ec5220_1133_1_388 ec5220_1133_1_385

@[reducible] noncomputable def ec5220_1133_1_519 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1133_1_518

@[reducible] noncomputable def ec5220_1133_1_522 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1133_1_518

@[reducible] noncomputable def ec5220_1133_1_524 :
    Nat :=
  Nat.add ec5220_1133_1_423 ec5220_1133_1_353

@[reducible] noncomputable def ec5220_1133_1_526 :
    Nat :=
  Nat.add ec5220_1133_1_369 ec5220_1133_1_420

@[reducible] noncomputable def ec5220_1133_1_528 :
    Nat :=
  ec5220_1133_1_522 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_529 :
    Nat :=
  Nat.add ec5220_1133_1_372 ec5220_1133_1_427

@[reducible] noncomputable def ec5220_1133_1_530 :
    Nat :=
  ec5220_1133_1_519 (nat_lit 1)

@[reducible] noncomputable def ec5220_1133_1_534 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec5220_1133_1_520

@[reducible] noncomputable def ec5220_1133_1_538 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_10

@[reducible] noncomputable def ec5220_1133_1_539 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_10

@[reducible] noncomputable def ec5220_1133_1_540 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1133_1_528

@[reducible] noncomputable def ec5220_1133_1_545 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec5220_1133_1_526

@[reducible] noncomputable def ec5220_1133_1_546 :
    Nat :=
  ec5220_1133_1_31 ec5220_1133_1_529

@[reducible] noncomputable def ec5220_1133_1_547 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_59

@[reducible] noncomputable def ec5220_1133_1_548 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_59

@[reducible] noncomputable def ec5220_1133_1_549 :
    Nat :=
  ec5220_1133_1_7 ec5220_1133_1_540

@[reducible] noncomputable def ec5220_1133_1_553 :
    Nat :=
  Nat.mul (nat_lit 1) ec5220_1133_1_547

@[reducible] noncomputable def ec5220_1133_1_556 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_108

@[reducible] noncomputable def ec5220_1133_1_557 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_108

@[reducible] noncomputable def ec5220_1133_1_558 :
    Nat :=
  Nat.mul (nat_lit 594) ec5220_1133_1_548

@[reducible] noncomputable def ec5220_1133_1_560 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_177

@[reducible] noncomputable def ec5220_1133_1_561 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_177

@[reducible] noncomputable def ec5220_1133_1_562 :
    Nat :=
  Nat.add ec5220_1133_1_339 ec5220_1133_1_504

@[reducible] noncomputable def ec5220_1133_1_563 :
    Nat :=
  Nat.add ec5220_1133_1_476 ec5220_1133_1_390

@[reducible] noncomputable def ec5220_1133_1_568 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_290

@[reducible] noncomputable def ec5220_1133_1_569 :
    Nat :=
  Nat.add ec5220_1133_1_513 ec5220_1133_1_331

@[reducible] noncomputable def ec5220_1133_1_570 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_290

@[reducible] noncomputable def ec5220_1133_1_572 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec5220_1133_1_563

@[reducible] noncomputable def ec5220_1133_1_576 :
    Nat :=
  Nat.add ec5220_1133_1_365 ec5220_1133_1_512

@[reducible] noncomputable def ec5220_1133_1_577 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_315

@[reducible] noncomputable def ec5220_1133_1_578 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_315

@[reducible] noncomputable def ec5220_1133_1_580 :
    Nat :=
  ec5220_1133_1_31 ec5220_1133_1_569

@[reducible] noncomputable def ec5220_1133_1_583 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_363

@[reducible] noncomputable def ec5220_1133_1_584 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_363

@[reducible] noncomputable def ec5220_1133_1_586 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_391

@[reducible] noncomputable def ec5220_1133_1_587 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_391

@[reducible] noncomputable def ec5220_1133_1_602 :
    Nat :=
  Nat.mul (nat_lit 130) ec5220_1133_1_587

@[reducible] noncomputable def ec5220_1133_1_603 :
    Nat :=
  Nat.mul (nat_lit 381) ec5220_1133_1_586

@[reducible] noncomputable def ec5220_1133_1_607 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_396

@[reducible] noncomputable def ec5220_1133_1_608 :
    Nat :=
  Nat.mul (nat_lit 250) ec5220_1133_1_587

@[reducible] noncomputable def ec5220_1133_1_609 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_396

@[reducible] noncomputable def ec5220_1133_1_622 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_407

@[reducible] noncomputable def ec5220_1133_1_631 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_407

@[reducible] noncomputable def ec5220_1133_1_634 :
    Nat :=
  Nat.mul (nat_lit 4) ec5220_1133_1_609

@[reducible] noncomputable def ec5220_1133_1_635 :
    Nat :=
  Nat.mul (nat_lit 256) ec5220_1133_1_607

@[reducible] noncomputable def ec5220_1133_1_648 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_425

@[reducible] noncomputable def ec5220_1133_1_649 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_425

@[reducible] noncomputable def ec5220_1133_1_651 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_442

@[reducible] noncomputable def ec5220_1133_1_652 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_442

@[reducible] noncomputable def ec5220_1133_1_654 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_470

@[reducible] noncomputable def ec5220_1133_1_655 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_470

@[reducible] noncomputable def ec5220_1133_1_658 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_478

@[reducible] noncomputable def ec5220_1133_1_659 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_478

@[reducible] noncomputable def ec5220_1133_1_662 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_493

@[reducible] noncomputable def ec5220_1133_1_663 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_493

@[reducible] noncomputable def ec5220_1133_1_666 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_506

@[reducible] noncomputable def ec5220_1133_1_667 :
    Nat :=
  Nat.mul (nat_lit 4) ec5220_1133_1_663

@[reducible] noncomputable def ec5220_1133_1_668 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_506

@[reducible] noncomputable def ec5220_1133_1_669 :
    Nat :=
  ec5220_1133_1_522 ec5220_1133_1_514

@[reducible] noncomputable def ec5220_1133_1_671 :
    Nat :=
  ec5220_1133_1_519 ec5220_1133_1_514

@[reducible] noncomputable def ec5220_1133_1_684 :
    Nat :=
  Nat.add ec5220_1133_1_462 ec5220_1133_1_562

@[reducible] noncomputable def ec5220_1133_1_711 :
    Nat :=
  Nat.add ec5220_1133_1_530 ec5220_1133_1_547

@[reducible] noncomputable def ec5220_1133_1_718 :
    Nat :=
  Nat.add ec5220_1133_1_509 ec5220_1133_1_572

@[reducible] noncomputable def ec5220_1133_1_725 :
    Nat :=
  Nat.add ec5220_1133_1_505 ec5220_1133_1_580

@[reducible] noncomputable def ec5220_1133_1_726 :
    Nat :=
  ec5220_1133_1_7 ec5220_1133_1_711

@[reducible] noncomputable def ec5220_1133_1_733 :
    Nat :=
  Nat.add ec5220_1133_1_556 ec5220_1133_1_553

@[reducible] noncomputable def ec5220_1133_1_737 :
    Nat :=
  Nat.add ec5220_1133_1_560 ec5220_1133_1_553

@[reducible] noncomputable def ec5220_1133_1_738 :
    Nat :=
  Nat.add ec5220_1133_1_583 ec5220_1133_1_538

@[reducible] noncomputable def ec5220_1133_1_740 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_738

@[reducible] noncomputable def ec5220_1133_1_746 :
    Nat :=
  Nat.add ec5220_1133_1_558 ec5220_1133_1_635

@[reducible] noncomputable def ec5220_1133_1_751 :
    Nat :=
  Nat.add ec5220_1133_1_561 ec5220_1133_1_622

@[reducible] noncomputable def ec5220_1133_1_757 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_751

@[reducible] noncomputable def ec5220_1133_1_758 :
    Nat :=
  Nat.add ec5220_1133_1_603 ec5220_1133_1_584

@[reducible] noncomputable def ec5220_1133_1_760 :
    Nat :=
  Nat.add ec5220_1133_1_634 ec5220_1133_1_578

@[reducible] noncomputable def ec5220_1133_1_765 :
    Nat :=
  Nat.add ec5220_1133_1_548 ec5220_1133_1_662

@[reducible] noncomputable def ec5220_1133_1_766 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_760

@[reducible] noncomputable def ec5220_1133_1_767 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_758

@[reducible] noncomputable def ec5220_1133_1_770 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 191)) ec5220_1133_1_765

@[reducible] noncomputable def ec5220_1133_1_775 :
    Nat :=
  Nat.add ec5220_1133_1_570 ec5220_1133_1_669

@[reducible] noncomputable def ec5220_1133_1_776 :
    Nat :=
  Nat.add ec5220_1133_1_667 ec5220_1133_1_577

@[reducible] noncomputable def ec5220_1133_1_777 :
    Nat :=
  Nat.add ec5220_1133_1_659 ec5220_1133_1_602

@[reducible] noncomputable def ec5220_1133_1_778 :
    Nat :=
  Nat.add ec5220_1133_1_648 ec5220_1133_1_652

@[reducible] noncomputable def ec5220_1133_1_779 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_775

@[reducible] noncomputable def ec5220_1133_1_780 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_777

@[reducible] noncomputable def ec5220_1133_1_781 :
    Nat :=
  Nat.add ec5220_1133_1_651 ec5220_1133_1_655

@[reducible] noncomputable def ec5220_1133_1_782 :
    Nat :=
  Nat.add ec5220_1133_1_671 ec5220_1133_1_587

@[reducible] noncomputable def ec5220_1133_1_783 :
    Nat :=
  Nat.add ec5220_1133_1_668 ec5220_1133_1_608

@[reducible] noncomputable def ec5220_1133_1_792 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_783

@[reducible] noncomputable def ec5220_1133_1_793 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_782

@[reducible] noncomputable def ec5220_1133_1_794 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_781

@[reducible] noncomputable def ec5220_1133_1_795 :
    Nat :=
  Nat.add ec5220_1133_1_539 ec5220_1133_1_733

@[reducible] noncomputable def ec5220_1133_1_796 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_795

@[reducible] noncomputable def ec5220_1133_1_797 :
    Nat :=
  Nat.add ec5220_1133_1_666 ec5220_1133_1_654

@[reducible] noncomputable def ec5220_1133_1_798 :
    Nat :=
  Nat.add ec5220_1133_1_658 ec5220_1133_1_662

@[reducible] noncomputable def ec5220_1133_1_800 :
    Nat :=
  Nat.add ec5220_1133_1_557 ec5220_1133_1_737

@[reducible] noncomputable def ec5220_1133_1_805 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_797

@[reducible] noncomputable def ec5220_1133_1_810 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_800

@[reducible] noncomputable def ec5220_1133_1_838 :
    Nat :=
  Nat.add ec5220_1133_1_776 ec5220_1133_1_568

@[reducible] noncomputable def ec5220_1133_1_839 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_838

@[reducible] noncomputable def ec5220_1133_1_840 :
    Nat :=
  Nat.add ec5220_1133_1_631 ec5220_1133_1_778

@[reducible] noncomputable def ec5220_1133_1_841 :
    Nat :=
  Nat.add ec5220_1133_1_810 ec5220_1133_1_549

@[reducible] noncomputable def ec5220_1133_1_842 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_840

@[reducible] noncomputable def ec5220_1133_1_843 :
    Nat :=
  Nat.add ec5220_1133_1_649 ec5220_1133_1_798

@[reducible] noncomputable def ec5220_1133_1_845 :
    Nat :=
  Nat.add ec5220_1133_1_726 ec5220_1133_1_767

@[reducible] noncomputable def ec5220_1133_1_846 :
    Nat :=
  ec5220_1133_1_28 ec5220_1133_1_843

@[reducible] noncomputable def ec5220_1133_1_875 :
    Nat :=
  Nat.add ec5220_1133_1_746 ec5220_1133_1_793

@[reducible] noncomputable def ec5220_1133_1_885 :
    Nat :=
  Nat.add ec5220_1133_1_770 ec5220_1133_1_792

@[reducible] noncomputable def ec5220_1133_1_892 :
    Nat :=
  Nat.add ec5220_1133_1_794 ec5220_1133_1_780

@[reducible] noncomputable def ec5220_1133_1_893 :
    Nat :=
  Nat.add ec5220_1133_1_740 ec5220_1133_1_846

@[reducible] noncomputable def ec5220_1133_1_895 :
    Nat :=
  Nat.add ec5220_1133_1_779 ec5220_1133_1_839

@[reducible] noncomputable def ec5220_1133_1_900 :
    Nat :=
  Nat.add ec5220_1133_1_842 ec5220_1133_1_796

@[reducible] noncomputable def ec5220_1133_1_904 :
    Nat :=
  Nat.add ec5220_1133_1_766 ec5220_1133_1_875

@[reducible] noncomputable def ec5220_1133_1_911 :
    Nat :=
  Nat.add ec5220_1133_1_841 ec5220_1133_1_845

@[reducible] noncomputable def ec5220_1133_1_912 :
    Nat :=
  Nat.add ec5220_1133_1_805 ec5220_1133_1_885

@[reducible] noncomputable def ec5220_1133_1_917 :
    Nat :=
  Nat.add ec5220_1133_1_757 ec5220_1133_1_900

@[reducible] noncomputable def ec5220_1133_1_928 :
    Nat :=
  Nat.add ec5220_1133_1_892 ec5220_1133_1_912

@[reducible] noncomputable def ec5220_1133_1_929 :
    Nat :=
  Nat.add ec5220_1133_1_895 ec5220_1133_1_904

@[reducible] noncomputable def ec5220_1133_1_935 :
    Nat :=
  Nat.add ec5220_1133_1_893 ec5220_1133_1_917

@[reducible] noncomputable def ec5220_1133_1_962 :
    Nat :=
  Nat.add ec5220_1133_1_911 ec5220_1133_1_928

@[reducible] noncomputable def ec5220_1133_1_968 :
    Nat :=
  Nat.add ec5220_1133_1_929 ec5220_1133_1_935

@[reducible] noncomputable def ec5220_1183_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1183_1_16

@[reducible] noncomputable def ec5220_1183_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec5220_1183_1_9

@[reducible] noncomputable def ec5220_1183_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1183_1_16

@[reducible] noncomputable def ec5220_1183_1_23 :
    Nat :=
  ec5220_1183_1_21 (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_25 :
    Nat :=
  ec5220_1183_1_19 (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_26 :
    Nat :=
  ec5220_1183_1_21 ec5220_1183_1_4

@[reducible] noncomputable def ec5220_1183_1_27 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1183_1_23

@[reducible] noncomputable def ec5220_1183_1_29 :
    Nat :=
  Nat.mul (nat_lit 10000) ec5220_1183_1_25

@[reducible] noncomputable def ec5220_1183_1_32 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec5220_1183_1_27

@[reducible] noncomputable def ec5220_1183_1_41 :
    Nat :=
  Nat.add ec5220_1183_1_29 ec5220_1183_1_26

@[reducible] noncomputable def ec5220_1183_1_55 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec5220_1183_1_52

@[reducible] noncomputable def ec5220_1183_1_56 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec5220_1183_1_52

@[reducible] noncomputable def ec5220_1183_1_57 :
    Nat :=
  ec5220_1183_1_55 (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_59 :
    Nat :=
  ec5220_1183_1_56 (nat_lit 1)

@[reducible] noncomputable def ec5220_1183_1_61 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_5

@[reducible] noncomputable def ec5220_1183_1_62 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_5

@[reducible] noncomputable def ec5220_1183_1_63 :
    Nat :=
  Nat.add (nat_lit 0) ec5220_1183_1_62

@[reducible] noncomputable def ec5220_1183_1_64 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_18

@[reducible] noncomputable def ec5220_1183_1_65 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_18

@[reducible] noncomputable def ec5220_1183_1_66 :
    Nat :=
  Nat.mul (nat_lit 200) ec5220_1183_1_64

@[reducible] noncomputable def ec5220_1183_1_67 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_24

@[reducible] noncomputable def ec5220_1183_1_68 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_24

@[reducible] noncomputable def ec5220_1183_1_69 :
    Nat :=
  Nat.mul (nat_lit 250) ec5220_1183_1_65

@[reducible] noncomputable def ec5220_1183_1_70 :
    Nat :=
  ec5220_1183_1_3 ec5220_1183_1_63

@[reducible] noncomputable def ec5220_1183_1_71 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_28

@[reducible] noncomputable def ec5220_1183_1_72 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_28

@[reducible] noncomputable def ec5220_1183_1_74 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_30

@[reducible] noncomputable def ec5220_1183_1_75 :
    Nat :=
  Nat.mul (nat_lit 594) ec5220_1183_1_71

@[reducible] noncomputable def ec5220_1183_1_76 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_30

@[reducible] noncomputable def ec5220_1183_1_79 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_34

@[reducible] noncomputable def ec5220_1183_1_80 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_34

@[reducible] noncomputable def ec5220_1183_1_81 :
    Nat :=
  Nat.mul (nat_lit 4) ec5220_1183_1_79

@[reducible] noncomputable def ec5220_1183_1_82 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_36

@[reducible] noncomputable def ec5220_1183_1_83 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_36

@[reducible] noncomputable def ec5220_1183_1_84 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_38

@[reducible] noncomputable def ec5220_1183_1_85 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_38

@[reducible] noncomputable def ec5220_1183_1_86 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_39

@[reducible] noncomputable def ec5220_1183_1_87 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_39

@[reducible] noncomputable def ec5220_1183_1_88 :
    Nat :=
  Nat.mul (nat_lit 256) ec5220_1183_1_85

@[reducible] noncomputable def ec5220_1183_1_89 :
    Nat :=
  Nat.mul (nat_lit 4) ec5220_1183_1_84

@[reducible] noncomputable def ec5220_1183_1_90 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_45

@[reducible] noncomputable def ec5220_1183_1_91 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_45

@[reducible] noncomputable def ec5220_1183_1_92 :
    Nat :=
  ec5220_1183_1_55 ec5220_1183_1_50

@[reducible] noncomputable def ec5220_1183_1_93 :
    Nat :=
  ec5220_1183_1_56 ec5220_1183_1_50

@[reducible] noncomputable def ec5220_1183_1_100 :
    Nat :=
  Nat.add ec5220_1183_1_69 ec5220_1183_1_59

@[reducible] noncomputable def ec5220_1183_1_101 :
    Nat :=
  ec5220_1183_1_6 ec5220_1183_1_100

@[reducible] noncomputable def ec5220_1183_1_102 :
    Nat :=
  Nat.add ec5220_1183_1_67 ec5220_1183_1_64

@[reducible] noncomputable def ec5220_1183_1_103 :
    Nat :=
  Nat.add ec5220_1183_1_61 ec5220_1183_1_72

@[reducible] noncomputable def ec5220_1183_1_104 :
    Nat :=
  ec5220_1183_1_3 ec5220_1183_1_103

@[reducible] noncomputable def ec5220_1183_1_105 :
    Nat :=
  ec5220_1183_1_1 ec5220_1183_1_102

@[reducible] noncomputable def ec5220_1183_1_106 :
    Nat :=
  Nat.add ec5220_1183_1_76 ec5220_1183_1_68

@[reducible] noncomputable def ec5220_1183_1_107 :
    Nat :=
  ec5220_1183_1_1 ec5220_1183_1_106

@[reducible] noncomputable def ec5220_1183_1_108 :
    Nat :=
  Nat.add ec5220_1183_1_71 ec5220_1183_1_80

@[reducible] noncomputable def ec5220_1183_1_109 :
    Nat :=
  Nat.add ec5220_1183_1_92 ec5220_1183_1_57

@[reducible] noncomputable def ec5220_1183_1_110 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6399)) ec5220_1183_1_108

@[reducible] noncomputable def ec5220_1183_1_111 :
    Nat :=
  ec5220_1183_1_6 ec5220_1183_1_109

@[reducible] noncomputable def ec5220_1183_1_112 :
    Nat :=
  Nat.add ec5220_1183_1_90 ec5220_1183_1_66

@[reducible] noncomputable def ec5220_1183_1_113 :
    Nat :=
  Nat.add ec5220_1183_1_81 ec5220_1183_1_82

@[reducible] noncomputable def ec5220_1183_1_114 :
    Nat :=
  Nat.add ec5220_1183_1_75 ec5220_1183_1_88

@[reducible] noncomputable def ec5220_1183_1_115 :
    Nat :=
  ec5220_1183_1_6 ec5220_1183_1_112

@[reducible] noncomputable def ec5220_1183_1_116 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec5220_1183_1_114

@[reducible] noncomputable def ec5220_1183_1_117 :
    Nat :=
  Nat.add ec5220_1183_1_89 ec5220_1183_1_83

@[reducible] noncomputable def ec5220_1183_1_118 :
    Nat :=
  ec5220_1183_1_1 ec5220_1183_1_117

@[reducible] noncomputable def ec5220_1183_1_119 :
    Nat :=
  Nat.add ec5220_1183_1_91 ec5220_1183_1_87

@[reducible] noncomputable def ec5220_1183_1_120 :
    Nat :=
  Nat.add ec5220_1183_1_86 ec5220_1183_1_93

@[reducible] noncomputable def ec5220_1183_1_121 :
    Nat :=
  ec5220_1183_1_6 ec5220_1183_1_119

@[reducible] noncomputable def ec5220_1183_1_123 :
    Nat :=
  ec5220_1183_1_6 ec5220_1183_1_120

@[reducible] noncomputable def ec5220_1183_1_124 :
    Nat :=
  Nat.add ec5220_1183_1_70 ec5220_1183_1_104

@[reducible] noncomputable def ec5220_1183_1_125 :
    Nat :=
  Nat.add ec5220_1183_1_113 ec5220_1183_1_74

@[reducible] noncomputable def ec5220_1183_1_126 :
    Nat :=
  ec5220_1183_1_1 ec5220_1183_1_125

@[reducible] noncomputable def ec5220_1183_1_129 :
    Nat :=
  Nat.add ec5220_1183_1_116 ec5220_1183_1_105

@[reducible] noncomputable def ec5220_1183_1_131 :
    Nat :=
  Nat.add ec5220_1183_1_111 ec5220_1183_1_115

@[reducible] noncomputable def ec5220_1183_1_133 :
    Nat :=
  Nat.add ec5220_1183_1_110 ec5220_1183_1_118

@[reducible] noncomputable def ec5220_1183_1_135 :
    Nat :=
  Nat.add ec5220_1183_1_107 ec5220_1183_1_126

@[reducible] noncomputable def ec5220_1183_1_136 :
    Nat :=
  Nat.add ec5220_1183_1_123 ec5220_1183_1_124

@[reducible] noncomputable def ec5220_1183_1_139 :
    Nat :=
  Nat.add ec5220_1183_1_121 ec5220_1183_1_131

@[reducible] noncomputable def ec5220_1183_1_140 :
    Nat :=
  Nat.add ec5220_1183_1_101 ec5220_1183_1_135

@[reducible] noncomputable def ec5220_1183_1_142 :
    Nat :=
  Nat.add ec5220_1183_1_133 ec5220_1183_1_129

@[reducible] noncomputable def ec5220_1183_1_156 :
    Nat :=
  Nat.add ec5220_1183_1_136 ec5220_1183_1_139

@[reducible] noncomputable def ec5220_1183_1_157 :
    Nat :=
  Nat.add ec5220_1183_1_140 ec5220_1183_1_142

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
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

@[reducible] noncomputable def ec9403_2955_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_2955_1_21

@[reducible] noncomputable def ec9403_2955_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9403_2955_1_13

@[reducible] noncomputable def ec9403_2955_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_2955_1_21

@[reducible] noncomputable def ec9403_2955_1_29 :
    Nat :=
  ec9403_2955_1_27 (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_32 :
    Nat :=
  ec9403_2955_1_25 (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_35 :
    Nat :=
  ec9403_2955_1_25 ec9403_2955_1_6

@[reducible] noncomputable def ec9403_2955_1_36 :
    Nat :=
  Nat.mul (nat_lit 10000) ec9403_2955_1_29

@[reducible] noncomputable def ec9403_2955_1_37 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_2955_1_32

@[reducible] noncomputable def ec9403_2955_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_2955_1_40

@[reducible] noncomputable def ec9403_2955_1_44 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec9403_2955_1_37

@[reducible] noncomputable def ec9403_2955_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_2955_1_40

@[reducible] noncomputable def ec9403_2955_1_48 :
    Nat :=
  ec9403_2955_1_43 (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_49 :
    Nat :=
  ec9403_2955_1_45 (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_52 :
    Nat :=
  ec9403_2955_1_45 ec9403_2955_1_2

@[reducible] noncomputable def ec9403_2955_1_54 :
    Nat :=
  ec9403_2955_1_43 ec9403_2955_1_2

@[reducible] noncomputable def ec9403_2955_1_56 :
    Nat :=
  ec9403_2955_1_43 ec9403_2955_1_17

@[reducible] noncomputable def ec9403_2955_1_58 :
    Nat :=
  ec9403_2955_1_45 ec9403_2955_1_17

@[reducible] noncomputable def ec9403_2955_1_59 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_2955_1_54

@[reducible] noncomputable def ec9403_2955_1_63 :
    Nat :=
  ec9403_2955_1_43 ec9403_2955_1_28

@[reducible] noncomputable def ec9403_2955_1_64 :
    Nat :=
  ec9403_2955_1_45 ec9403_2955_1_28

@[reducible] noncomputable def ec9403_2955_1_65 :
    Nat :=
  Nat.add ec9403_2955_1_36 ec9403_2955_1_35

@[reducible] noncomputable def ec9403_2955_1_70 :
    Nat :=
  ec9403_2955_1_45 ec9403_2955_1_34

@[reducible] noncomputable def ec9403_2955_1_71 :
    Nat :=
  Nat.mul (nat_lit 2) ec9403_2955_1_63

@[reducible] noncomputable def ec9403_2955_1_73 :
    Nat :=
  ec9403_2955_1_43 ec9403_2955_1_34

@[reducible] noncomputable def ec9403_2955_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec9403_2955_1_69

@[reducible] noncomputable def ec9403_2955_1_92 :
    Nat :=
  Nat.add ec9403_2955_1_48 ec9403_2955_1_48

@[reducible] noncomputable def ec9403_2955_1_103 :
    Nat :=
  Nat.add ec9403_2955_1_52 ec9403_2955_1_56

@[reducible] noncomputable def ec9403_2955_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_2955_1_102

@[reducible] noncomputable def ec9403_2955_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_2955_1_102

@[reducible] noncomputable def ec9403_2955_1_106 :
    Nat :=
  ec9403_2955_1_104 (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_107 :
    Nat :=
  ec9403_2955_1_105 (nat_lit 1)

@[reducible] noncomputable def ec9403_2955_1_109 :
    Nat :=
  ec9403_2955_1_5 ec9403_2955_1_103

@[reducible] noncomputable def ec9403_2955_1_111 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_2955_1_106

@[reducible] noncomputable def ec9403_2955_1_112 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_9

@[reducible] noncomputable def ec9403_2955_1_113 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_9

@[reducible] noncomputable def ec9403_2955_1_116 :
    Nat :=
  Nat.mul (nat_lit 3) ec9403_2955_1_113

@[reducible] noncomputable def ec9403_2955_1_117 :
    Nat :=
  Nat.mul (nat_lit 594) ec9403_2955_1_112

@[reducible] noncomputable def ec9403_2955_1_118 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_16

@[reducible] noncomputable def ec9403_2955_1_120 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_16

@[reducible] noncomputable def ec9403_2955_1_121 :
    Nat :=
  ec9403_2955_1_7 ec9403_2955_1_111

@[reducible] noncomputable def ec9403_2955_1_122 :
    Nat :=
  Nat.add ec9403_2955_1_63 ec9403_2955_1_73

@[reducible] noncomputable def ec9403_2955_1_123 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_33

@[reducible] noncomputable def ec9403_2955_1_124 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_33

@[reducible] noncomputable def ec9403_2955_1_125 :
    Nat :=
  Nat.add ec9403_2955_1_70 ec9403_2955_1_71

@[reducible] noncomputable def ec9403_2955_1_126 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_2955_1_124

@[reducible] noncomputable def ec9403_2955_1_127 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_38

@[reducible] noncomputable def ec9403_2955_1_128 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_38

@[reducible] noncomputable def ec9403_2955_1_129 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_42

@[reducible] noncomputable def ec9403_2955_1_130 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_42

@[reducible] noncomputable def ec9403_2955_1_131 :
    Nat :=
  ec9403_2955_1_5 ec9403_2955_1_125

@[reducible] noncomputable def ec9403_2955_1_132 :
    Nat :=
  Nat.add ec9403_2955_1_64 ec9403_2955_1_92

@[reducible] noncomputable def ec9403_2955_1_133 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_47

@[reducible] noncomputable def ec9403_2955_1_134 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_47

@[reducible] noncomputable def ec9403_2955_1_135 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_53

@[reducible] noncomputable def ec9403_2955_1_136 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_53

@[reducible] noncomputable def ec9403_2955_1_137 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11)) ec9403_2955_1_132

@[reducible] noncomputable def ec9403_2955_1_139 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_57

@[reducible] noncomputable def ec9403_2955_1_140 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_57

@[reducible] noncomputable def ec9403_2955_1_143 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_60

@[reducible] noncomputable def ec9403_2955_1_144 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_60

@[reducible] noncomputable def ec9403_2955_1_145 :
    Nat :=
  Nat.add ec9403_2955_1_59 ec9403_2955_1_109

@[reducible] noncomputable def ec9403_2955_1_146 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_72

@[reducible] noncomputable def ec9403_2955_1_147 :
    Nat :=
  Nat.mul (nat_lit 256) ec9403_2955_1_143

@[reducible] noncomputable def ec9403_2955_1_148 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_72

@[reducible] noncomputable def ec9403_2955_1_149 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_2955_1_144

@[reducible] noncomputable def ec9403_2955_1_151 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_83

@[reducible] noncomputable def ec9403_2955_1_153 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_83

@[reducible] noncomputable def ec9403_2955_1_156 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_88

@[reducible] noncomputable def ec9403_2955_1_157 :
    Nat :=
  Nat.mul (nat_lit 200) ec9403_2955_1_151

@[reducible] noncomputable def ec9403_2955_1_158 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_88

@[reducible] noncomputable def ec9403_2955_1_159 :
    Nat :=
  Nat.mul (nat_lit 250) ec9403_2955_1_153

@[reducible] noncomputable def ec9403_2955_1_162 :
    Nat :=
  Nat.mul (nat_lit 12) ec9403_2955_1_151

@[reducible] noncomputable def ec9403_2955_1_164 :
    Nat :=
  Nat.add ec9403_2955_1_58 ec9403_2955_1_122

@[reducible] noncomputable def ec9403_2955_1_166 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_93

@[reducible] noncomputable def ec9403_2955_1_167 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_93

@[reducible] noncomputable def ec9403_2955_1_168 :
    Nat :=
  ec9403_2955_1_5 ec9403_2955_1_164

@[reducible] noncomputable def ec9403_2955_1_169 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_99

@[reducible] noncomputable def ec9403_2955_1_170 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_99

@[reducible] noncomputable def ec9403_2955_1_171 :
    Nat :=
  ec9403_2955_1_104 ec9403_2955_1_100

@[reducible] noncomputable def ec9403_2955_1_172 :
    Nat :=
  ec9403_2955_1_105 ec9403_2955_1_100

@[reducible] noncomputable def ec9403_2955_1_173 :
    Nat :=
  Nat.add ec9403_2955_1_107 ec9403_2955_1_113

@[reducible] noncomputable def ec9403_2955_1_174 :
    Nat :=
  ec9403_2955_1_7 ec9403_2955_1_173

@[reducible] noncomputable def ec9403_2955_1_175 :
    Nat :=
  Nat.add ec9403_2955_1_112 ec9403_2955_1_123

@[reducible] noncomputable def ec9403_2955_1_177 :
    Nat :=
  Nat.add ec9403_2955_1_120 ec9403_2955_1_116

@[reducible] noncomputable def ec9403_2955_1_178 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4863)) ec9403_2955_1_175

@[reducible] noncomputable def ec9403_2955_1_183 :
    Nat :=
  Nat.add ec9403_2955_1_134 ec9403_2955_1_128

@[reducible] noncomputable def ec9403_2955_1_184 :
    Nat :=
  ec9403_2955_1_4 ec9403_2955_1_183

@[reducible] noncomputable def ec9403_2955_1_185 :
    Nat :=
  Nat.add ec9403_2955_1_126 ec9403_2955_1_139

@[reducible] noncomputable def ec9403_2955_1_186 :
    Nat :=
  Nat.add ec9403_2955_1_117 ec9403_2955_1_147

@[reducible] noncomputable def ec9403_2955_1_187 :
    Nat :=
  Nat.add ec9403_2955_1_136 ec9403_2955_1_130

@[reducible] noncomputable def ec9403_2955_1_188 :
    Nat :=
  Nat.add ec9403_2955_1_137 ec9403_2955_1_131

@[reducible] noncomputable def ec9403_2955_1_189 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18)) ec9403_2955_1_186

@[reducible] noncomputable def ec9403_2955_1_190 :
    Nat :=
  ec9403_2955_1_8 ec9403_2955_1_187

@[reducible] noncomputable def ec9403_2955_1_191 :
    Nat :=
  Nat.add ec9403_2955_1_127 ec9403_2955_1_151

@[reducible] noncomputable def ec9403_2955_1_193 :
    Nat :=
  ec9403_2955_1_4 ec9403_2955_1_191

@[reducible] noncomputable def ec9403_2955_1_194 :
    Nat :=
  Nat.add ec9403_2955_1_149 ec9403_2955_1_140

@[reducible] noncomputable def ec9403_2955_1_195 :
    Nat :=
  Nat.add ec9403_2955_1_135 ec9403_2955_1_162

@[reducible] noncomputable def ec9403_2955_1_196 :
    Nat :=
  ec9403_2955_1_4 ec9403_2955_1_194

@[reducible] noncomputable def ec9403_2955_1_198 :
    Nat :=
  ec9403_2955_1_8 ec9403_2955_1_195

@[reducible] noncomputable def ec9403_2955_1_202 :
    Nat :=
  Nat.add ec9403_2955_1_148 ec9403_2955_1_156

@[reducible] noncomputable def ec9403_2955_1_203 :
    Nat :=
  ec9403_2955_1_8 ec9403_2955_1_202

@[reducible] noncomputable def ec9403_2955_1_204 :
    Nat :=
  Nat.add ec9403_2955_1_146 ec9403_2955_1_169

@[reducible] noncomputable def ec9403_2955_1_205 :
    Nat :=
  Nat.add ec9403_2955_1_166 ec9403_2955_1_157

@[reducible] noncomputable def ec9403_2955_1_206 :
    Nat :=
  Nat.add ec9403_2955_1_167 ec9403_2955_1_158

@[reducible] noncomputable def ec9403_2955_1_207 :
    Nat :=
  ec9403_2955_1_8 ec9403_2955_1_206

@[reducible] noncomputable def ec9403_2955_1_208 :
    Nat :=
  ec9403_2955_1_8 ec9403_2955_1_205

@[reducible] noncomputable def ec9403_2955_1_209 :
    Nat :=
  Nat.add ec9403_2955_1_159 ec9403_2955_1_171

@[reducible] noncomputable def ec9403_2955_1_210 :
    Nat :=
  Nat.add ec9403_2955_1_129 ec9403_2955_1_177

@[reducible] noncomputable def ec9403_2955_1_211 :
    Nat :=
  ec9403_2955_1_8 ec9403_2955_1_210

@[reducible] noncomputable def ec9403_2955_1_212 :
    Nat :=
  ec9403_2955_1_8 ec9403_2955_1_209

@[reducible] noncomputable def ec9403_2955_1_213 :
    Nat :=
  Nat.add ec9403_2955_1_170 ec9403_2955_1_172

@[reducible] noncomputable def ec9403_2955_1_214 :
    Nat :=
  ec9403_2955_1_8 ec9403_2955_1_213

@[reducible] noncomputable def ec9403_2955_1_215 :
    Nat :=
  Nat.add ec9403_2955_1_189 ec9403_2955_1_121

@[reducible] noncomputable def ec9403_2955_1_218 :
    Nat :=
  Nat.add ec9403_2955_1_185 ec9403_2955_1_133

@[reducible] noncomputable def ec9403_2955_1_220 :
    Nat :=
  ec9403_2955_1_4 ec9403_2955_1_218

@[reducible] noncomputable def ec9403_2955_1_222 :
    Nat :=
  Nat.add ec9403_2955_1_118 ec9403_2955_1_204

@[reducible] noncomputable def ec9403_2955_1_223 :
    Nat :=
  Nat.add ec9403_2955_1_168 ec9403_2955_1_188

@[reducible] noncomputable def ec9403_2955_1_224 :
    Nat :=
  ec9403_2955_1_8 ec9403_2955_1_222

@[reducible] noncomputable def ec9403_2955_1_228 :
    Nat :=
  Nat.add ec9403_2955_1_174 ec9403_2955_1_190

@[reducible] noncomputable def ec9403_2955_1_229 :
    Nat :=
  Nat.add ec9403_2955_1_178 ec9403_2955_1_184

@[reducible] noncomputable def ec9403_2955_1_235 :
    Nat :=
  Nat.add ec9403_2955_1_198 ec9403_2955_1_203

@[reducible] noncomputable def ec9403_2955_1_236 :
    Nat :=
  Nat.add ec9403_2955_1_208 ec9403_2955_1_212

@[reducible] noncomputable def ec9403_2955_1_237 :
    Nat :=
  Nat.add ec9403_2955_1_207 ec9403_2955_1_214

@[reducible] noncomputable def ec9403_2955_1_238 :
    Nat :=
  Nat.add ec9403_2955_1_220 ec9403_2955_1_196

@[reducible] noncomputable def ec9403_2955_1_242 :
    Nat :=
  Nat.add ec9403_2955_1_224 ec9403_2955_1_211

@[reducible] noncomputable def ec9403_2955_1_244 :
    Nat :=
  Nat.add ec9403_2955_1_215 ec9403_2955_1_228

@[reducible] noncomputable def ec9403_2955_1_248 :
    Nat :=
  Nat.add ec9403_2955_1_193 ec9403_2955_1_242

@[reducible] noncomputable def ec9403_2955_1_249 :
    Nat :=
  Nat.add ec9403_2955_1_236 ec9403_2955_1_229

@[reducible] noncomputable def ec9403_2955_1_252 :
    Nat :=
  Nat.add ec9403_2955_1_235 ec9403_2955_1_237

@[reducible] noncomputable def ec9403_2955_1_279 :
    Nat :=
  Nat.add ec9403_2955_1_238 ec9403_2955_1_248

@[reducible] noncomputable def ec9403_2955_1_281 :
    Nat :=
  Nat.add ec9403_2955_1_244 ec9403_2955_1_252

@[reducible] noncomputable def ec9403_2955_1_282 :
    Nat :=
  Nat.add ec9403_2955_1_249 ec9403_2955_1_279

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {P X Y : Plane}

@[reducible] noncomputable def ec9403_4037_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_23 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_23 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec9403_4037_1_30

@[reducible] noncomputable def ec9403_4037_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9403_4037_1_30

@[reducible] noncomputable def ec9403_4037_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec9403_4037_1_30

@[reducible] noncomputable def ec9403_4037_1_62 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_48

@[reducible] noncomputable def ec9403_4037_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_38

@[reducible] noncomputable def ec9403_4037_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_32

@[reducible] noncomputable def ec9403_4037_1_65 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_55

@[reducible] noncomputable def ec9403_4037_1_66 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_32

@[reducible] noncomputable def ec9403_4037_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_48

@[reducible] noncomputable def ec9403_4037_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_55

@[reducible] noncomputable def ec9403_4037_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec9403_4037_1_27

@[reducible] noncomputable def ec9403_4037_1_70 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9403_4037_1_31

@[reducible] noncomputable def ec9403_4037_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_38

@[reducible] noncomputable def ec9403_4037_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec9403_4037_1_29

@[reducible] noncomputable def ec9403_4037_1_79 :
    Nat :=
  ec9403_4037_1_66 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_81 :
    Nat :=
  ec9403_4037_1_65 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_83 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_4037_1_34

@[reducible] noncomputable def ec9403_4037_1_85 :
    Nat :=
  ec9403_4037_1_62 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_90 :
    Nat :=
  ec9403_4037_1_64 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_94 :
    Nat :=
  ec9403_4037_1_67 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_95 :
    Nat :=
  ec9403_4037_1_68 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_97 :
    Nat :=
  ec9403_4037_1_71 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_99 :
    Nat :=
  Nat.add ec9403_4037_1_51 (nat_lit 0)

@[reducible] noncomputable def ec9403_4037_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_74

@[reducible] noncomputable def ec9403_4037_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_98

@[reducible] noncomputable def ec9403_4037_1_103 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_92

@[reducible] noncomputable def ec9403_4037_1_104 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_98

@[reducible] noncomputable def ec9403_4037_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_80

@[reducible] noncomputable def ec9403_4037_1_108 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_92

@[reducible] noncomputable def ec9403_4037_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_74

@[reducible] noncomputable def ec9403_4037_1_110 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_80

@[reducible] noncomputable def ec9403_4037_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_78

@[reducible] noncomputable def ec9403_4037_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_78

@[reducible] noncomputable def ec9403_4037_1_117 :
    Nat :=
  ec9403_4037_1_68 ec9403_4037_1_25

@[reducible] noncomputable def ec9403_4037_1_119 :
    Nat :=
  ec9403_4037_1_108 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_120 :
    Nat :=
  Nat.mul (nat_lit 10000) ec9403_4037_1_79

@[reducible] noncomputable def ec9403_4037_1_122 :
    Nat :=
  ec9403_4037_1_100 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_124 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_4037_1_94

@[reducible] noncomputable def ec9403_4037_1_126 :
    Nat :=
  ec9403_4037_1_109 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_127 :
    Nat :=
  ec9403_4037_1_104 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_129 :
    Nat :=
  ec9403_4037_1_67 ec9403_4037_1_24

@[reducible] noncomputable def ec9403_4037_1_130 :
    Nat :=
  ec9403_4037_1_64 ec9403_4037_1_21

@[reducible] noncomputable def ec9403_4037_1_132 :
    Nat :=
  ec9403_4037_1_111 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_133 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_4037_1_95

@[reducible] noncomputable def ec9403_4037_1_134 :
    Nat :=
  ec9403_4037_1_71 ec9403_4037_1_22

@[reducible] noncomputable def ec9403_4037_1_136 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec9403_4037_1_81

@[reducible] noncomputable def ec9403_4037_1_138 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_4037_1_90

@[reducible] noncomputable def ec9403_4037_1_140 :
    Nat :=
  Nat.mul (nat_lit 2) ec9403_4037_1_85

@[reducible] noncomputable def ec9403_4037_1_141 :
    Nat :=
  ec9403_4037_1_102 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_142 :
    Nat :=
  ec9403_4037_1_105 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_143 :
    Nat :=
  ec9403_4037_1_115 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_144 :
    Nat :=
  ec9403_4037_1_63 ec9403_4037_1_22

@[reducible] noncomputable def ec9403_4037_1_147 :
    Nat :=
  ec9403_4037_1_110 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_149 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_121

@[reducible] noncomputable def ec9403_4037_1_150 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_148

@[reducible] noncomputable def ec9403_4037_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_118

@[reducible] noncomputable def ec9403_4037_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_118

@[reducible] noncomputable def ec9403_4037_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_148

@[reducible] noncomputable def ec9403_4037_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_121

@[reducible] noncomputable def ec9403_4037_1_155 :
    Nat :=
  ec9403_4037_1_109 ec9403_4037_1_13

@[reducible] noncomputable def ec9403_4037_1_156 :
    Nat :=
  ec9403_4037_1_104 ec9403_4037_1_5

@[reducible] noncomputable def ec9403_4037_1_158 :
    Nat :=
  Nat.mul (nat_lit 425) ec9403_4037_1_147

@[reducible] noncomputable def ec9403_4037_1_159 :
    Nat :=
  ec9403_4037_1_103 ec9403_4037_1_24

@[reducible] noncomputable def ec9403_4037_1_162 :
    Nat :=
  ec9403_4037_1_152 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_163 :
    Nat :=
  ec9403_4037_1_151 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_165 :
    Nat :=
  Nat.mul (nat_lit 425) ec9403_4037_1_122

@[reducible] noncomputable def ec9403_4037_1_166 :
    Nat :=
  ec9403_4037_1_149 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_169 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_4037_1_70 ec9403_4037_1_27

@[reducible] noncomputable def ec9403_4037_1_170 :
    Nat :=
  ec9403_4037_1_110 ec9403_4037_1_4

@[reducible] noncomputable def ec9403_4037_1_172 :
    Nat :=
  ec9403_4037_1_100 ec9403_4037_1_13

@[reducible] noncomputable def ec9403_4037_1_174 :
    Nat :=
  Nat.mul (nat_lit 425) ec9403_4037_1_142

@[reducible] noncomputable def ec9403_4037_1_175 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_4037_1_134

@[reducible] noncomputable def ec9403_4037_1_176 :
    Nat :=
  Nat.mul (nat_lit 297) ec9403_4037_1_127

@[reducible] noncomputable def ec9403_4037_1_179 :
    Nat :=
  ec9403_4037_1_111 ec9403_4037_1_1

@[reducible] noncomputable def ec9403_4037_1_180 :
    Nat :=
  ec9403_4037_1_115 ec9403_4037_1_1

@[reducible] noncomputable def ec9403_4037_1_181 :
    Nat :=
  ec9403_4037_1_108 ec9403_4037_1_24

@[reducible] noncomputable def ec9403_4037_1_184 :
    Nat :=
  ec9403_4037_1_150 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_185 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_4037_1_144

@[reducible] noncomputable def ec9403_4037_1_186 :
    Nat :=
  ec9403_4037_1_153 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_187 :
    Nat :=
  ec9403_4037_1_105 ec9403_4037_1_4

@[reducible] noncomputable def ec9403_4037_1_188 :
    Nat :=
  ec9403_4037_1_102 ec9403_4037_1_5

@[reducible] noncomputable def ec9403_4037_1_189 :
    Nat :=
  ec9403_4037_1_154 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_190 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551614)) ec9403_4037_1_133

@[reducible] noncomputable def ec9403_4037_1_191 :
    Nat → Nat :=
  Nat.add ec9403_4037_1_174

@[reducible] noncomputable def ec9403_4037_1_194 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec9403_4037_1_138

@[reducible] noncomputable def ec9403_4037_1_197 :
    Nat :=
  ec9403_4037_1_0 ec9403_4037_1_124

@[reducible] noncomputable def ec9403_4037_1_200 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_4037_1_184

@[reducible] noncomputable def ec9403_4037_1_201 :
    Nat :=
  ec9403_4037_1_115 ec9403_4037_1_52

@[reducible] noncomputable def ec9403_4037_1_202 :
    Nat :=
  ec9403_4037_1_105 ec9403_4037_1_47

@[reducible] noncomputable def ec9403_4037_1_203 :
    Nat :=
  ec9403_4037_1_151 ec9403_4037_1_17

@[reducible] noncomputable def ec9403_4037_1_204 :
    Nat :=
  ec9403_4037_1_154 ec9403_4037_1_2

@[reducible] noncomputable def ec9403_4037_1_205 :
    Nat :=
  ec9403_4037_1_109 ec9403_4037_1_36

@[reducible] noncomputable def ec9403_4037_1_206 :
    Nat :=
  ec9403_4037_1_104 ec9403_4037_1_44

@[reducible] noncomputable def ec9403_4037_1_207 :
    Nat :=
  Nat.mul (nat_lit 130) ec9403_4037_1_172

@[reducible] noncomputable def ec9403_4037_1_208 :
    Nat :=
  ec9403_4037_1_108 ec9403_4037_1_48

@[reducible] noncomputable def ec9403_4037_1_209 :
    Nat :=
  ec9403_4037_1_103 ec9403_4037_1_48

@[reducible] noncomputable def ec9403_4037_1_210 :
    Nat :=
  ec9403_4037_1_153 ec9403_4037_1_11

@[reducible] noncomputable def ec9403_4037_1_211 :
    Nat :=
  Nat.mul (nat_lit 2) ec9403_4037_1_189

@[reducible] noncomputable def ec9403_4037_1_212 :
    Nat :=
  ec9403_4037_1_102 ec9403_4037_1_44

@[reducible] noncomputable def ec9403_4037_1_213 :
    Nat :=
  Nat.mul (nat_lit 27625) ec9403_4037_1_186

@[reducible] noncomputable def ec9403_4037_1_214 :
    Nat :=
  ec9403_4037_1_149 ec9403_4037_1_2

@[reducible] noncomputable def ec9403_4037_1_215 :
    Nat :=
  ec9403_4037_1_110 ec9403_4037_1_47

@[reducible] noncomputable def ec9403_4037_1_216 :
    Nat :=
  Nat.add ec9403_4037_1_159 (nat_lit 0)

@[reducible] noncomputable def ec9403_4037_1_217 :
    Nat :=
  ec9403_4037_1_111 ec9403_4037_1_52

@[reducible] noncomputable def ec9403_4037_1_218 :
    Nat :=
  ec9403_4037_1_150 ec9403_4037_1_11

@[reducible] noncomputable def ec9403_4037_1_219 :
    Nat :=
  ec9403_4037_1_100 ec9403_4037_1_36

@[reducible] noncomputable def ec9403_4037_1_220 :
    Nat :=
  Nat.mul (nat_lit 594) ec9403_4037_1_180

@[reducible] noncomputable def ec9403_4037_1_221 :
    Nat :=
  Nat.mul (nat_lit 32) ec9403_4037_1_170

@[reducible] noncomputable def ec9403_4037_1_222 :
    Nat :=
  Nat.mul (nat_lit 32) ec9403_4037_1_155

@[reducible] noncomputable def ec9403_4037_1_223 :
    Nat :=
  ec9403_4037_1_152 ec9403_4037_1_17

@[reducible] noncomputable def ec9403_4037_1_228 :
    Nat :=
  ec9403_4037_1_19 ec9403_4037_1_175

@[reducible] noncomputable def ec9403_4037_1_234 :
    Nat :=
  Nat.mul (nat_lit 256) ec9403_4037_1_217

@[reducible] noncomputable def ec9403_4037_1_235 :
    Nat :=
  ec9403_4037_1_151 ec9403_4037_1_43

@[reducible] noncomputable def ec9403_4037_1_237 :
    Nat :=
  Nat.mul (nat_lit 128) ec9403_4037_1_212

@[reducible] noncomputable def ec9403_4037_1_238 :
    Nat :=
  ec9403_4037_1_149 ec9403_4037_1_37

@[reducible] noncomputable def ec9403_4037_1_239 :
    Nat :=
  ec9403_4037_1_152 ec9403_4037_1_43

@[reducible] noncomputable def ec9403_4037_1_240 :
    Nat :=
  Nat.mul (nat_lit 32) ec9403_4037_1_215

@[reducible] noncomputable def ec9403_4037_1_241 :
    Nat :=
  ec9403_4037_1_150 ec9403_4037_1_53

@[reducible] noncomputable def ec9403_4037_1_242 :
    Nat :=
  Nat.mul (nat_lit 297) ec9403_4037_1_203

@[reducible] noncomputable def ec9403_4037_1_243 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_4037_1_208

@[reducible] noncomputable def ec9403_4037_1_244 :
    Nat :=
  ec9403_4037_1_153 ec9403_4037_1_53

@[reducible] noncomputable def ec9403_4037_1_246 :
    Nat :=
  ec9403_4037_1_154 ec9403_4037_1_37

@[reducible] noncomputable def ec9403_4037_1_247 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_4037_1_206

@[reducible] noncomputable def ec9403_4037_1_248 :
    Nat :=
  Nat.add ec9403_4037_1_210 (nat_lit 0)

@[reducible] noncomputable def ec9403_4037_1_249 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 26600)) ec9403_4037_1_200

@[reducible] noncomputable def ec9403_4037_1_250 :
    Nat :=
  ec9403_4037_1_150 ec9403_4037_1_96

@[reducible] noncomputable def ec9403_4037_1_251 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_4037_1_235

@[reducible] noncomputable def ec9403_4037_1_253 :
    Nat :=
  ec9403_4037_1_152 ec9403_4037_1_75

@[reducible] noncomputable def ec9403_4037_1_254 :
    Nat :=
  ec9403_4037_1_151 ec9403_4037_1_75

@[reducible] noncomputable def ec9403_4037_1_255 :
    Nat :=
  ec9403_4037_1_154 ec9403_4037_1_93

@[reducible] noncomputable def ec9403_4037_1_256 :
    Nat :=
  ec9403_4037_1_149 ec9403_4037_1_93

@[reducible] noncomputable def ec9403_4037_1_258 :
    Nat :=
  Nat.mul (nat_lit 64) ec9403_4037_1_241

@[reducible] noncomputable def ec9403_4037_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 15)) ec9403_4037_1_248

@[reducible] noncomputable def ec9403_4037_1_260 :
    Nat :=
  Nat.add ec9403_4037_1_136 ec9403_4037_1_117

@[reducible] noncomputable def ec9403_4037_1_261 :
    Nat :=
  Nat.add ec9403_4037_1_185 ec9403_4037_1_97

@[reducible] noncomputable def ec9403_4037_1_262 :
    Nat :=
  Nat.add ec9403_4037_1_140 ec9403_4037_1_129

@[reducible] noncomputable def ec9403_4037_1_263 :
    Nat :=
  Nat.mul (nat_lit 16) ec9403_4037_1_250

@[reducible] noncomputable def ec9403_4037_1_267 :
    Nat :=
  Nat.mul (nat_lit 32) ec9403_4037_1_253

@[reducible] noncomputable def ec9403_4037_1_269 :
    Nat :=
  Nat.add ec9403_4037_1_120 ec9403_4037_1_130

@[reducible] noncomputable def ec9403_4037_1_283 :
    Nat :=
  Nat.add ec9403_4037_1_181 ec9403_4037_1_119

@[reducible] noncomputable def ec9403_4037_1_284 :
    Nat :=
  Nat.add ec9403_4037_1_143 ec9403_4037_1_179

@[reducible] noncomputable def ec9403_4037_1_298 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec9403_4037_1_282

@[reducible] noncomputable def ec9403_4037_1_299 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9403_4037_1_282

@[reducible] noncomputable def ec9403_4037_1_300 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec9403_4037_1_284

@[reducible] noncomputable def ec9403_4037_1_304 :
    Nat :=
  ec9403_4037_1_191 ec9403_4037_1_221

@[reducible] noncomputable def ec9403_4037_1_305 :
    Nat :=
  Nat.add ec9403_4037_1_187 ec9403_4037_1_215

@[reducible] noncomputable def ec9403_4037_1_307 :
    Nat :=
  Nat.add ec9403_4037_1_165 ec9403_4037_1_222

@[reducible] noncomputable def ec9403_4037_1_309 :
    Nat :=
  Nat.add ec9403_4037_1_214 ec9403_4037_1_166

@[reducible] noncomputable def ec9403_4037_1_310 :
    Nat :=
  Nat.add ec9403_4037_1_202 ec9403_4037_1_170

@[reducible] noncomputable def ec9403_4037_1_312 :
    Nat :=
  Nat.add ec9403_4037_1_207 ec9403_4037_1_205

@[reducible] noncomputable def ec9403_4037_1_314 :
    Nat :=
  Nat.add ec9403_4037_1_244 ec9403_4037_1_184

@[reducible] noncomputable def ec9403_4037_1_316 :
    Nat :=
  ec9403_4037_1_191 ec9403_4037_1_240

@[reducible] noncomputable def ec9403_4037_1_317 :
    Nat :=
  Nat.add ec9403_4037_1_247 ec9403_4037_1_188

@[reducible] noncomputable def ec9403_4037_1_318 :
    Nat :=
  Nat.add ec9403_4037_1_176 ec9403_4037_1_237

@[reducible] noncomputable def ec9403_4037_1_319 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_310

@[reducible] noncomputable def ec9403_4037_1_320 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 129)) ec9403_4037_1_307

@[reducible] noncomputable def ec9403_4037_1_321 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_305

@[reducible] noncomputable def ec9403_4037_1_324 :
    Nat :=
  Nat.add ec9403_4037_1_220 ec9403_4037_1_234

@[reducible] noncomputable def ec9403_4037_1_325 :
    Nat :=
  Nat.add ec9403_4037_1_211 ec9403_4037_1_238

@[reducible] noncomputable def ec9403_4037_1_326 :
    Nat :=
  Nat.add ec9403_4037_1_203 ec9403_4037_1_239

@[reducible] noncomputable def ec9403_4037_1_329 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_312

@[reducible] noncomputable def ec9403_4037_1_330 :
    Nat :=
  ec9403_4037_1_12 ec9403_4037_1_317

@[reducible] noncomputable def ec9403_4037_1_331 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_322

@[reducible] noncomputable def ec9403_4037_1_332 :
    Nat :=
  ec9403_4037_1_19 ec9403_4037_1_318

@[reducible] noncomputable def ec9403_4037_1_333 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1023)) ec9403_4037_1_314

@[reducible] noncomputable def ec9403_4037_1_334 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_322

@[reducible] noncomputable def ec9403_4037_1_338 :
    Nat :=
  ec9403_4037_1_334 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_340 :
    Nat :=
  ec9403_4037_1_331 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_342 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_4037_1_116 ec9403_4037_1_298

@[reducible] noncomputable def ec9403_4037_1_344 :
    Nat :=
  ec9403_4037_1_12 ec9403_4037_1_326

@[reducible] noncomputable def ec9403_4037_1_345 :
    Nat :=
  Nat.add ec9403_4037_1_246 ec9403_4037_1_256

@[reducible] noncomputable def ec9403_4037_1_346 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_3

@[reducible] noncomputable def ec9403_4037_1_347 :
    Nat :=
  Nat.add ec9403_4037_1_213 ec9403_4037_1_263

@[reducible] noncomputable def ec9403_4037_1_348 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_4037_1_338

@[reducible] noncomputable def ec9403_4037_1_350 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_3

@[reducible] noncomputable def ec9403_4037_1_351 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_4037_1_349

@[reducible] noncomputable def ec9403_4037_1_352 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_4037_1_349

@[reducible] noncomputable def ec9403_4037_1_353 :
    Nat :=
  ec9403_4037_1_351 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_354 :
    Nat :=
  Nat.add ec9403_4037_1_251 ec9403_4037_1_254

@[reducible] noncomputable def ec9403_4037_1_355 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_33

@[reducible] noncomputable def ec9403_4037_1_356 :
    Nat :=
  ec9403_4037_1_352 (nat_lit 1)

@[reducible] noncomputable def ec9403_4037_1_357 :
    Nat :=
  Nat.add ec9403_4037_1_209 ec9403_4037_1_283

@[reducible] noncomputable def ec9403_4037_1_358 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_33

@[reducible] noncomputable def ec9403_4037_1_359 :
    Nat :=
  Nat.add ec9403_4037_1_242 ec9403_4037_1_267

@[reducible] noncomputable def ec9403_4037_1_363 :
    Nat :=
  ec9403_4037_1_0 ec9403_4037_1_345

@[reducible] noncomputable def ec9403_4037_1_364 :
    Nat :=
  ec9403_4037_1_15 ec9403_4037_1_348

@[reducible] noncomputable def ec9403_4037_1_365 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_4037_1_358

@[reducible] noncomputable def ec9403_4037_1_366 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_82

@[reducible] noncomputable def ec9403_4037_1_368 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_20

@[reducible] noncomputable def ec9403_4037_1_369 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_82

@[reducible] noncomputable def ec9403_4037_1_371 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_4037_1_353

@[reducible] noncomputable def ec9403_4037_1_372 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_20

@[reducible] noncomputable def ec9403_4037_1_374 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_146

@[reducible] noncomputable def ec9403_4037_1_375 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_146

@[reducible] noncomputable def ec9403_4037_1_376 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_41

@[reducible] noncomputable def ec9403_4037_1_377 :
    Nat :=
  Nat.mul (nat_lit 594) ec9403_4037_1_369

@[reducible] noncomputable def ec9403_4037_1_378 :
    Nat :=
  Nat.mul (nat_lit 1) ec9403_4037_1_366

@[reducible] noncomputable def ec9403_4037_1_379 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_41

@[reducible] noncomputable def ec9403_4037_1_381 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 32) ec9403_4037_1_373

@[reducible] noncomputable def ec9403_4037_1_384 :
    Nat :=
  ec9403_4037_1_7 ec9403_4037_1_371

@[reducible] noncomputable def ec9403_4037_1_387 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_89

@[reducible] noncomputable def ec9403_4037_1_388 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_4037_1_379

@[reducible] noncomputable def ec9403_4037_1_390 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_89

@[reducible] noncomputable def ec9403_4037_1_391 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_182

@[reducible] noncomputable def ec9403_4037_1_393 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_182

@[reducible] noncomputable def ec9403_4037_1_400 :
    Nat :=
  Nat.mul (nat_lit 1) ec9403_4037_1_390

@[reducible] noncomputable def ec9403_4037_1_402 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_135

@[reducible] noncomputable def ec9403_4037_1_404 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_135

@[reducible] noncomputable def ec9403_4037_1_405 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_199

@[reducible] noncomputable def ec9403_4037_1_406 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_199

@[reducible] noncomputable def ec9403_4037_1_407 :
    Nat :=
  Nat.mul (nat_lit 256) ec9403_4037_1_391

@[reducible] noncomputable def ec9403_4037_1_408 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_4037_1_393

@[reducible] noncomputable def ec9403_4037_1_409 :
    Nat :=
  Nat.add ec9403_4037_1_255 ec9403_4037_1_309

@[reducible] noncomputable def ec9403_4037_1_410 :
    Nat :=
  Nat.mul (nat_lit 594) ec9403_4037_1_387

@[reducible] noncomputable def ec9403_4037_1_419 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_233

@[reducible] noncomputable def ec9403_4037_1_420 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_233

@[reducible] noncomputable def ec9403_4037_1_421 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_164

@[reducible] noncomputable def ec9403_4037_1_423 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_164

@[reducible] noncomputable def ec9403_4037_1_424 :
    Nat :=
  ec9403_4037_1_0 ec9403_4037_1_409

@[reducible] noncomputable def ec9403_4037_1_425 :
    Nat :=
  Nat.mul (nat_lit 256) ec9403_4037_1_421

@[reducible] noncomputable def ec9403_4037_1_426 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_224

@[reducible] noncomputable def ec9403_4037_1_427 :
    Nat :=
  Nat.add ec9403_4037_1_354 ec9403_4037_1_162

@[reducible] noncomputable def ec9403_4037_1_428 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_257

@[reducible] noncomputable def ec9403_4037_1_429 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_4037_1_423

@[reducible] noncomputable def ec9403_4037_1_430 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_257

@[reducible] noncomputable def ec9403_4037_1_431 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_224

@[reducible] noncomputable def ec9403_4037_1_433 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_265

@[reducible] noncomputable def ec9403_4037_1_434 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_245

@[reducible] noncomputable def ec9403_4037_1_435 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_265

@[reducible] noncomputable def ec9403_4037_1_436 :
    Nat :=
  Nat.add ec9403_4037_1_259 ec9403_4037_1_333

@[reducible] noncomputable def ec9403_4037_1_437 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_245

@[reducible] noncomputable def ec9403_4037_1_439 :
    Nat :=
  Nat.add ec9403_4037_1_347 ec9403_4037_1_249

@[reducible] noncomputable def ec9403_4037_1_441 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_427

@[reducible] noncomputable def ec9403_4037_1_442 :
    Nat :=
  Nat.add ec9403_4037_1_243 ec9403_4037_1_357

@[reducible] noncomputable def ec9403_4037_1_443 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_280

@[reducible] noncomputable def ec9403_4037_1_444 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_280

@[reducible] noncomputable def ec9403_4037_1_445 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_252

@[reducible] noncomputable def ec9403_4037_1_446 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_252

@[reducible] noncomputable def ec9403_4037_1_449 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_4037_1_444

@[reducible] noncomputable def ec9403_4037_1_450 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_295

@[reducible] noncomputable def ec9403_4037_1_451 :
    Nat :=
  Nat.mul (nat_lit 5000) ec9403_4037_1_443

@[reducible] noncomputable def ec9403_4037_1_452 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_264

@[reducible] noncomputable def ec9403_4037_1_453 :
    Nat :=
  Nat.mul (nat_lit 300) ec9403_4037_1_444

@[reducible] noncomputable def ec9403_4037_1_454 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_295

@[reducible] noncomputable def ec9403_4037_1_455 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_264

@[reducible] noncomputable def ec9403_4037_1_458 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_303

@[reducible] noncomputable def ec9403_4037_1_462 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_279

@[reducible] noncomputable def ec9403_4037_1_464 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_279

@[reducible] noncomputable def ec9403_4037_1_465 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_303

@[reducible] noncomputable def ec9403_4037_1_472 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_296

@[reducible] noncomputable def ec9403_4037_1_473 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_4037_1_464

@[reducible] noncomputable def ec9403_4037_1_476 :
    Nat :=
  ec9403_4037_1_331 ec9403_4037_1_313

@[reducible] noncomputable def ec9403_4037_1_477 :
    Nat :=
  Nat.mul (nat_lit 130) ec9403_4037_1_464

@[reducible] noncomputable def ec9403_4037_1_479 :
    Nat :=
  Nat.mul (nat_lit 300) ec9403_4037_1_464

@[reducible] noncomputable def ec9403_4037_1_481 :
    Nat :=
  Nat.mul (nat_lit 5000) ec9403_4037_1_462

@[reducible] noncomputable def ec9403_4037_1_483 :
    Nat :=
  ec9403_4037_1_334 ec9403_4037_1_313

@[reducible] noncomputable def ec9403_4037_1_493 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_308

@[reducible] noncomputable def ec9403_4037_1_494 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_308

@[reducible] noncomputable def ec9403_4037_1_502 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_311

@[reducible] noncomputable def ec9403_4037_1_504 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_311

@[reducible] noncomputable def ec9403_4037_1_506 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_327

@[reducible] noncomputable def ec9403_4037_1_507 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_327

@[reducible] noncomputable def ec9403_4037_1_509 :
    Nat :=
  ec9403_4037_1_351 ec9403_4037_1_337

@[reducible] noncomputable def ec9403_4037_1_511 :
    Nat :=
  ec9403_4037_1_352 ec9403_4037_1_337

@[reducible] noncomputable def ec9403_4037_1_514 :
    Nat :=
  Nat.add ec9403_4037_1_340 ec9403_4037_1_366

@[reducible] noncomputable def ec9403_4037_1_521 :
    Nat :=
  ec9403_4037_1_15 ec9403_4037_1_514

@[reducible] noncomputable def ec9403_4037_1_522 :
    Nat :=
  Nat.add ec9403_4037_1_369 ec9403_4037_1_355

@[reducible] noncomputable def ec9403_4037_1_538 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 150271)) ec9403_4037_1_522

@[reducible] noncomputable def ec9403_4037_1_539 :
    Nat :=
  Nat.add ec9403_4037_1_424 ec9403_4037_1_325

@[reducible] noncomputable def ec9403_4037_1_545 :
    Nat :=
  Nat.add ec9403_4037_1_356 ec9403_4037_1_390

@[reducible] noncomputable def ec9403_4037_1_546 :
    Nat :=
  Nat.add ec9403_4037_1_365 ec9403_4037_1_375

@[reducible] noncomputable def ec9403_4037_1_549 :
    Nat :=
  ec9403_4037_1_7 ec9403_4037_1_545

@[reducible] noncomputable def ec9403_4037_1_551 :
    Nat :=
  Nat.add ec9403_4037_1_387 ec9403_4037_1_376

@[reducible] noncomputable def ec9403_4037_1_553 :
    Nat :=
  Nat.add ec9403_4037_1_408 ec9403_4037_1_374

@[reducible] noncomputable def ec9403_4037_1_554 :
    Nat :=
  Nat.add ec9403_4037_1_377 ec9403_4037_1_407

@[reducible] noncomputable def ec9403_4037_1_555 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 584447)) ec9403_4037_1_551

@[reducible] noncomputable def ec9403_4037_1_556 :
    Nat :=
  Nat.add ec9403_4037_1_388 ec9403_4037_1_404

@[reducible] noncomputable def ec9403_4037_1_557 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 586)) ec9403_4037_1_554

@[reducible] noncomputable def ec9403_4037_1_558 :
    Nat :=
  ec9403_4037_1_9 ec9403_4037_1_553

@[reducible] noncomputable def ec9403_4037_1_559 :
    Nat :=
  Nat.add ec9403_4037_1_359 ec9403_4037_1_441

@[reducible] noncomputable def ec9403_4037_1_560 :
    Nat :=
  Nat.add ec9403_4037_1_428 ec9403_4037_1_378

@[reducible] noncomputable def ec9403_4037_1_561 :
    Nat :=
  Nat.add ec9403_4037_1_429 ec9403_4037_1_402

@[reducible] noncomputable def ec9403_4037_1_562 :
    Nat :=
  Nat.add ec9403_4037_1_410 ec9403_4037_1_425

@[reducible] noncomputable def ec9403_4037_1_563 :
    Nat :=
  Nat.add ec9403_4037_1_346 ec9403_4037_1_483

@[reducible] noncomputable def ec9403_4037_1_564 :
    Nat :=
  Nat.add ec9403_4037_1_419 ec9403_4037_1_430

@[reducible] noncomputable def ec9403_4037_1_567 :
    Nat :=
  Nat.add ec9403_4037_1_405 ec9403_4037_1_433

@[reducible] noncomputable def ec9403_4037_1_568 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2282)) ec9403_4037_1_562

@[reducible] noncomputable def ec9403_4037_1_569 :
    Nat :=
  ec9403_4037_1_8 ec9403_4037_1_561

@[reducible] noncomputable def ec9403_4037_1_573 :
    Nat :=
  ec9403_4037_1_9 ec9403_4037_1_563

@[reducible] noncomputable def ec9403_4037_1_581 :
    Nat :=
  ec9403_4037_1_6 ec9403_4037_1_567

@[reducible] noncomputable def ec9403_4037_1_582 :
    Nat :=
  Nat.add ec9403_4037_1_451 ec9403_4037_1_420

@[reducible] noncomputable def ec9403_4037_1_583 :
    Nat :=
  Nat.add ec9403_4037_1_426 ec9403_4037_1_455

@[reducible] noncomputable def ec9403_4037_1_584 :
    Nat :=
  Nat.add ec9403_4037_1_437 ec9403_4037_1_445

@[reducible] noncomputable def ec9403_4037_1_585 :
    Nat :=
  ec9403_4037_1_6 ec9403_4037_1_582

@[reducible] noncomputable def ec9403_4037_1_586 :
    Nat :=
  Nat.add ec9403_4037_1_368 ec9403_4037_1_509

@[reducible] noncomputable def ec9403_4037_1_587 :
    Nat :=
  Nat.add ec9403_4037_1_435 ec9403_4037_1_449

@[reducible] noncomputable def ec9403_4037_1_588 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_583

@[reducible] noncomputable def ec9403_4037_1_589 :
    Nat :=
  ec9403_4037_1_6 ec9403_4037_1_587

@[reducible] noncomputable def ec9403_4037_1_590 :
    Nat :=
  ec9403_4037_1_8 ec9403_4037_1_586

@[reducible] noncomputable def ec9403_4037_1_591 :
    Nat :=
  Nat.add ec9403_4037_1_481 ec9403_4037_1_434

@[reducible] noncomputable def ec9403_4037_1_592 :
    Nat :=
  Nat.add ec9403_4037_1_458 ec9403_4037_1_450

@[reducible] noncomputable def ec9403_4037_1_594 :
    Nat :=
  Nat.add ec9403_4037_1_364 ec9403_4037_1_521

@[reducible] noncomputable def ec9403_4037_1_595 :
    Nat :=
  Nat.add ec9403_4037_1_476 ec9403_4037_1_444

@[reducible] noncomputable def ec9403_4037_1_596 :
    Nat :=
  Nat.add ec9403_4037_1_465 ec9403_4037_1_453

@[reducible] noncomputable def ec9403_4037_1_597 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_591

@[reducible] noncomputable def ec9403_4037_1_598 :
    Nat :=
  Nat.add ec9403_4037_1_546 ec9403_4037_1_350

@[reducible] noncomputable def ec9403_4037_1_599 :
    Nat :=
  Nat.add ec9403_4037_1_452 ec9403_4037_1_473

@[reducible] noncomputable def ec9403_4037_1_600 :
    Nat :=
  ec9403_4037_1_6 ec9403_4037_1_596

@[reducible] noncomputable def ec9403_4037_1_602 :
    Nat :=
  ec9403_4037_1_6 ec9403_4037_1_592

@[reducible] noncomputable def ec9403_4037_1_603 :
    Nat :=
  ec9403_4037_1_9 ec9403_4037_1_595

@[reducible] noncomputable def ec9403_4037_1_604 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_599

@[reducible] noncomputable def ec9403_4037_1_605 :
    Nat :=
  ec9403_4037_1_9 ec9403_4037_1_598

@[reducible] noncomputable def ec9403_4037_1_606 :
    Nat :=
  Nat.add ec9403_4037_1_506 ec9403_4037_1_446

@[reducible] noncomputable def ec9403_4037_1_607 :
    Nat :=
  Nat.add ec9403_4037_1_493 ec9403_4037_1_472

@[reducible] noncomputable def ec9403_4037_1_608 :
    Nat :=
  Nat.add ec9403_4037_1_494 ec9403_4037_1_479

@[reducible] noncomputable def ec9403_4037_1_611 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_607

@[reducible] noncomputable def ec9403_4037_1_612 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_608

@[reducible] noncomputable def ec9403_4037_1_614 :
    Nat :=
  Nat.add ec9403_4037_1_511 ec9403_4037_1_464

@[reducible] noncomputable def ec9403_4037_1_615 :
    Nat :=
  Nat.add ec9403_4037_1_507 ec9403_4037_1_477

@[reducible] noncomputable def ec9403_4037_1_617 :
    Nat :=
  Nat.add ec9403_4037_1_556 ec9403_4037_1_372

@[reducible] noncomputable def ec9403_4037_1_618 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_615

@[reducible] noncomputable def ec9403_4037_1_619 :
    Nat :=
  ec9403_4037_1_8 ec9403_4037_1_614

@[reducible] noncomputable def ec9403_4037_1_621 :
    Nat :=
  ec9403_4037_1_8 ec9403_4037_1_617

@[reducible] noncomputable def ec9403_4037_1_624 :
    Nat :=
  Nat.add ec9403_4037_1_564 ec9403_4037_1_406

@[reducible] noncomputable def ec9403_4037_1_625 :
    Nat :=
  ec9403_4037_1_6 ec9403_4037_1_624

@[reducible] noncomputable def ec9403_4037_1_626 :
    Nat :=
  Nat.add ec9403_4037_1_454 ec9403_4037_1_560

@[reducible] noncomputable def ec9403_4037_1_627 :
    Nat :=
  ec9403_4037_1_6 ec9403_4037_1_626

@[reducible] noncomputable def ec9403_4037_1_628 :
    Nat :=
  Nat.add ec9403_4037_1_588 ec9403_4037_1_384

@[reducible] noncomputable def ec9403_4037_1_629 :
    Nat :=
  Nat.add ec9403_4037_1_584 ec9403_4037_1_431

@[reducible] noncomputable def ec9403_4037_1_631 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_629

@[reducible] noncomputable def ec9403_4037_1_633 :
    Nat :=
  Nat.add ec9403_4037_1_538 ec9403_4037_1_558

@[reducible] noncomputable def ec9403_4037_1_639 :
    Nat :=
  Nat.add ec9403_4037_1_504 ec9403_4037_1_606

@[reducible] noncomputable def ec9403_4037_1_640 :
    Nat :=
  Nat.add ec9403_4037_1_555 ec9403_4037_1_569

@[reducible] noncomputable def ec9403_4037_1_643 :
    Nat :=
  ec9403_4037_1_26 ec9403_4037_1_639

@[reducible] noncomputable def ec9403_4037_1_644 :
    Nat :=
  Nat.add ec9403_4037_1_549 ec9403_4037_1_604

@[reducible] noncomputable def ec9403_4037_1_645 :
    Nat :=
  Nat.add ec9403_4037_1_557 ec9403_4037_1_603

@[reducible] noncomputable def ec9403_4037_1_646 :
    Nat :=
  Nat.add ec9403_4037_1_581 ec9403_4037_1_594

@[reducible] noncomputable def ec9403_4037_1_647 :
    Nat :=
  Nat.add ec9403_4037_1_573 ec9403_4037_1_605

@[reducible] noncomputable def ec9403_4037_1_650 :
    Nat :=
  Nat.add ec9403_4037_1_585 ec9403_4037_1_600

@[reducible] noncomputable def ec9403_4037_1_653 :
    Nat :=
  Nat.add ec9403_4037_1_568 ec9403_4037_1_619

@[reducible] noncomputable def ec9403_4037_1_654 :
    Nat :=
  Nat.add ec9403_4037_1_589 ec9403_4037_1_602

@[reducible] noncomputable def ec9403_4037_1_655 :
    Nat :=
  Nat.add ec9403_4037_1_611 ec9403_4037_1_597

@[reducible] noncomputable def ec9403_4037_1_656 :
    Nat :=
  Nat.add ec9403_4037_1_590 ec9403_4037_1_621

@[reducible] noncomputable def ec9403_4037_1_659 :
    Nat :=
  Nat.add ec9403_4037_1_612 ec9403_4037_1_618

@[reducible] noncomputable def ec9403_4037_1_670 :
    Nat :=
  Nat.add ec9403_4037_1_625 ec9403_4037_1_627

@[reducible] noncomputable def ec9403_4037_1_687 :
    Nat :=
  Nat.add ec9403_4037_1_643 ec9403_4037_1_631

@[reducible] noncomputable def ec9403_4037_1_690 :
    Nat :=
  Nat.add ec9403_4037_1_628 ec9403_4037_1_644

@[reducible] noncomputable def ec9403_4037_1_693 :
    Nat :=
  Nat.add ec9403_4037_1_647 ec9403_4037_1_633

@[reducible] noncomputable def ec9403_4037_1_694 :
    Nat :=
  Nat.add ec9403_4037_1_656 ec9403_4037_1_640

@[reducible] noncomputable def ec9403_4037_1_698 :
    Nat :=
  Nat.add ec9403_4037_1_654 ec9403_4037_1_650

@[reducible] noncomputable def ec9403_4037_1_701 :
    Nat :=
  Nat.add ec9403_4037_1_655 ec9403_4037_1_659

@[reducible] noncomputable def ec9403_4037_1_702 :
    Nat :=
  Nat.add ec9403_4037_1_645 ec9403_4037_1_670

@[reducible] noncomputable def ec9403_4037_1_705 :
    Nat :=
  Nat.add ec9403_4037_1_653 ec9403_4037_1_687

@[reducible] noncomputable def ec9403_4037_1_723 :
    Nat :=
  Nat.add ec9403_4037_1_646 ec9403_4037_1_698

@[reducible] noncomputable def ec9403_4037_1_741 :
    Nat :=
  Nat.add ec9403_4037_1_690 ec9403_4037_1_701

@[reducible] noncomputable def ec9403_4037_1_742 :
    Nat :=
  Nat.add ec9403_4037_1_693 ec9403_4037_1_702

@[reducible] noncomputable def ec9403_4037_1_744 :
    Nat :=
  Nat.add ec9403_4037_1_694 ec9403_4037_1_705

@[reducible] noncomputable def ec9403_5590_1_30 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_5590_1_27

@[reducible] noncomputable def ec9403_5590_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9403_5590_1_14

@[reducible] noncomputable def ec9403_5590_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_5590_1_27

@[reducible] noncomputable def ec9403_5590_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9403_5590_1_16

@[reducible] noncomputable def ec9403_5590_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec9403_5590_1_16

@[reducible] noncomputable def ec9403_5590_1_37 :
    Nat :=
  ec9403_5590_1_32 (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_39 :
    Nat :=
  ec9403_5590_1_30 (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_45 :
    Nat :=
  ec9403_5590_1_30 ec9403_5590_1_3

@[reducible] noncomputable def ec9403_5590_1_46 :
    Nat :=
  Nat.mul (nat_lit 10000) ec9403_5590_1_37

@[reducible] noncomputable def ec9403_5590_1_48 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_5590_1_39

@[reducible] noncomputable def ec9403_5590_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec9403_5590_1_31 ec9403_5590_1_15

@[reducible] noncomputable def ec9403_5590_1_60 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec9403_5590_1_48

@[reducible] noncomputable def ec9403_5590_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_5590_1_63

@[reducible] noncomputable def ec9403_5590_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_5590_1_63

@[reducible] noncomputable def ec9403_5590_1_74 :
    Nat :=
  ec9403_5590_1_71 (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_77 :
    Nat :=
  ec9403_5590_1_70 (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_78 :
    Nat :=
  ec9403_5590_1_71 ec9403_5590_1_2

@[reducible] noncomputable def ec9403_5590_1_80 :
    Nat :=
  Nat.mul (nat_lit 2) ec9403_5590_1_77

@[reducible] noncomputable def ec9403_5590_1_81 :
    Nat :=
  ec9403_5590_1_70 ec9403_5590_1_2

@[reducible] noncomputable def ec9403_5590_1_84 :
    Nat :=
  ec9403_5590_1_71 ec9403_5590_1_18

@[reducible] noncomputable def ec9403_5590_1_85 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_5590_1_78

@[reducible] noncomputable def ec9403_5590_1_86 :
    Nat :=
  ec9403_5590_1_70 ec9403_5590_1_18

@[reducible] noncomputable def ec9403_5590_1_90 :
    Nat :=
  Nat.add ec9403_5590_1_46 ec9403_5590_1_45

@[reducible] noncomputable def ec9403_5590_1_96 :
    Nat :=
  ec9403_5590_1_71 ec9403_5590_1_41

@[reducible] noncomputable def ec9403_5590_1_98 :
    Nat :=
  ec9403_5590_1_70 ec9403_5590_1_41

@[reducible] noncomputable def ec9403_5590_1_115 :
    Nat :=
  ec9403_5590_1_71 ec9403_5590_1_49

@[reducible] noncomputable def ec9403_5590_1_120 :
    Nat :=
  ec9403_5590_1_70 ec9403_5590_1_49

@[reducible] noncomputable def ec9403_5590_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec9403_5590_1_101

@[reducible] noncomputable def ec9403_5590_1_123 :
    Nat :=
  ec9403_5590_1_71 ec9403_5590_1_56

@[reducible] noncomputable def ec9403_5590_1_129 :
    Nat :=
  ec9403_5590_1_70 ec9403_5590_1_56

@[reducible] noncomputable def ec9403_5590_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_5590_1_140

@[reducible] noncomputable def ec9403_5590_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_5590_1_140

@[reducible] noncomputable def ec9403_5590_1_144 :
    Nat :=
  ec9403_5590_1_143 (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_145 :
    Nat :=
  ec9403_5590_1_142 (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_148 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_13

@[reducible] noncomputable def ec9403_5590_1_149 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_5590_1_144

@[reducible] noncomputable def ec9403_5590_1_153 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_13

@[reducible] noncomputable def ec9403_5590_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9403_5590_1_150

@[reducible] noncomputable def ec9403_5590_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9403_5590_1_150

@[reducible] noncomputable def ec9403_5590_1_156 :
    Nat :=
  ec9403_5590_1_154 (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_157 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_23

@[reducible] noncomputable def ec9403_5590_1_158 :
    Nat :=
  ec9403_5590_1_155 (nat_lit 1)

@[reducible] noncomputable def ec9403_5590_1_159 :
    Nat :=
  Nat.add ec9403_5590_1_81 ec9403_5590_1_81

@[reducible] noncomputable def ec9403_5590_1_160 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_23

@[reducible] noncomputable def ec9403_5590_1_161 :
    Nat :=
  ec9403_5590_1_0 ec9403_5590_1_149

@[reducible] noncomputable def ec9403_5590_1_163 :
    Nat :=
  Nat.mul (nat_lit 2) ec9403_5590_1_157

@[reducible] noncomputable def ec9403_5590_1_164 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_7

@[reducible] noncomputable def ec9403_5590_1_165 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_42

@[reducible] noncomputable def ec9403_5590_1_166 :
    Nat :=
  Nat.mul (nat_lit 594) ec9403_5590_1_160

@[reducible] noncomputable def ec9403_5590_1_167 :
    Nat :=
  Nat.add (nat_lit 0) ec9403_5590_1_156

@[reducible] noncomputable def ec9403_5590_1_168 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_7

@[reducible] noncomputable def ec9403_5590_1_169 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_42

@[reducible] noncomputable def ec9403_5590_1_172 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_24

@[reducible] noncomputable def ec9403_5590_1_173 :
    Nat :=
  Nat.add ec9403_5590_1_85 ec9403_5590_1_86

@[reducible] noncomputable def ec9403_5590_1_174 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_47

@[reducible] noncomputable def ec9403_5590_1_176 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_24

@[reducible] noncomputable def ec9403_5590_1_177 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_47

@[reducible] noncomputable def ec9403_5590_1_178 :
    Nat :=
  ec9403_5590_1_6 ec9403_5590_1_167

@[reducible] noncomputable def ec9403_5590_1_179 :
    Nat :=
  Nat.mul (nat_lit 594) ec9403_5590_1_172

@[reducible] noncomputable def ec9403_5590_1_180 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_53

@[reducible] noncomputable def ec9403_5590_1_181 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_38

@[reducible] noncomputable def ec9403_5590_1_182 :
    Nat :=
  Nat.add ec9403_5590_1_115 ec9403_5590_1_80

@[reducible] noncomputable def ec9403_5590_1_183 :
    Nat :=
  Nat.add ec9403_5590_1_84 ec9403_5590_1_98

@[reducible] noncomputable def ec9403_5590_1_184 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_53

@[reducible] noncomputable def ec9403_5590_1_186 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_38

@[reducible] noncomputable def ec9403_5590_1_187 :
    Nat :=
  Nat.mul (nat_lit 2) ec9403_5590_1_176

@[reducible] noncomputable def ec9403_5590_1_188 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_50

@[reducible] noncomputable def ec9403_5590_1_189 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_64

@[reducible] noncomputable def ec9403_5590_1_190 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_64

@[reducible] noncomputable def ec9403_5590_1_191 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_50

@[reducible] noncomputable def ec9403_5590_1_192 :
    Nat :=
  ec9403_5590_1_9 ec9403_5590_1_182

@[reducible] noncomputable def ec9403_5590_1_193 :
    Nat :=
  ec9403_5590_1_9 ec9403_5590_1_183

@[reducible] noncomputable def ec9403_5590_1_194 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_75

@[reducible] noncomputable def ec9403_5590_1_195 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_75

@[reducible] noncomputable def ec9403_5590_1_196 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_51

@[reducible] noncomputable def ec9403_5590_1_197 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_51

@[reducible] noncomputable def ec9403_5590_1_199 :
    Nat :=
  Nat.mul (nat_lit 2) ec9403_5590_1_195

@[reducible] noncomputable def ec9403_5590_1_200 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_62

@[reducible] noncomputable def ec9403_5590_1_201 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_62

@[reducible] noncomputable def ec9403_5590_1_202 :
    Nat :=
  Nat.mul (nat_lit 12) ec9403_5590_1_194

@[reducible] noncomputable def ec9403_5590_1_203 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_79

@[reducible] noncomputable def ec9403_5590_1_204 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_79

@[reducible] noncomputable def ec9403_5590_1_205 :
    Nat :=
  Nat.mul (nat_lit 8) ec9403_5590_1_195

@[reducible] noncomputable def ec9403_5590_1_206 :
    Nat :=
  Nat.add ec9403_5590_1_120 ec9403_5590_1_129

@[reducible] noncomputable def ec9403_5590_1_207 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_73

@[reducible] noncomputable def ec9403_5590_1_209 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_88

@[reducible] noncomputable def ec9403_5590_1_210 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_88

@[reducible] noncomputable def ec9403_5590_1_213 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_82

@[reducible] noncomputable def ec9403_5590_1_214 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_100

@[reducible] noncomputable def ec9403_5590_1_216 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_100

@[reducible] noncomputable def ec9403_5590_1_217 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_82

@[reducible] noncomputable def ec9403_5590_1_222 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_87

@[reducible] noncomputable def ec9403_5590_1_223 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_117

@[reducible] noncomputable def ec9403_5590_1_224 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_117

@[reducible] noncomputable def ec9403_5590_1_225 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_87

@[reducible] noncomputable def ec9403_5590_1_227 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_127

@[reducible] noncomputable def ec9403_5590_1_229 :
    Nat :=
  Nat.mul (nat_lit 256) ec9403_5590_1_223

@[reducible] noncomputable def ec9403_5590_1_230 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_99

@[reducible] noncomputable def ec9403_5590_1_231 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_127

@[reducible] noncomputable def ec9403_5590_1_232 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_99

@[reducible] noncomputable def ec9403_5590_1_233 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_5590_1_224

@[reducible] noncomputable def ec9403_5590_1_236 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_116

@[reducible] noncomputable def ec9403_5590_1_237 :
    Nat :=
  ec9403_5590_1_143 ec9403_5590_1_136

@[reducible] noncomputable def ec9403_5590_1_238 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_116

@[reducible] noncomputable def ec9403_5590_1_239 :
    Nat :=
  Nat.mul (nat_lit 200) ec9403_5590_1_232

@[reducible] noncomputable def ec9403_5590_1_240 :
    Nat :=
  Nat.mul (nat_lit 8) ec9403_5590_1_232

@[reducible] noncomputable def ec9403_5590_1_241 :
    Nat :=
  ec9403_5590_1_142 ec9403_5590_1_136

@[reducible] noncomputable def ec9403_5590_1_243 :
    Nat :=
  Nat.mul (nat_lit 300) ec9403_5590_1_230

@[reducible] noncomputable def ec9403_5590_1_246 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_128

@[reducible] noncomputable def ec9403_5590_1_247 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_5590_1_241

@[reducible] noncomputable def ec9403_5590_1_249 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_128

@[reducible] noncomputable def ec9403_5590_1_254 :
    Nat :=
  Nat.add ec9403_5590_1_123 ec9403_5590_1_159

@[reducible] noncomputable def ec9403_5590_1_255 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_133

@[reducible] noncomputable def ec9403_5590_1_256 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_133

@[reducible] noncomputable def ec9403_5590_1_258 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_138

@[reducible] noncomputable def ec9403_5590_1_259 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_5590_1_255

@[reducible] noncomputable def ec9403_5590_1_260 :
    Nat :=
  Nat.mul (nat_lit 256) ec9403_5590_1_256

@[reducible] noncomputable def ec9403_5590_1_261 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_138

@[reducible] noncomputable def ec9403_5590_1_262 :
    Nat :=
  ec9403_5590_1_9 ec9403_5590_1_254

@[reducible] noncomputable def ec9403_5590_1_263 :
    Nat :=
  ec9403_5590_1_155 ec9403_5590_1_146

@[reducible] noncomputable def ec9403_5590_1_264 :
    Nat :=
  ec9403_5590_1_154 ec9403_5590_1_146

@[reducible] noncomputable def ec9403_5590_1_267 :
    Nat :=
  Nat.add ec9403_5590_1_145 ec9403_5590_1_157

@[reducible] noncomputable def ec9403_5590_1_268 :
    Nat :=
  Nat.mul (nat_lit 4) ec9403_5590_1_263

@[reducible] noncomputable def ec9403_5590_1_271 :
    Nat :=
  ec9403_5590_1_0 ec9403_5590_1_267

@[reducible] noncomputable def ec9403_5590_1_272 :
    Nat :=
  Nat.add ec9403_5590_1_96 ec9403_5590_1_206

@[reducible] noncomputable def ec9403_5590_1_273 :
    Nat :=
  ec9403_5590_1_9 ec9403_5590_1_272

@[reducible] noncomputable def ec9403_5590_1_274 :
    Nat :=
  Nat.add ec9403_5590_1_169 ec9403_5590_1_163

@[reducible] noncomputable def ec9403_5590_1_275 :
    Nat :=
  Nat.add ec9403_5590_1_158 ec9403_5590_1_176

@[reducible] noncomputable def ec9403_5590_1_277 :
    Nat :=
  ec9403_5590_1_6 ec9403_5590_1_275

@[reducible] noncomputable def ec9403_5590_1_278 :
    Nat :=
  Nat.add ec9403_5590_1_202 ec9403_5590_1_148

@[reducible] noncomputable def ec9403_5590_1_280 :
    Nat :=
  Nat.add ec9403_5590_1_197 ec9403_5590_1_164

@[reducible] noncomputable def ec9403_5590_1_281 :
    Nat :=
  Nat.add ec9403_5590_1_189 ec9403_5590_1_177

@[reducible] noncomputable def ec9403_5590_1_282 :
    Nat :=
  ec9403_5590_1_12 ec9403_5590_1_278

@[reducible] noncomputable def ec9403_5590_1_284 :
    Nat :=
  Nat.add ec9403_5590_1_181 ec9403_5590_1_188

@[reducible] noncomputable def ec9403_5590_1_285 :
    Nat :=
  ec9403_5590_1_11 ec9403_5590_1_280

@[reducible] noncomputable def ec9403_5590_1_286 :
    Nat :=
  ec9403_5590_1_12 ec9403_5590_1_281

@[reducible] noncomputable def ec9403_5590_1_288 :
    Nat :=
  Nat.add ec9403_5590_1_180 ec9403_5590_1_195

@[reducible] noncomputable def ec9403_5590_1_289 :
    Nat :=
  ec9403_5590_1_11 ec9403_5590_1_284

@[reducible] noncomputable def ec9403_5590_1_290 :
    Nat :=
  Nat.add ec9403_5590_1_231 ec9403_5590_1_153

@[reducible] noncomputable def ec9403_5590_1_292 :
    Nat :=
  Nat.add ec9403_5590_1_204 ec9403_5590_1_184

@[reducible] noncomputable def ec9403_5590_1_293 :
    Nat :=
  ec9403_5590_1_10 ec9403_5590_1_288

@[reducible] noncomputable def ec9403_5590_1_294 :
    Nat :=
  Nat.add ec9403_5590_1_190 ec9403_5590_1_205

@[reducible] noncomputable def ec9403_5590_1_295 :
    Nat :=
  ec9403_5590_1_12 ec9403_5590_1_290

@[reducible] noncomputable def ec9403_5590_1_296 :
    Nat :=
  ec9403_5590_1_10 ec9403_5590_1_292

@[reducible] noncomputable def ec9403_5590_1_297 :
    Nat :=
  Nat.add ec9403_5590_1_160 ec9403_5590_1_237

@[reducible] noncomputable def ec9403_5590_1_298 :
    Nat :=
  Nat.add ec9403_5590_1_166 ec9403_5590_1_229

@[reducible] noncomputable def ec9403_5590_1_299 :
    Nat :=
  ec9403_5590_1_12 ec9403_5590_1_294

@[reducible] noncomputable def ec9403_5590_1_300 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec9403_5590_1_297

@[reducible] noncomputable def ec9403_5590_1_302 :
    Nat :=
  Nat.add ec9403_5590_1_216 ec9403_5590_1_199

@[reducible] noncomputable def ec9403_5590_1_303 :
    Nat :=
  Nat.add ec9403_5590_1_258 ec9403_5590_1_168

@[reducible] noncomputable def ec9403_5590_1_304 :
    Nat :=
  Nat.add ec9403_5590_1_243 ec9403_5590_1_191

@[reducible] noncomputable def ec9403_5590_1_305 :
    Nat :=
  ec9403_5590_1_12 ec9403_5590_1_302

@[reducible] noncomputable def ec9403_5590_1_306 :
    Nat :=
  Nat.add ec9403_5590_1_196 ec9403_5590_1_239

@[reducible] noncomputable def ec9403_5590_1_307 :
    Nat :=
  Nat.add ec9403_5590_1_225 ec9403_5590_1_207

@[reducible] noncomputable def ec9403_5590_1_309 :
    Nat :=
  ec9403_5590_1_11 ec9403_5590_1_304

@[reducible] noncomputable def ec9403_5590_1_310 :
    Nat :=
  ec9403_5590_1_11 ec9403_5590_1_303

@[reducible] noncomputable def ec9403_5590_1_311 :
    Nat :=
  Nat.add ec9403_5590_1_262 ec9403_5590_1_173

@[reducible] noncomputable def ec9403_5590_1_312 :
    Nat :=
  Nat.add ec9403_5590_1_179 ec9403_5590_1_260

@[reducible] noncomputable def ec9403_5590_1_313 :
    Nat :=
  Nat.add ec9403_5590_1_233 ec9403_5590_1_210

@[reducible] noncomputable def ec9403_5590_1_314 :
    Nat :=
  Nat.add ec9403_5590_1_261 ec9403_5590_1_186

@[reducible] noncomputable def ec9403_5590_1_315 :
    Nat :=
  Nat.add ec9403_5590_1_172 ec9403_5590_1_264

@[reducible] noncomputable def ec9403_5590_1_316 :
    Nat :=
  ec9403_5590_1_11 ec9403_5590_1_307

@[reducible] noncomputable def ec9403_5590_1_317 :
    Nat :=
  ec9403_5590_1_11 ec9403_5590_1_306

@[reducible] noncomputable def ec9403_5590_1_318 :
    Nat :=
  Nat.add ec9403_5590_1_161 ec9403_5590_1_271

@[reducible] noncomputable def ec9403_5590_1_319 :
    Nat :=
  Nat.add ec9403_5590_1_214 ec9403_5590_1_227

@[reducible] noncomputable def ec9403_5590_1_320 :
    Nat :=
  Nat.add ec9403_5590_1_217 ec9403_5590_1_232

@[reducible] noncomputable def ec9403_5590_1_321 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5887)) ec9403_5590_1_315

@[reducible] noncomputable def ec9403_5590_1_322 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 22)) ec9403_5590_1_312

@[reducible] noncomputable def ec9403_5590_1_323 :
    Nat :=
  ec9403_5590_1_10 ec9403_5590_1_313

@[reducible] noncomputable def ec9403_5590_1_324 :
    Nat :=
  Nat.add ec9403_5590_1_238 ec9403_5590_1_213

@[reducible] noncomputable def ec9403_5590_1_325 :
    Nat :=
  Nat.add ec9403_5590_1_247 ec9403_5590_1_209

@[reducible] noncomputable def ec9403_5590_1_326 :
    Nat :=
  ec9403_5590_1_5 ec9403_5590_1_320

@[reducible] noncomputable def ec9403_5590_1_327 :
    Nat :=
  Nat.add ec9403_5590_1_222 ec9403_5590_1_240

@[reducible] noncomputable def ec9403_5590_1_328 :
    Nat :=
  ec9403_5590_1_5 ec9403_5590_1_324

@[reducible] noncomputable def ec9403_5590_1_330 :
    Nat :=
  ec9403_5590_1_11 ec9403_5590_1_327

@[reducible] noncomputable def ec9403_5590_1_331 :
    Nat :=
  Nat.add ec9403_5590_1_174 ec9403_5590_1_274

@[reducible] noncomputable def ec9403_5590_1_333 :
    Nat :=
  ec9403_5590_1_12 ec9403_5590_1_331

@[reducible] noncomputable def ec9403_5590_1_334 :
    Nat :=
  Nat.add ec9403_5590_1_193 ec9403_5590_1_273

@[reducible] noncomputable def ec9403_5590_1_335 :
    Nat :=
  Nat.add ec9403_5590_1_259 ec9403_5590_1_249

@[reducible] noncomputable def ec9403_5590_1_336 :
    Nat :=
  ec9403_5590_1_5 ec9403_5590_1_335

@[reducible] noncomputable def ec9403_5590_1_338 :
    Nat :=
  Nat.add ec9403_5590_1_268 ec9403_5590_1_246

@[reducible] noncomputable def ec9403_5590_1_340 :
    Nat :=
  Nat.add ec9403_5590_1_165 ec9403_5590_1_319

@[reducible] noncomputable def ec9403_5590_1_342 :
    Nat :=
  ec9403_5590_1_12 ec9403_5590_1_340

@[reducible] noncomputable def ec9403_5590_1_343 :
    Nat :=
  Nat.add ec9403_5590_1_322 ec9403_5590_1_178

@[reducible] noncomputable def ec9403_5590_1_344 :
    Nat :=
  Nat.add ec9403_5590_1_192 ec9403_5590_1_311

@[reducible] noncomputable def ec9403_5590_1_345 :
    Nat :=
  Nat.add ec9403_5590_1_201 ec9403_5590_1_314

@[reducible] noncomputable def ec9403_5590_1_346 :
    Nat :=
  ec9403_5590_1_11 ec9403_5590_1_345

@[reducible] noncomputable def ec9403_5590_1_347 :
    Nat :=
  Nat.add ec9403_5590_1_325 ec9403_5590_1_203

@[reducible] noncomputable def ec9403_5590_1_348 :
    Nat :=
  ec9403_5590_1_10 ec9403_5590_1_347

@[reducible] noncomputable def ec9403_5590_1_353 :
    Nat :=
  Nat.add ec9403_5590_1_300 ec9403_5590_1_282

@[reducible] noncomputable def ec9403_5590_1_354 :
    Nat :=
  Nat.add ec9403_5590_1_286 ec9403_5590_1_299

@[reducible] noncomputable def ec9403_5590_1_355 :
    Nat :=
  Nat.add ec9403_5590_1_277 ec9403_5590_1_316

@[reducible] noncomputable def ec9403_5590_1_356 :
    Nat :=
  Nat.add ec9403_5590_1_338 ec9403_5590_1_236

@[reducible] noncomputable def ec9403_5590_1_357 :
    Nat :=
  ec9403_5590_1_5 ec9403_5590_1_356

@[reducible] noncomputable def ec9403_5590_1_358 :
    Nat :=
  Nat.add ec9403_5590_1_285 ec9403_5590_1_309

@[reducible] noncomputable def ec9403_5590_1_359 :
    Nat :=
  Nat.add ec9403_5590_1_305 ec9403_5590_1_295

@[reducible] noncomputable def ec9403_5590_1_360 :
    Nat :=
  Nat.add ec9403_5590_1_321 ec9403_5590_1_289

@[reducible] noncomputable def ec9403_5590_1_361 :
    Nat :=
  Nat.add ec9403_5590_1_323 ec9403_5590_1_293

@[reducible] noncomputable def ec9403_5590_1_362 :
    Nat :=
  Nat.add ec9403_5590_1_298 ec9403_5590_1_318

@[reducible] noncomputable def ec9403_5590_1_364 :
    Nat :=
  Nat.add ec9403_5590_1_330 ec9403_5590_1_310

@[reducible] noncomputable def ec9403_5590_1_365 :
    Nat :=
  Nat.add ec9403_5590_1_317 ec9403_5590_1_328

@[reducible] noncomputable def ec9403_5590_1_368 :
    Nat :=
  Nat.add ec9403_5590_1_296 ec9403_5590_1_348

@[reducible] noncomputable def ec9403_5590_1_369 :
    Nat :=
  Nat.add ec9403_5590_1_342 ec9403_5590_1_333

@[reducible] noncomputable def ec9403_5590_1_370 :
    Nat :=
  Nat.add ec9403_5590_1_326 ec9403_5590_1_346

@[reducible] noncomputable def ec9403_5590_1_374 :
    Nat :=
  Nat.add ec9403_5590_1_357 ec9403_5590_1_336

@[reducible] noncomputable def ec9403_5590_1_377 :
    Nat :=
  Nat.add ec9403_5590_1_343 ec9403_5590_1_355

@[reducible] noncomputable def ec9403_5590_1_380 :
    Nat :=
  Nat.add ec9403_5590_1_354 ec9403_5590_1_359

@[reducible] noncomputable def ec9403_5590_1_384 :
    Nat :=
  Nat.add ec9403_5590_1_358 ec9403_5590_1_365

@[reducible] noncomputable def ec9403_5590_1_386 :
    Nat :=
  Nat.add ec9403_5590_1_364 ec9403_5590_1_360

@[reducible] noncomputable def ec9403_5590_1_387 :
    Nat :=
  Nat.add ec9403_5590_1_353 ec9403_5590_1_368

@[reducible] noncomputable def ec9403_5590_1_390 :
    Nat :=
  Nat.add ec9403_5590_1_361 ec9403_5590_1_369

@[reducible] noncomputable def ec9403_5590_1_421 :
    Nat :=
  Nat.add ec9403_5590_1_362 ec9403_5590_1_380

@[reducible] noncomputable def ec9403_5590_1_422 :
    Nat :=
  Nat.add ec9403_5590_1_374 ec9403_5590_1_370

@[reducible] noncomputable def ec9403_5590_1_439 :
    Nat :=
  Nat.add ec9403_5590_1_377 ec9403_5590_1_386

@[reducible] noncomputable def ec9403_5590_1_440 :
    Nat :=
  Nat.add ec9403_5590_1_387 ec9403_5590_1_390

@[reducible] noncomputable def ec9403_5590_1_441 :
    Nat :=
  Nat.add ec9403_5590_1_384 ec9403_5590_1_422

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Mirror
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Mirror sites in the pulse
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open scoped Classical
open Reflection.Mirror

@[reducible] noncomputable def ec14636_1774_1_18 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1774_1_17

@[reducible] noncomputable def ec14636_1774_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec14636_1774_1_10

@[reducible] noncomputable def ec14636_1774_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1774_1_17

@[reducible] noncomputable def ec14636_1774_1_22 :
    Nat :=
  ec14636_1774_1_21 (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_23 :
    Nat :=
  ec14636_1774_1_18 (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_25 :
    Nat :=
  Nat.add (nat_lit 0) ec14636_1774_1_22

@[reducible] noncomputable def ec14636_1774_1_26 :
    Nat :=
  ec14636_1774_1_21 ec14636_1774_1_6

@[reducible] noncomputable def ec14636_1774_1_28 :
    Nat :=
  Nat.mul (nat_lit 10000) ec14636_1774_1_23

@[reducible] noncomputable def ec14636_1774_1_32 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec14636_1774_1_25

@[reducible] noncomputable def ec14636_1774_1_39 :
    Nat :=
  Nat.add ec14636_1774_1_28 ec14636_1774_1_26

@[reducible] noncomputable def ec14636_1774_1_48 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1774_1_45

@[reducible] noncomputable def ec14636_1774_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1774_1_45

@[reducible] noncomputable def ec14636_1774_1_51 :
    Nat :=
  ec14636_1774_1_48 (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_52 :
    Nat :=
  ec14636_1774_1_50 (nat_lit 1)

@[reducible] noncomputable def ec14636_1774_1_53 :
    Nat :=
  ec14636_1774_1_50 ec14636_1774_1_0

@[reducible] noncomputable def ec14636_1774_1_54 :
    Nat :=
  ec14636_1774_1_48 ec14636_1774_1_0

@[reducible] noncomputable def ec14636_1774_1_55 :
    Nat :=
  Nat.add (nat_lit 0) ec14636_1774_1_51

@[reducible] noncomputable def ec14636_1774_1_56 :
    Nat :=
  ec14636_1774_1_48 ec14636_1774_1_13

@[reducible] noncomputable def ec14636_1774_1_57 :
    Nat :=
  ec14636_1774_1_50 ec14636_1774_1_13

@[reducible] noncomputable def ec14636_1774_1_58 :
    Nat :=
  ec14636_1774_1_3 ec14636_1774_1_55

@[reducible] noncomputable def ec14636_1774_1_60 :
    Nat :=
  Nat.mul (nat_lit 594) ec14636_1774_1_57

@[reducible] noncomputable def ec14636_1774_1_61 :
    Nat :=
  ec14636_1774_1_48 ec14636_1774_1_24

@[reducible] noncomputable def ec14636_1774_1_62 :
    Nat :=
  ec14636_1774_1_50 ec14636_1774_1_24

@[reducible] noncomputable def ec14636_1774_1_63 :
    Nat :=
  ec14636_1774_1_48 ec14636_1774_1_27

@[reducible] noncomputable def ec14636_1774_1_64 :
    Nat :=
  Nat.mul (nat_lit 4) ec14636_1774_1_62

@[reducible] noncomputable def ec14636_1774_1_65 :
    Nat :=
  ec14636_1774_1_50 ec14636_1774_1_27

@[reducible] noncomputable def ec14636_1774_1_66 :
    Nat :=
  ec14636_1774_1_48 ec14636_1774_1_29

@[reducible] noncomputable def ec14636_1774_1_67 :
    Nat :=
  ec14636_1774_1_50 ec14636_1774_1_29

@[reducible] noncomputable def ec14636_1774_1_68 :
    Nat :=
  Nat.mul (nat_lit 4) ec14636_1774_1_67

@[reducible] noncomputable def ec14636_1774_1_69 :
    Nat :=
  Nat.mul (nat_lit 256) ec14636_1774_1_66

@[reducible] noncomputable def ec14636_1774_1_70 :
    Nat :=
  ec14636_1774_1_48 ec14636_1774_1_34

@[reducible] noncomputable def ec14636_1774_1_71 :
    Nat :=
  ec14636_1774_1_50 ec14636_1774_1_34

@[reducible] noncomputable def ec14636_1774_1_73 :
    Nat :=
  ec14636_1774_1_48 ec14636_1774_1_37

@[reducible] noncomputable def ec14636_1774_1_74 :
    Nat :=
  ec14636_1774_1_50 ec14636_1774_1_37

@[reducible] noncomputable def ec14636_1774_1_76 :
    Nat :=
  ec14636_1774_1_48 ec14636_1774_1_38

@[reducible] noncomputable def ec14636_1774_1_77 :
    Nat :=
  Nat.mul (nat_lit 120) ec14636_1774_1_73

@[reducible] noncomputable def ec14636_1774_1_78 :
    Nat :=
  Nat.mul (nat_lit 6000) ec14636_1774_1_74

@[reducible] noncomputable def ec14636_1774_1_79 :
    Nat :=
  ec14636_1774_1_50 ec14636_1774_1_38

@[reducible] noncomputable def ec14636_1774_1_80 :
    Nat :=
  ec14636_1774_1_50 ec14636_1774_1_40

@[reducible] noncomputable def ec14636_1774_1_81 :
    Nat :=
  ec14636_1774_1_48 ec14636_1774_1_40

@[reducible] noncomputable def ec14636_1774_1_83 :
    Nat :=
  Nat.add ec14636_1774_1_52 ec14636_1774_1_56

@[reducible] noncomputable def ec14636_1774_1_85 :
    Nat :=
  ec14636_1774_1_3 ec14636_1774_1_83

@[reducible] noncomputable def ec14636_1774_1_86 :
    Nat :=
  Nat.add ec14636_1774_1_57 ec14636_1774_1_61

@[reducible] noncomputable def ec14636_1774_1_91 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 188159)) ec14636_1774_1_86

@[reducible] noncomputable def ec14636_1774_1_93 :
    Nat :=
  Nat.add ec14636_1774_1_64 ec14636_1774_1_65

@[reducible] noncomputable def ec14636_1774_1_94 :
    Nat :=
  Nat.add ec14636_1774_1_60 ec14636_1774_1_69

@[reducible] noncomputable def ec14636_1774_1_95 :
    Nat :=
  Nat.add ec14636_1774_1_68 ec14636_1774_1_63

@[reducible] noncomputable def ec14636_1774_1_96 :
    Nat :=
  Nat.add ec14636_1774_1_53 ec14636_1774_1_81

@[reducible] noncomputable def ec14636_1774_1_97 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 734)) ec14636_1774_1_94

@[reducible] noncomputable def ec14636_1774_1_98 :
    Nat :=
  ec14636_1774_1_2 ec14636_1774_1_95

@[reducible] noncomputable def ec14636_1774_1_99 :
    Nat :=
  ec14636_1774_1_2 ec14636_1774_1_96

@[reducible] noncomputable def ec14636_1774_1_100 :
    Nat :=
  Nat.add ec14636_1774_1_78 ec14636_1774_1_70

@[reducible] noncomputable def ec14636_1774_1_101 :
    Nat :=
  Nat.add ec14636_1774_1_71 ec14636_1774_1_76

@[reducible] noncomputable def ec14636_1774_1_103 :
    Nat :=
  ec14636_1774_1_1 ec14636_1774_1_100

@[reducible] noncomputable def ec14636_1774_1_104 :
    Nat :=
  ec14636_1774_1_1 ec14636_1774_1_101

@[reducible] noncomputable def ec14636_1774_1_105 :
    Nat :=
  Nat.add ec14636_1774_1_79 ec14636_1774_1_77

@[reducible] noncomputable def ec14636_1774_1_106 :
    Nat :=
  Nat.add ec14636_1774_1_80 ec14636_1774_1_73

@[reducible] noncomputable def ec14636_1774_1_107 :
    Nat :=
  ec14636_1774_1_2 ec14636_1774_1_106

@[reducible] noncomputable def ec14636_1774_1_108 :
    Nat :=
  ec14636_1774_1_1 ec14636_1774_1_105

@[reducible] noncomputable def ec14636_1774_1_109 :
    Nat :=
  Nat.add ec14636_1774_1_93 ec14636_1774_1_54

@[reducible] noncomputable def ec14636_1774_1_110 :
    Nat :=
  ec14636_1774_1_2 ec14636_1774_1_109

@[reducible] noncomputable def ec14636_1774_1_112 :
    Nat :=
  Nat.add ec14636_1774_1_104 ec14636_1774_1_58

@[reducible] noncomputable def ec14636_1774_1_114 :
    Nat :=
  Nat.add ec14636_1774_1_97 ec14636_1774_1_107

@[reducible] noncomputable def ec14636_1774_1_116 :
    Nat :=
  Nat.add ec14636_1774_1_110 ec14636_1774_1_91

@[reducible] noncomputable def ec14636_1774_1_117 :
    Nat :=
  Nat.add ec14636_1774_1_103 ec14636_1774_1_108

@[reducible] noncomputable def ec14636_1774_1_120 :
    Nat :=
  Nat.add ec14636_1774_1_85 ec14636_1774_1_117

@[reducible] noncomputable def ec14636_1774_1_121 :
    Nat :=
  Nat.add ec14636_1774_1_98 ec14636_1774_1_114

@[reducible] noncomputable def ec14636_1774_1_122 :
    Nat :=
  Nat.add ec14636_1774_1_99 ec14636_1774_1_116

@[reducible] noncomputable def ec14636_1774_1_136 :
    Nat :=
  Nat.add ec14636_1774_1_112 ec14636_1774_1_120

@[reducible] noncomputable def ec14636_1774_1_137 :
    Nat :=
  Nat.add ec14636_1774_1_122 ec14636_1774_1_121

@[reducible] noncomputable def ec14636_1937_1_18 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1937_1_17

@[reducible] noncomputable def ec14636_1937_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec14636_1937_1_9

@[reducible] noncomputable def ec14636_1937_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1937_1_17

@[reducible] noncomputable def ec14636_1937_1_22 :
    Nat :=
  ec14636_1937_1_21 (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_24 :
    Nat :=
  ec14636_1937_1_18 (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_25 :
    Nat :=
  Nat.mul (nat_lit 10000) ec14636_1937_1_24

@[reducible] noncomputable def ec14636_1937_1_26 :
    Nat :=
  Nat.add (nat_lit 0) ec14636_1937_1_22

@[reducible] noncomputable def ec14636_1937_1_28 :
    Nat :=
  ec14636_1937_1_21 ec14636_1937_1_6

@[reducible] noncomputable def ec14636_1937_1_33 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec14636_1937_1_26

@[reducible] noncomputable def ec14636_1937_1_39 :
    Nat :=
  Nat.add ec14636_1937_1_25 ec14636_1937_1_28

@[reducible] noncomputable def ec14636_1937_1_47 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec14636_1937_1_45

@[reducible] noncomputable def ec14636_1937_1_50 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec14636_1937_1_45

@[reducible] noncomputable def ec14636_1937_1_51 :
    Nat :=
  ec14636_1937_1_47 (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_52 :
    Nat :=
  ec14636_1937_1_50 (nat_lit 1)

@[reducible] noncomputable def ec14636_1937_1_53 :
    Nat :=
  ec14636_1937_1_47 ec14636_1937_1_3

@[reducible] noncomputable def ec14636_1937_1_54 :
    Nat :=
  Nat.add (nat_lit 0) ec14636_1937_1_51

@[reducible] noncomputable def ec14636_1937_1_55 :
    Nat :=
  ec14636_1937_1_50 ec14636_1937_1_3

@[reducible] noncomputable def ec14636_1937_1_56 :
    Nat :=
  ec14636_1937_1_50 ec14636_1937_1_15

@[reducible] noncomputable def ec14636_1937_1_57 :
    Nat :=
  ec14636_1937_1_47 ec14636_1937_1_15

@[reducible] noncomputable def ec14636_1937_1_58 :
    Nat :=
  ec14636_1937_1_2 ec14636_1937_1_54

@[reducible] noncomputable def ec14636_1937_1_59 :
    Nat :=
  Nat.mul (nat_lit 594) ec14636_1937_1_56

@[reducible] noncomputable def ec14636_1937_1_61 :
    Nat :=
  ec14636_1937_1_50 ec14636_1937_1_23

@[reducible] noncomputable def ec14636_1937_1_62 :
    Nat :=
  ec14636_1937_1_47 ec14636_1937_1_23

@[reducible] noncomputable def ec14636_1937_1_63 :
    Nat :=
  Nat.mul (nat_lit 4) ec14636_1937_1_61

@[reducible] noncomputable def ec14636_1937_1_64 :
    Nat :=
  ec14636_1937_1_47 ec14636_1937_1_27

@[reducible] noncomputable def ec14636_1937_1_65 :
    Nat :=
  ec14636_1937_1_50 ec14636_1937_1_27

@[reducible] noncomputable def ec14636_1937_1_66 :
    Nat :=
  ec14636_1937_1_47 ec14636_1937_1_29

@[reducible] noncomputable def ec14636_1937_1_67 :
    Nat :=
  ec14636_1937_1_50 ec14636_1937_1_29

@[reducible] noncomputable def ec14636_1937_1_68 :
    Nat :=
  ec14636_1937_1_50 ec14636_1937_1_34

@[reducible] noncomputable def ec14636_1937_1_69 :
    Nat :=
  Nat.mul (nat_lit 4) ec14636_1937_1_67

@[reducible] noncomputable def ec14636_1937_1_70 :
    Nat :=
  Nat.mul (nat_lit 256) ec14636_1937_1_66

@[reducible] noncomputable def ec14636_1937_1_71 :
    Nat :=
  ec14636_1937_1_47 ec14636_1937_1_34

@[reducible] noncomputable def ec14636_1937_1_73 :
    Nat :=
  ec14636_1937_1_50 ec14636_1937_1_36

@[reducible] noncomputable def ec14636_1937_1_74 :
    Nat :=
  ec14636_1937_1_47 ec14636_1937_1_36

@[reducible] noncomputable def ec14636_1937_1_76 :
    Nat :=
  Nat.mul (nat_lit 6000) ec14636_1937_1_73

@[reducible] noncomputable def ec14636_1937_1_77 :
    Nat :=
  ec14636_1937_1_50 ec14636_1937_1_38

@[reducible] noncomputable def ec14636_1937_1_78 :
    Nat :=
  ec14636_1937_1_47 ec14636_1937_1_38

@[reducible] noncomputable def ec14636_1937_1_79 :
    Nat :=
  Nat.mul (nat_lit 5000) ec14636_1937_1_74

@[reducible] noncomputable def ec14636_1937_1_80 :
    Nat :=
  ec14636_1937_1_47 ec14636_1937_1_41

@[reducible] noncomputable def ec14636_1937_1_81 :
    Nat :=
  ec14636_1937_1_50 ec14636_1937_1_41

@[reducible] noncomputable def ec14636_1937_1_83 :
    Nat :=
  Nat.add ec14636_1937_1_52 ec14636_1937_1_57

@[reducible] noncomputable def ec14636_1937_1_85 :
    Nat :=
  ec14636_1937_1_2 ec14636_1937_1_83

@[reducible] noncomputable def ec14636_1937_1_86 :
    Nat :=
  Nat.add ec14636_1937_1_56 ec14636_1937_1_62

@[reducible] noncomputable def ec14636_1937_1_91 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31999)) ec14636_1937_1_86

@[reducible] noncomputable def ec14636_1937_1_93 :
    Nat :=
  Nat.add ec14636_1937_1_63 ec14636_1937_1_65

@[reducible] noncomputable def ec14636_1937_1_94 :
    Nat :=
  Nat.add ec14636_1937_1_59 ec14636_1937_1_70

@[reducible] noncomputable def ec14636_1937_1_95 :
    Nat :=
  Nat.add ec14636_1937_1_55 ec14636_1937_1_80

@[reducible] noncomputable def ec14636_1937_1_96 :
    Nat :=
  Nat.add ec14636_1937_1_69 ec14636_1937_1_64

@[reducible] noncomputable def ec14636_1937_1_97 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 124)) ec14636_1937_1_94

@[reducible] noncomputable def ec14636_1937_1_98 :
    Nat :=
  ec14636_1937_1_0 ec14636_1937_1_95

@[reducible] noncomputable def ec14636_1937_1_99 :
    Nat :=
  ec14636_1937_1_0 ec14636_1937_1_96

@[reducible] noncomputable def ec14636_1937_1_100 :
    Nat :=
  Nat.add ec14636_1937_1_68 ec14636_1937_1_78

@[reducible] noncomputable def ec14636_1937_1_101 :
    Nat :=
  Nat.add ec14636_1937_1_76 ec14636_1937_1_71

@[reducible] noncomputable def ec14636_1937_1_103 :
    Nat :=
  ec14636_1937_1_1 ec14636_1937_1_100

@[reducible] noncomputable def ec14636_1937_1_104 :
    Nat :=
  ec14636_1937_1_1 ec14636_1937_1_101

@[reducible] noncomputable def ec14636_1937_1_105 :
    Nat :=
  Nat.add ec14636_1937_1_77 ec14636_1937_1_79

@[reducible] noncomputable def ec14636_1937_1_106 :
    Nat :=
  Nat.add ec14636_1937_1_81 ec14636_1937_1_74

@[reducible] noncomputable def ec14636_1937_1_107 :
    Nat :=
  ec14636_1937_1_0 ec14636_1937_1_106

@[reducible] noncomputable def ec14636_1937_1_108 :
    Nat :=
  ec14636_1937_1_1 ec14636_1937_1_105

@[reducible] noncomputable def ec14636_1937_1_109 :
    Nat :=
  Nat.add ec14636_1937_1_93 ec14636_1937_1_53

@[reducible] noncomputable def ec14636_1937_1_110 :
    Nat :=
  ec14636_1937_1_0 ec14636_1937_1_109

@[reducible] noncomputable def ec14636_1937_1_112 :
    Nat :=
  Nat.add ec14636_1937_1_103 ec14636_1937_1_58

@[reducible] noncomputable def ec14636_1937_1_114 :
    Nat :=
  Nat.add ec14636_1937_1_97 ec14636_1937_1_107

@[reducible] noncomputable def ec14636_1937_1_116 :
    Nat :=
  Nat.add ec14636_1937_1_110 ec14636_1937_1_91

@[reducible] noncomputable def ec14636_1937_1_117 :
    Nat :=
  Nat.add ec14636_1937_1_104 ec14636_1937_1_108

@[reducible] noncomputable def ec14636_1937_1_120 :
    Nat :=
  Nat.add ec14636_1937_1_85 ec14636_1937_1_117

@[reducible] noncomputable def ec14636_1937_1_121 :
    Nat :=
  Nat.add ec14636_1937_1_99 ec14636_1937_1_114

@[reducible] noncomputable def ec14636_1937_1_122 :
    Nat :=
  Nat.add ec14636_1937_1_98 ec14636_1937_1_116

@[reducible] noncomputable def ec14636_1937_1_136 :
    Nat :=
  Nat.add ec14636_1937_1_112 ec14636_1937_1_120

@[reducible] noncomputable def ec14636_1937_1_137 :
    Nat :=
  Nat.add ec14636_1937_1_122 ec14636_1937_1_121

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Support
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Support estimates for the pulse cells

The common and input walls, the especially large support needed for
controllers, and gap-wall bounds separating packets at small support.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open scoped Classical

variable {q : ℕ} (p : Params q) (P : Plane)

/-! ### Gap separation -/

variable {P}

@[reducible] noncomputable def ec9761_2956_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_2956_1_17

@[reducible] noncomputable def ec9761_2956_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_2956_1_17

@[reducible] noncomputable def ec9761_2956_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9761_2956_1_9

@[reducible] noncomputable def ec9761_2956_1_23 :
    Nat :=
  ec9761_2956_1_21 (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_25 :
    Nat :=
  ec9761_2956_1_20 (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_26 :
    Nat :=
  Nat.mul (nat_lit 10000) ec9761_2956_1_25

@[reducible] noncomputable def ec9761_2956_1_27 :
    Nat :=
  Nat.add (nat_lit 0) ec9761_2956_1_23

@[reducible] noncomputable def ec9761_2956_1_28 :
    Nat :=
  ec9761_2956_1_21 ec9761_2956_1_4

@[reducible] noncomputable def ec9761_2956_1_33 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec9761_2956_1_27

@[reducible] noncomputable def ec9761_2956_1_41 :
    Nat :=
  Nat.add ec9761_2956_1_26 ec9761_2956_1_28

@[reducible] noncomputable def ec9761_2956_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec9761_2956_1_58

@[reducible] noncomputable def ec9761_2956_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec9761_2956_1_58

@[reducible] noncomputable def ec9761_2956_1_62 :
    Nat :=
  ec9761_2956_1_61 (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_63 :
    Nat :=
  ec9761_2956_1_60 (nat_lit 1)

@[reducible] noncomputable def ec9761_2956_1_64 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_3

@[reducible] noncomputable def ec9761_2956_1_65 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_3

@[reducible] noncomputable def ec9761_2956_1_66 :
    Nat :=
  Nat.add (nat_lit 0) ec9761_2956_1_63

@[reducible] noncomputable def ec9761_2956_1_67 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_16

@[reducible] noncomputable def ec9761_2956_1_68 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_16

@[reducible] noncomputable def ec9761_2956_1_69 :
    Nat :=
  Nat.mul (nat_lit 594) ec9761_2956_1_64

@[reducible] noncomputable def ec9761_2956_1_71 :
    Nat :=
  ec9761_2956_1_0 ec9761_2956_1_66

@[reducible] noncomputable def ec9761_2956_1_72 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_24

@[reducible] noncomputable def ec9761_2956_1_74 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_24

@[reducible] noncomputable def ec9761_2956_1_76 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_29

@[reducible] noncomputable def ec9761_2956_1_77 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_29

@[reducible] noncomputable def ec9761_2956_1_78 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_30

@[reducible] noncomputable def ec9761_2956_1_79 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_30

@[reducible] noncomputable def ec9761_2956_1_81 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_35

@[reducible] noncomputable def ec9761_2956_1_82 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_35

@[reducible] noncomputable def ec9761_2956_1_84 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_38

@[reducible] noncomputable def ec9761_2956_1_85 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_38

@[reducible] noncomputable def ec9761_2956_1_86 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_40

@[reducible] noncomputable def ec9761_2956_1_87 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_40

@[reducible] noncomputable def ec9761_2956_1_88 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_43

@[reducible] noncomputable def ec9761_2956_1_89 :
    Nat :=
  Nat.mul (nat_lit 4) ec9761_2956_1_87

@[reducible] noncomputable def ec9761_2956_1_90 :
    Nat :=
  Nat.mul (nat_lit 2) ec9761_2956_1_87

@[reducible] noncomputable def ec9761_2956_1_91 :
    Nat :=
  Nat.mul (nat_lit 10) ec9761_2956_1_86

@[reducible] noncomputable def ec9761_2956_1_92 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_43

@[reducible] noncomputable def ec9761_2956_1_93 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_47

@[reducible] noncomputable def ec9761_2956_1_94 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_47

@[reducible] noncomputable def ec9761_2956_1_96 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_54

@[reducible] noncomputable def ec9761_2956_1_97 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_54

@[reducible] noncomputable def ec9761_2956_1_98 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_55

@[reducible] noncomputable def ec9761_2956_1_99 :
    Nat :=
  Nat.mul (nat_lit 4) ec9761_2956_1_96

@[reducible] noncomputable def ec9761_2956_1_100 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_55

@[reducible] noncomputable def ec9761_2956_1_101 :
    Nat :=
  ec9761_2956_1_61 ec9761_2956_1_57

@[reducible] noncomputable def ec9761_2956_1_102 :
    Nat :=
  ec9761_2956_1_60 ec9761_2956_1_57

@[reducible] noncomputable def ec9761_2956_1_105 :
    Nat :=
  Nat.mul (nat_lit 256) ec9761_2956_1_102

@[reducible] noncomputable def ec9761_2956_1_107 :
    Nat :=
  Nat.mul (nat_lit 4) ec9761_2956_1_101

@[reducible] noncomputable def ec9761_2956_1_110 :
    Nat :=
  Nat.add ec9761_2956_1_62 ec9761_2956_1_65

@[reducible] noncomputable def ec9761_2956_1_111 :
    Nat :=
  ec9761_2956_1_0 ec9761_2956_1_110

@[reducible] noncomputable def ec9761_2956_1_115 :
    Nat :=
  Nat.add ec9761_2956_1_72 ec9761_2956_1_68

@[reducible] noncomputable def ec9761_2956_1_116 :
    Nat :=
  ec9761_2956_1_6 ec9761_2956_1_115

@[reducible] noncomputable def ec9761_2956_1_117 :
    Nat :=
  Nat.add ec9761_2956_1_67 ec9761_2956_1_81

@[reducible] noncomputable def ec9761_2956_1_118 :
    Nat :=
  ec9761_2956_1_6 ec9761_2956_1_117

@[reducible] noncomputable def ec9761_2956_1_119 :
    Nat :=
  Nat.add ec9761_2956_1_78 ec9761_2956_1_82

@[reducible] noncomputable def ec9761_2956_1_120 :
    Nat :=
  Nat.add ec9761_2956_1_76 ec9761_2956_1_85

@[reducible] noncomputable def ec9761_2956_1_121 :
    Nat :=
  Nat.add ec9761_2956_1_74 ec9761_2956_1_90

@[reducible] noncomputable def ec9761_2956_1_122 :
    Nat :=
  Nat.add ec9761_2956_1_64 ec9761_2956_1_97

@[reducible] noncomputable def ec9761_2956_1_123 :
    Nat :=
  ec9761_2956_1_6 ec9761_2956_1_120

@[reducible] noncomputable def ec9761_2956_1_124 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255)) ec9761_2956_1_122

@[reducible] noncomputable def ec9761_2956_1_125 :
    Nat :=
  ec9761_2956_1_6 ec9761_2956_1_121

@[reducible] noncomputable def ec9761_2956_1_126 :
    Nat :=
  Nat.add ec9761_2956_1_91 ec9761_2956_1_79

@[reducible] noncomputable def ec9761_2956_1_127 :
    Nat :=
  ec9761_2956_1_6 ec9761_2956_1_126

@[reducible] noncomputable def ec9761_2956_1_128 :
    Nat :=
  Nat.add ec9761_2956_1_84 ec9761_2956_1_89

@[reducible] noncomputable def ec9761_2956_1_129 :
    Nat :=
  Nat.add ec9761_2956_1_69 ec9761_2956_1_105

@[reducible] noncomputable def ec9761_2956_1_130 :
    Nat :=
  Nat.add ec9761_2956_1_88 ec9761_2956_1_87

@[reducible] noncomputable def ec9761_2956_1_131 :
    Nat :=
  ec9761_2956_1_6 ec9761_2956_1_128

@[reducible] noncomputable def ec9761_2956_1_133 :
    Nat :=
  ec9761_2956_1_1 ec9761_2956_1_130

@[reducible] noncomputable def ec9761_2956_1_134 :
    Nat :=
  Nat.add ec9761_2956_1_93 ec9761_2956_1_92

@[reducible] noncomputable def ec9761_2956_1_135 :
    Nat :=
  ec9761_2956_1_1 ec9761_2956_1_134

@[reducible] noncomputable def ec9761_2956_1_136 :
    Nat :=
  Nat.add ec9761_2956_1_71 ec9761_2956_1_111

@[reducible] noncomputable def ec9761_2956_1_137 :
    Nat :=
  Nat.add ec9761_2956_1_99 ec9761_2956_1_98

@[reducible] noncomputable def ec9761_2956_1_138 :
    Nat :=
  Nat.add ec9761_2956_1_107 ec9761_2956_1_100

@[reducible] noncomputable def ec9761_2956_1_139 :
    Nat :=
  ec9761_2956_1_1 ec9761_2956_1_138

@[reducible] noncomputable def ec9761_2956_1_140 :
    Nat :=
  Nat.add ec9761_2956_1_119 ec9761_2956_1_77

@[reducible] noncomputable def ec9761_2956_1_141 :
    Nat :=
  ec9761_2956_1_6 ec9761_2956_1_140

@[reducible] noncomputable def ec9761_2956_1_142 :
    Nat :=
  Nat.add ec9761_2956_1_137 ec9761_2956_1_94

@[reducible] noncomputable def ec9761_2956_1_143 :
    Nat :=
  ec9761_2956_1_1 ec9761_2956_1_142

@[reducible] noncomputable def ec9761_2956_1_145 :
    Nat :=
  Nat.add ec9761_2956_1_116 ec9761_2956_1_131

@[reducible] noncomputable def ec9761_2956_1_147 :
    Nat :=
  Nat.add ec9761_2956_1_125 ec9761_2956_1_127

@[reducible] noncomputable def ec9761_2956_1_148 :
    Nat :=
  Nat.add ec9761_2956_1_123 ec9761_2956_1_136

@[reducible] noncomputable def ec9761_2956_1_149 :
    Nat :=
  Nat.add ec9761_2956_1_129 ec9761_2956_1_133

@[reducible] noncomputable def ec9761_2956_1_150 :
    Nat :=
  Nat.add ec9761_2956_1_124 ec9761_2956_1_139

@[reducible] noncomputable def ec9761_2956_1_151 :
    Nat :=
  Nat.add ec9761_2956_1_118 ec9761_2956_1_141

@[reducible] noncomputable def ec9761_2956_1_153 :
    Nat :=
  Nat.add ec9761_2956_1_135 ec9761_2956_1_143

@[reducible] noncomputable def ec9761_2956_1_157 :
    Nat :=
  Nat.add ec9761_2956_1_145 ec9761_2956_1_147

@[reducible] noncomputable def ec9761_2956_1_159 :
    Nat :=
  Nat.add ec9761_2956_1_149 ec9761_2956_1_151

@[reducible] noncomputable def ec9761_2956_1_162 :
    Nat :=
  Nat.add ec9761_2956_1_153 ec9761_2956_1_150

@[reducible] noncomputable def ec9761_2956_1_178 :
    Nat :=
  Nat.add ec9761_2956_1_148 ec9761_2956_1_157

@[reducible] noncomputable def ec9761_2956_1_180 :
    Nat :=
  Nat.add ec9761_2956_1_162 ec9761_2956_1_159

@[reducible] noncomputable def ec9761_3869_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec9761_3869_1_11

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Geometry_Wall
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Fan walls

For sufficiently positive horizontal coordinate, small support at a wall
forces membership in the open sector, hence walls for all other bins have
large support.
Here we apply the pin estimate to two wall profiles; their arguments need
not separately be away from the origin.
-/

section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params

open OAI.NumberTheory.Transcendence.Tensor (Plane)

variable {q : ℕ} (p : Params q) {P : Plane}

@[reducible] noncomputable def ec52440_971_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec52440_971_1_7

@[reducible] noncomputable def ec52440_971_1_19 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec52440_971_1_15

@[reducible] noncomputable def ec52440_971_1_21 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec52440_971_1_15

@[reducible] noncomputable def ec52440_971_1_22 :
    Nat :=
  ec52440_971_1_21 (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_24 :
    Nat :=
  ec52440_971_1_19 (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_25 :
    Nat :=
  Nat.add (nat_lit 0) ec52440_971_1_24

@[reducible] noncomputable def ec52440_971_1_26 :
    Nat :=
  Nat.mul (nat_lit 10000) ec52440_971_1_22

@[reducible] noncomputable def ec52440_971_1_27 :
    Nat :=
  ec52440_971_1_19 ec52440_971_1_5

@[reducible] noncomputable def ec52440_971_1_33 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec52440_971_1_25

@[reducible] noncomputable def ec52440_971_1_41 :
    Nat :=
  Nat.add ec52440_971_1_26 ec52440_971_1_27

@[reducible] noncomputable def ec52440_971_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec52440_971_1_58

@[reducible] noncomputable def ec52440_971_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec52440_971_1_58

@[reducible] noncomputable def ec52440_971_1_61 :
    Nat :=
  ec52440_971_1_60 (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_62 :
    Nat :=
  ec52440_971_1_59 (nat_lit 1)

@[reducible] noncomputable def ec52440_971_1_63 :
    Nat :=
  Nat.add (nat_lit 0) ec52440_971_1_61

@[reducible] noncomputable def ec52440_971_1_64 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_4

@[reducible] noncomputable def ec52440_971_1_65 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_4

@[reducible] noncomputable def ec52440_971_1_66 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_13

@[reducible] noncomputable def ec52440_971_1_67 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_13

@[reducible] noncomputable def ec52440_971_1_68 :
    Nat :=
  Nat.mul (nat_lit 594) ec52440_971_1_64

@[reducible] noncomputable def ec52440_971_1_69 :
    Nat :=
  ec52440_971_1_1 ec52440_971_1_63

@[reducible] noncomputable def ec52440_971_1_72 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_23

@[reducible] noncomputable def ec52440_971_1_73 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_23

@[reducible] noncomputable def ec52440_971_1_75 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_28

@[reducible] noncomputable def ec52440_971_1_76 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_28

@[reducible] noncomputable def ec52440_971_1_77 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_29

@[reducible] noncomputable def ec52440_971_1_78 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_29

@[reducible] noncomputable def ec52440_971_1_80 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_34

@[reducible] noncomputable def ec52440_971_1_81 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_34

@[reducible] noncomputable def ec52440_971_1_83 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_37

@[reducible] noncomputable def ec52440_971_1_84 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_37

@[reducible] noncomputable def ec52440_971_1_85 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_39

@[reducible] noncomputable def ec52440_971_1_86 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_39

@[reducible] noncomputable def ec52440_971_1_87 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_42

@[reducible] noncomputable def ec52440_971_1_88 :
    Nat :=
  Nat.mul (nat_lit 2) ec52440_971_1_85

@[reducible] noncomputable def ec52440_971_1_89 :
    Nat :=
  Nat.mul (nat_lit 5000) ec52440_971_1_86

@[reducible] noncomputable def ec52440_971_1_90 :
    Nat :=
  Nat.mul (nat_lit 4) ec52440_971_1_85

@[reducible] noncomputable def ec52440_971_1_91 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_42

@[reducible] noncomputable def ec52440_971_1_92 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_47

@[reducible] noncomputable def ec52440_971_1_93 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_47

@[reducible] noncomputable def ec52440_971_1_95 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_52

@[reducible] noncomputable def ec52440_971_1_96 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_52

@[reducible] noncomputable def ec52440_971_1_97 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_54

@[reducible] noncomputable def ec52440_971_1_98 :
    Nat :=
  Nat.mul (nat_lit 4) ec52440_971_1_96

@[reducible] noncomputable def ec52440_971_1_99 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_54

@[reducible] noncomputable def ec52440_971_1_100 :
    Nat :=
  ec52440_971_1_60 ec52440_971_1_56

@[reducible] noncomputable def ec52440_971_1_101 :
    Nat :=
  ec52440_971_1_59 ec52440_971_1_56

@[reducible] noncomputable def ec52440_971_1_102 :
    Nat :=
  Nat.mul (nat_lit 256) ec52440_971_1_100

@[reducible] noncomputable def ec52440_971_1_106 :
    Nat :=
  Nat.mul (nat_lit 4) ec52440_971_1_101

@[reducible] noncomputable def ec52440_971_1_109 :
    Nat :=
  Nat.add ec52440_971_1_62 ec52440_971_1_65

@[reducible] noncomputable def ec52440_971_1_110 :
    Nat :=
  ec52440_971_1_1 ec52440_971_1_109

@[reducible] noncomputable def ec52440_971_1_114 :
    Nat :=
  Nat.add ec52440_971_1_73 ec52440_971_1_67

@[reducible] noncomputable def ec52440_971_1_115 :
    Nat :=
  ec52440_971_1_6 ec52440_971_1_114

@[reducible] noncomputable def ec52440_971_1_116 :
    Nat :=
  Nat.add ec52440_971_1_66 ec52440_971_1_81

@[reducible] noncomputable def ec52440_971_1_117 :
    Nat :=
  ec52440_971_1_6 ec52440_971_1_116

@[reducible] noncomputable def ec52440_971_1_118 :
    Nat :=
  Nat.add ec52440_971_1_77 ec52440_971_1_80

@[reducible] noncomputable def ec52440_971_1_119 :
    Nat :=
  Nat.add ec52440_971_1_75 ec52440_971_1_83

@[reducible] noncomputable def ec52440_971_1_120 :
    Nat :=
  Nat.add ec52440_971_1_64 ec52440_971_1_95

@[reducible] noncomputable def ec52440_971_1_121 :
    Nat :=
  Nat.add ec52440_971_1_72 ec52440_971_1_88

@[reducible] noncomputable def ec52440_971_1_122 :
    Nat :=
  ec52440_971_1_6 ec52440_971_1_119

@[reducible] noncomputable def ec52440_971_1_123 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639231)) ec52440_971_1_120

@[reducible] noncomputable def ec52440_971_1_124 :
    Nat :=
  ec52440_971_1_6 ec52440_971_1_121

@[reducible] noncomputable def ec52440_971_1_125 :
    Nat :=
  Nat.add ec52440_971_1_89 ec52440_971_1_78

@[reducible] noncomputable def ec52440_971_1_126 :
    Nat :=
  ec52440_971_1_6 ec52440_971_1_125

@[reducible] noncomputable def ec52440_971_1_127 :
    Nat :=
  Nat.add ec52440_971_1_84 ec52440_971_1_90

@[reducible] noncomputable def ec52440_971_1_128 :
    Nat :=
  Nat.add ec52440_971_1_68 ec52440_971_1_102

@[reducible] noncomputable def ec52440_971_1_129 :
    Nat :=
  Nat.add ec52440_971_1_87 ec52440_971_1_85

@[reducible] noncomputable def ec52440_971_1_130 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2496)) ec52440_971_1_128

@[reducible] noncomputable def ec52440_971_1_131 :
    Nat :=
  ec52440_971_1_6 ec52440_971_1_127

@[reducible] noncomputable def ec52440_971_1_132 :
    Nat :=
  ec52440_971_1_2 ec52440_971_1_129

@[reducible] noncomputable def ec52440_971_1_134 :
    Nat :=
  Nat.add ec52440_971_1_93 ec52440_971_1_91

@[reducible] noncomputable def ec52440_971_1_135 :
    Nat :=
  ec52440_971_1_2 ec52440_971_1_134

@[reducible] noncomputable def ec52440_971_1_136 :
    Nat :=
  Nat.add ec52440_971_1_69 ec52440_971_1_110

@[reducible] noncomputable def ec52440_971_1_137 :
    Nat :=
  Nat.add ec52440_971_1_98 ec52440_971_1_97

@[reducible] noncomputable def ec52440_971_1_138 :
    Nat :=
  Nat.add ec52440_971_1_106 ec52440_971_1_99

@[reducible] noncomputable def ec52440_971_1_139 :
    Nat :=
  ec52440_971_1_2 ec52440_971_1_138

@[reducible] noncomputable def ec52440_971_1_140 :
    Nat :=
  Nat.add ec52440_971_1_118 ec52440_971_1_76

@[reducible] noncomputable def ec52440_971_1_141 :
    Nat :=
  ec52440_971_1_6 ec52440_971_1_140

@[reducible] noncomputable def ec52440_971_1_142 :
    Nat :=
  Nat.add ec52440_971_1_137 ec52440_971_1_92

@[reducible] noncomputable def ec52440_971_1_143 :
    Nat :=
  ec52440_971_1_2 ec52440_971_1_142

@[reducible] noncomputable def ec52440_971_1_145 :
    Nat :=
  Nat.add ec52440_971_1_115 ec52440_971_1_131

@[reducible] noncomputable def ec52440_971_1_147 :
    Nat :=
  Nat.add ec52440_971_1_124 ec52440_971_1_126

@[reducible] noncomputable def ec52440_971_1_148 :
    Nat :=
  Nat.add ec52440_971_1_122 ec52440_971_1_136

@[reducible] noncomputable def ec52440_971_1_149 :
    Nat :=
  Nat.add ec52440_971_1_130 ec52440_971_1_132

@[reducible] noncomputable def ec52440_971_1_150 :
    Nat :=
  Nat.add ec52440_971_1_123 ec52440_971_1_139

@[reducible] noncomputable def ec52440_971_1_151 :
    Nat :=
  Nat.add ec52440_971_1_117 ec52440_971_1_141

@[reducible] noncomputable def ec52440_971_1_153 :
    Nat :=
  Nat.add ec52440_971_1_135 ec52440_971_1_143

@[reducible] noncomputable def ec52440_971_1_157 :
    Nat :=
  Nat.add ec52440_971_1_145 ec52440_971_1_147

@[reducible] noncomputable def ec52440_971_1_159 :
    Nat :=
  Nat.add ec52440_971_1_149 ec52440_971_1_151

@[reducible] noncomputable def ec52440_971_1_162 :
    Nat :=
  Nat.add ec52440_971_1_153 ec52440_971_1_150

@[reducible] noncomputable def ec52440_971_1_178 :
    Nat :=
  Nat.add ec52440_971_1_148 ec52440_971_1_157

@[reducible] noncomputable def ec52440_971_1_180 :
    Nat :=
  Nat.add ec52440_971_1_162 ec52440_971_1_159

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_LowBand
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Digit.instDecidableLow _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

@[reducible] noncomputable def ec75964_1196_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_6 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec75964_1196_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_12 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec75964_1196_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_23 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_12 q p)

@[reducible] noncomputable def ec75964_1196_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec75964_1196_1_4

@[reducible] noncomputable def ec75964_1196_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_5

@[reducible] noncomputable def ec75964_1196_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec75964_1196_1_7

@[reducible] noncomputable def ec75964_1196_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_0

@[reducible] noncomputable def ec75964_1196_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec75964_1196_1_10

@[reducible] noncomputable def ec75964_1196_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec75964_1196_1_1

@[reducible] noncomputable def ec75964_1196_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec75964_1196_1_13

@[reducible] noncomputable def ec75964_1196_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_26

@[reducible] noncomputable def ec75964_1196_1_33 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_29

@[reducible] noncomputable def ec75964_1196_1_34 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_31

@[reducible] noncomputable def ec75964_1196_1_36 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @Nat.cast Real Real.instNatCast (ec75964_1196_1_6 q p)

@[reducible] noncomputable def ec75964_1196_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_29

@[reducible] noncomputable def ec75964_1196_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_26

@[reducible] noncomputable def ec75964_1196_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_31

@[reducible] noncomputable def ec75964_1196_1_43 :
    Nat :=
  ec75964_1196_1_39 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_44 :
    Nat :=
  ec75964_1196_1_34 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_45 :
    Nat :=
  ec75964_1196_1_38 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec75964_1196_1_24

@[reducible] noncomputable def ec75964_1196_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec75964_1196_1_30

@[reducible] noncomputable def ec75964_1196_1_48 :
    Nat :=
  ec75964_1196_1_32 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_49 :
    Nat :=
  ec75964_1196_1_33 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_50 :
    Nat :=
  ec75964_1196_1_37 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_25

@[reducible] noncomputable def ec75964_1196_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_27

@[reducible] noncomputable def ec75964_1196_1_56 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_36 q p)

@[reducible] noncomputable def ec75964_1196_1_58 :
    Nat :=
  Nat.mul (nat_lit 2) ec75964_1196_1_45

@[reducible] noncomputable def ec75964_1196_1_59 :
    Nat :=
  ec75964_1196_1_34 ec75964_1196_1_13

@[reducible] noncomputable def ec75964_1196_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec75964_1196_1_46

@[reducible] noncomputable def ec75964_1196_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_52

@[reducible] noncomputable def ec75964_1196_1_62 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1196_1_56 q p)

@[reducible] noncomputable def ec75964_1196_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_53

@[reducible] noncomputable def ec75964_1196_1_64 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_1196_1_44

@[reducible] noncomputable def ec75964_1196_1_65 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_11 (ec75964_1196_1_36 q p)

@[reducible] noncomputable def ec75964_1196_1_66 :
    Nat :=
  Nat.mul (nat_lit 10000) ec75964_1196_1_49

@[reducible] noncomputable def ec75964_1196_1_67 :
    Nat :=
  Nat.mul (nat_lit 10) ec75964_1196_1_43

@[reducible] noncomputable def ec75964_1196_1_68 :
    Nat :=
  ec75964_1196_1_37 ec75964_1196_1_10

@[reducible] noncomputable def ec75964_1196_1_69 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_1196_1_48

@[reducible] noncomputable def ec75964_1196_1_70 :
    Nat :=
  ec75964_1196_1_32 ec75964_1196_1_7

@[reducible] noncomputable def ec75964_1196_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec75964_1196_1_47

@[reducible] noncomputable def ec75964_1196_1_72 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_1196_1_50

@[reducible] noncomputable def ec75964_1196_1_73 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) (nat_lit 1) (ec75964_1196_1_36 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44))

@[reducible] noncomputable def ec75964_1196_1_74 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec75964_1196_1_60

@[reducible] noncomputable def ec75964_1196_1_75 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_63

@[reducible] noncomputable def ec75964_1196_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec75964_1196_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec75964_1196_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec75964_1196_1_71

@[reducible] noncomputable def ec75964_1196_1_78 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec75964_1196_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec75964_1196_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_61

@[reducible] noncomputable def ec75964_1196_1_80 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) (nat_lit 1) ec75964_1196_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30640))

@[reducible] noncomputable def ec75964_1196_1_81 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_65 q p)

@[reducible] noncomputable def ec75964_1196_1_82 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9)) ec75964_1196_1_64

@[reducible] noncomputable def ec75964_1196_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_77

@[reducible] noncomputable def ec75964_1196_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_74

@[reducible] noncomputable def ec75964_1196_1_86 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_74

@[reducible] noncomputable def ec75964_1196_1_87 :
    Nat :=
  ec75964_1196_1_15 ec75964_1196_1_69

@[reducible] noncomputable def ec75964_1196_1_88 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_77

@[reducible] noncomputable def ec75964_1196_1_89 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec75964_1196_1_72

@[reducible] noncomputable def ec75964_1196_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_79

@[reducible] noncomputable def ec75964_1196_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_75

@[reducible] noncomputable def ec75964_1196_1_93 :
    Nat :=
  ec75964_1196_1_83 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_94 :
    Nat :=
  ec75964_1196_1_85 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_95 :
    Nat :=
  ec75964_1196_1_88 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_96 :
    Nat :=
  ec75964_1196_1_86 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_98 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) (ec75964_1196_1_65 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

@[reducible] noncomputable def ec75964_1196_1_99 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) (nat_lit 1) (ec75964_1196_1_65 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24))

@[reducible] noncomputable def ec75964_1196_1_100 :
    Nat :=
  ec75964_1196_1_85 ec75964_1196_1_4

@[reducible] noncomputable def ec75964_1196_1_101 :
    Nat :=
  ec75964_1196_1_86 ec75964_1196_1_4

@[reducible] noncomputable def ec75964_1196_1_102 :
    Nat :=
  ec75964_1196_1_88 ec75964_1196_1_1

@[reducible] noncomputable def ec75964_1196_1_104 :
    Nat :=
  ec75964_1196_1_83 ec75964_1196_1_1

@[reducible] noncomputable def ec75964_1196_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_92

@[reducible] noncomputable def ec75964_1196_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_91

@[reducible] noncomputable def ec75964_1196_1_107 :
    Nat :=
  ec75964_1196_1_88 ec75964_1196_1_30

@[reducible] noncomputable def ec75964_1196_1_108 :
    Nat :=
  ec75964_1196_1_85 ec75964_1196_1_24

@[reducible] noncomputable def ec75964_1196_1_109 :
    Nat :=
  ec75964_1196_1_83 ec75964_1196_1_30

@[reducible] noncomputable def ec75964_1196_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_105

@[reducible] noncomputable def ec75964_1196_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_106

@[reducible] noncomputable def ec75964_1196_1_113 :
    Nat :=
  ec75964_1196_1_83 ec75964_1196_1_47

@[reducible] noncomputable def ec75964_1196_1_114 :
    Nat :=
  ec75964_1196_1_86 ec75964_1196_1_46

@[reducible] noncomputable def ec75964_1196_1_116 :
    Nat :=
  Nat.add ec75964_1196_1_58 ec75964_1196_1_70

@[reducible] noncomputable def ec75964_1196_1_117 :
    Nat :=
  Nat.add ec75964_1196_1_66 ec75964_1196_1_68

@[reducible] noncomputable def ec75964_1196_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_111

@[reducible] noncomputable def ec75964_1196_1_119 :
    Nat :=
  Nat.add ec75964_1196_1_67 ec75964_1196_1_59

@[reducible] noncomputable def ec75964_1196_1_120 :
    Nat :=
  ec75964_1196_1_88 ec75964_1196_1_47

@[reducible] noncomputable def ec75964_1196_1_121 :
    Nat :=
  ec75964_1196_1_85 ec75964_1196_1_46

@[reducible] noncomputable def ec75964_1196_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_110

@[reducible] noncomputable def ec75964_1196_1_123 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_84 (ec75964_1196_1_12 q p) ec75964_1196_1_28

@[reducible] noncomputable def ec75964_1196_1_124 :
    Nat :=
  ec75964_1196_1_83 ec75964_1196_1_71

@[reducible] noncomputable def ec75964_1196_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_122

@[reducible] noncomputable def ec75964_1196_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_118

@[reducible] noncomputable def ec75964_1196_1_128 :
    Nat :=
  ec75964_1196_1_86 ec75964_1196_1_60

@[reducible] noncomputable def ec75964_1196_1_129 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) ec75964_1196_1_41 (ec75964_1196_1_36 q p)

@[reducible] noncomputable def ec75964_1196_1_130 :
    Nat :=
  ec75964_1196_1_85 ec75964_1196_1_60

@[reducible] noncomputable def ec75964_1196_1_131 :
    Nat :=
  ec75964_1196_1_88 ec75964_1196_1_71

@[reducible] noncomputable def ec75964_1196_1_132 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_51 ec75964_1196_1_41 (ec75964_1196_1_65 q p)

@[reducible] noncomputable def ec75964_1196_1_133 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_123 q p)

@[reducible] noncomputable def ec75964_1196_1_135 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_1196_1_130

@[reducible] noncomputable def ec75964_1196_1_136 :
    Nat :=
  Nat.mul (nat_lit 2) ec75964_1196_1_128

@[reducible] noncomputable def ec75964_1196_1_137 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_11 (ec75964_1196_1_123 q p)

@[reducible] noncomputable def ec75964_1196_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_127

@[reducible] noncomputable def ec75964_1196_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_125

@[reducible] noncomputable def ec75964_1196_1_142 :
    Nat :=
  Nat.mul (nat_lit 2) ec75964_1196_1_131

@[reducible] noncomputable def ec75964_1196_1_143 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_139

@[reducible] noncomputable def ec75964_1196_1_144 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_139

@[reducible] noncomputable def ec75964_1196_1_145 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_1196_1_137 q p)

@[reducible] noncomputable def ec75964_1196_1_146 :
    Nat :=
  ec75964_1196_1_143 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_141

@[reducible] noncomputable def ec75964_1196_1_148 :
    Nat :=
  ec75964_1196_1_144 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_149 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec75964_1196_1_137 q p)

@[reducible] noncomputable def ec75964_1196_1_150 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_137 q p)

@[reducible] noncomputable def ec75964_1196_1_151 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1196_1_147

@[reducible] noncomputable def ec75964_1196_1_152 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1196_1_147

@[reducible] noncomputable def ec75964_1196_1_153 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_5

@[reducible] noncomputable def ec75964_1196_1_154 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_5

@[reducible] noncomputable def ec75964_1196_1_155 :
    Nat :=
  ec75964_1196_1_152 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_156 :
    Nat :=
  ec75964_1196_1_151 (nat_lit 1)

@[reducible] noncomputable def ec75964_1196_1_157 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_1196_1_155

@[reducible] noncomputable def ec75964_1196_1_158 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_0

@[reducible] noncomputable def ec75964_1196_1_159 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_1196_1_154

@[reducible] noncomputable def ec75964_1196_1_160 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_25

@[reducible] noncomputable def ec75964_1196_1_162 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_0

@[reducible] noncomputable def ec75964_1196_1_163 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_25

@[reducible] noncomputable def ec75964_1196_1_165 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_52

@[reducible] noncomputable def ec75964_1196_1_166 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_27

@[reducible] noncomputable def ec75964_1196_1_167 :
    Nat :=
  Nat.add ec75964_1196_1_160 (nat_lit 0)

@[reducible] noncomputable def ec75964_1196_1_168 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_27

@[reducible] noncomputable def ec75964_1196_1_169 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_52

@[reducible] noncomputable def ec75964_1196_1_170 :
    Nat :=
  ec75964_1196_1_17 ec75964_1196_1_159

@[reducible] noncomputable def ec75964_1196_1_171 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_51 ec75964_1196_1_115 (ec75964_1196_1_36 q p)

@[reducible] noncomputable def ec75964_1196_1_173 :
    Nat :=
  ec75964_1196_1_16 ec75964_1196_1_157

@[reducible] noncomputable def ec75964_1196_1_174 :
    Nat :=
  Nat.add ec75964_1196_1_95 ec75964_1196_1_113

@[reducible] noncomputable def ec75964_1196_1_175 :
    Nat :=
  Nat.add ec75964_1196_1_102 ec75964_1196_1_109

@[reducible] noncomputable def ec75964_1196_1_176 :
    Nat :=
  Nat.add ec75964_1196_1_96 ec75964_1196_1_121

@[reducible] noncomputable def ec75964_1196_1_177 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_61

@[reducible] noncomputable def ec75964_1196_1_178 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_61

@[reducible] noncomputable def ec75964_1196_1_179 :
    Nat :=
  Nat.add ec75964_1196_1_101 ec75964_1196_1_108

@[reducible] noncomputable def ec75964_1196_1_180 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_53

@[reducible] noncomputable def ec75964_1196_1_181 :
    Nat :=
  Nat.mul (nat_lit 1) ec75964_1196_1_168

@[reducible] noncomputable def ec75964_1196_1_182 :
    Nat :=
  Nat.mul (nat_lit 594) ec75964_1196_1_166

@[reducible] noncomputable def ec75964_1196_1_183 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_53

@[reducible] noncomputable def ec75964_1196_1_184 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_171 q p)

@[reducible] noncomputable def ec75964_1196_1_185 :
    Nat :=
  ec75964_1196_1_9 ec75964_1196_1_167

@[reducible] noncomputable def ec75964_1196_1_186 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_79

@[reducible] noncomputable def ec75964_1196_1_187 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec75964_1196_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec75964_1196_1_7 ec75964_1196_1_112 ec75964_1196_1_78

@[reducible] noncomputable def ec75964_1196_1_188 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_63

@[reducible] noncomputable def ec75964_1196_1_190 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_79

@[reducible] noncomputable def ec75964_1196_1_191 :
    Nat :=
  Nat.mul (nat_lit 594) ec75964_1196_1_177

@[reducible] noncomputable def ec75964_1196_1_192 :
    Nat :=
  Nat.mul (nat_lit 1) ec75964_1196_1_178

@[reducible] noncomputable def ec75964_1196_1_193 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_63

@[reducible] noncomputable def ec75964_1196_1_194 :
    Nat :=
  ec75964_1196_1_15 ec75964_1196_1_174

@[reducible] noncomputable def ec75964_1196_1_196 :
    Nat :=
  ec75964_1196_1_15 ec75964_1196_1_175

@[reducible] noncomputable def ec75964_1196_1_197 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_75

@[reducible] noncomputable def ec75964_1196_1_198 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_91

@[reducible] noncomputable def ec75964_1196_1_199 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_75

@[reducible] noncomputable def ec75964_1196_1_200 :
    Nat :=
  Nat.add ec75964_1196_1_136 ec75964_1196_1_94

@[reducible] noncomputable def ec75964_1196_1_201 :
    Nat :=
  Nat.add ec75964_1196_1_142 ec75964_1196_1_93

@[reducible] noncomputable def ec75964_1196_1_202 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_91

@[reducible] noncomputable def ec75964_1196_1_204 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_106

@[reducible] noncomputable def ec75964_1196_1_205 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_106

@[reducible] noncomputable def ec75964_1196_1_206 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_92

@[reducible] noncomputable def ec75964_1196_1_207 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_92

@[reducible] noncomputable def ec75964_1196_1_208 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) (nat_lit 1) (ec75964_1196_1_184 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14992))

@[reducible] noncomputable def ec75964_1196_1_209 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_51 (ec75964_1196_1_171 q p) f

@[reducible] noncomputable def ec75964_1196_1_210 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_0 (ec75964_1196_1_150 q p) ec75964_1196_1_80

@[reducible] noncomputable def ec75964_1196_1_211 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_111

@[reducible] noncomputable def ec75964_1196_1_212 :
    Nat :=
  Nat.add ec75964_1196_1_114 ec75964_1196_1_130

@[reducible] noncomputable def ec75964_1196_1_213 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_111

@[reducible] noncomputable def ec75964_1196_1_214 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_105

@[reducible] noncomputable def ec75964_1196_1_215 :
    Nat :=
  Nat.add ec75964_1196_1_120 ec75964_1196_1_124

@[reducible] noncomputable def ec75964_1196_1_216 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_1196_1_26 ec75964_1196_1_187

@[reducible] noncomputable def ec75964_1196_1_218 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1196_1_209 q p f)

@[reducible] noncomputable def ec75964_1196_1_221 :
    Nat :=
  Nat.mul (nat_lit 1) ec75964_1196_1_211

@[reducible] noncomputable def ec75964_1196_1_222 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_118

@[reducible] noncomputable def ec75964_1196_1_223 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_118

@[reducible] noncomputable def ec75964_1196_1_224 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_110

@[reducible] noncomputable def ec75964_1196_1_225 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_110

@[reducible] noncomputable def ec75964_1196_1_226 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_122

@[reducible] noncomputable def ec75964_1196_1_227 :
    Nat :=
  Nat.mul (nat_lit 4) ec75964_1196_1_225

@[reducible] noncomputable def ec75964_1196_1_228 :
    Nat :=
  Nat.mul (nat_lit 256) ec75964_1196_1_222

@[reducible] noncomputable def ec75964_1196_1_229 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_122

@[reducible] noncomputable def ec75964_1196_1_230 :
    Nat :=
  ec75964_1196_1_143 ec75964_1196_1_127

@[reducible] noncomputable def ec75964_1196_1_232 :
    Nat :=
  ec75964_1196_1_144 ec75964_1196_1_127

@[reducible] noncomputable def ec75964_1196_1_233 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_125

@[reducible] noncomputable def ec75964_1196_1_234 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_132 q p) (ec75964_1196_1_145 q p)

@[reducible] noncomputable def ec75964_1196_1_235 :
    Nat :=
  Nat.mul (nat_lit 4) ec75964_1196_1_226

@[reducible] noncomputable def ec75964_1196_1_236 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_125

@[reducible] noncomputable def ec75964_1196_1_237 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) ec75964_1196_1_13) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) ec75964_1196_1_13 (ec75964_1196_1_171 q p) (ec75964_1196_1_73 q p)

@[reducible] noncomputable def ec75964_1196_1_238 :
    Nat :=
  ec75964_1196_1_151 ec75964_1196_1_141

@[reducible] noncomputable def ec75964_1196_1_239 :
    Nat :=
  ec75964_1196_1_152 ec75964_1196_1_141

@[reducible] noncomputable def ec75964_1196_1_240 :
    Nat :=
  Nat.mul (nat_lit 256) ec75964_1196_1_233

@[reducible] noncomputable def ec75964_1196_1_241 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_1196_1_150 q p) ec75964_1196_1_140

@[reducible] noncomputable def ec75964_1196_1_242 :
    Nat :=
  Nat.mul (nat_lit 4) ec75964_1196_1_236

@[reducible] noncomputable def ec75964_1196_1_243 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_5) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_5 ec75964_1196_1_41 (ec75964_1196_1_208 q p)

@[reducible] noncomputable def ec75964_1196_1_244 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HSub.hSub Real Real Real (@instHSub Real Real.instSub) (ec75964_1196_1_129 q p) (ec75964_1196_1_137 q p)

@[reducible] noncomputable def ec75964_1196_1_245 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec75964_1196_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec75964_1196_1_10 ec75964_1196_1_195 ec75964_1196_1_76

@[reducible] noncomputable def ec75964_1196_1_248 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec75964_1196_1_31 (ec75964_1196_1_237 q p)

@[reducible] noncomputable def ec75964_1196_1_251 :
    Nat :=
  Nat.add ec75964_1196_1_215 ec75964_1196_1_104

@[reducible] noncomputable def ec75964_1196_1_252 :
    Nat :=
  Nat.add ec75964_1196_1_212 ec75964_1196_1_100

@[reducible] noncomputable def ec75964_1196_1_253 :
    Nat :=
  Nat.add ec75964_1196_1_148 ec75964_1196_1_165

@[reducible] noncomputable def ec75964_1196_1_255 :
    Nat :=
  Nat.add ec75964_1196_1_156 ec75964_1196_1_168

@[reducible] noncomputable def ec75964_1196_1_258 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec75964_1196_1_29 ec75964_1196_1_245

@[reducible] noncomputable def ec75964_1196_1_259 :
    Nat :=
  ec75964_1196_1_15 ec75964_1196_1_251

@[reducible] noncomputable def ec75964_1196_1_260 :
    Nat :=
  Nat.add ec75964_1196_1_135 ec75964_1196_1_200

@[reducible] noncomputable def ec75964_1196_1_261 :
    Nat :=
  Nat.add ec75964_1196_1_153 ec75964_1196_1_178

@[reducible] noncomputable def ec75964_1196_1_262 :
    Nat :=
  ec75964_1196_1_16 ec75964_1196_1_255

@[reducible] noncomputable def ec75964_1196_1_263 :
    Nat :=
  Nat.add ec75964_1196_1_162 ec75964_1196_1_183

@[reducible] noncomputable def ec75964_1196_1_264 :
    Nat :=
  ec75964_1196_1_17 ec75964_1196_1_261

@[reducible] noncomputable def ec75964_1196_1_265 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_25) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_25 ec75964_1196_1_55 (ec75964_1196_1_243 q p)

@[reducible] noncomputable def ec75964_1196_1_266 :
    Nat :=
  ec75964_1196_1_14 ec75964_1196_1_263

@[reducible] noncomputable def ec75964_1196_1_267 :
    Nat :=
  Nat.add ec75964_1196_1_169 ec75964_1196_1_192

@[reducible] noncomputable def ec75964_1196_1_268 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_27 ec75964_1196_1_126 (ec75964_1196_1_210 q p)

@[reducible] noncomputable def ec75964_1196_1_269 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec75964_1196_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec75964_1196_1_1 (ec75964_1196_1_244 q p) (ec75964_1196_1_98 q p)

@[reducible] noncomputable def ec75964_1196_1_270 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec75964_1196_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec75964_1196_1_4 (ec75964_1196_1_244 q p) (ec75964_1196_1_99 q p)

@[reducible] noncomputable def ec75964_1196_1_271 :
    Nat :=
  Nat.add ec75964_1196_1_186 ec75964_1196_1_198

@[reducible] noncomputable def ec75964_1196_1_272 :
    Nat :=
  Nat.add ec75964_1196_1_194 ec75964_1196_1_201

@[reducible] noncomputable def ec75964_1196_1_273 :
    Nat :=
  Nat.add ec75964_1196_1_232 ec75964_1196_1_163

@[reducible] noncomputable def ec75964_1196_1_274 :
    Nat :=
  Nat.add ec75964_1196_1_177 ec75964_1196_1_213

@[reducible] noncomputable def ec75964_1196_1_275 :
    Nat :=
  Nat.add ec75964_1196_1_190 ec75964_1196_1_204

@[reducible] noncomputable def ec75964_1196_1_276 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_52) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_52 (ec75964_1196_1_2 f) (ec75964_1196_1_265 q p)

@[reducible] noncomputable def ec75964_1196_1_277 :
    Nat :=
  Nat.add ec75964_1196_1_166 ec75964_1196_1_229

@[reducible] noncomputable def ec75964_1196_1_278 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec75964_1196_1_30) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec75964_1196_1_30 f (ec75964_1196_1_269 q p)

@[reducible] noncomputable def ec75964_1196_1_279 :
    Nat :=
  ec75964_1196_1_9 ec75964_1196_1_275

@[reducible] noncomputable def ec75964_1196_1_280 :
    Nat :=
  ec75964_1196_1_9 ec75964_1196_1_274

@[reducible] noncomputable def ec75964_1196_1_281 :
    Nat :=
  ec75964_1196_1_9 ec75964_1196_1_273

@[reducible] noncomputable def ec75964_1196_1_282 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec75964_1196_1_24) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec75964_1196_1_24 f (ec75964_1196_1_270 q p)

@[reducible] noncomputable def ec75964_1196_1_283 :
    Nat :=
  Nat.add ec75964_1196_1_227 ec75964_1196_1_180

@[reducible] noncomputable def ec75964_1196_1_284 :
    Nat :=
  Nat.add ec75964_1196_1_199 ec75964_1196_1_214

@[reducible] noncomputable def ec75964_1196_1_285 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 767)) ec75964_1196_1_277

@[reducible] noncomputable def ec75964_1196_1_286 :
    Nat :=
  Nat.add ec75964_1196_1_197 ec75964_1196_1_224

@[reducible] noncomputable def ec75964_1196_1_287 :
    Nat :=
  Nat.add ec75964_1196_1_191 ec75964_1196_1_228

@[reducible] noncomputable def ec75964_1196_1_288 :
    Nat :=
  ec75964_1196_1_14 ec75964_1196_1_284

@[reducible] noncomputable def ec75964_1196_1_289 :
    Nat :=
  ec75964_1196_1_14 ec75964_1196_1_283

@[reducible] noncomputable def ec75964_1196_1_290 :
    Nat :=
  Nat.add ec75964_1196_1_182 ec75964_1196_1_240

@[reducible] noncomputable def ec75964_1196_1_291 :
    Nat :=
  ec75964_1196_1_14 ec75964_1196_1_286

@[reducible] noncomputable def ec75964_1196_1_292 :
    Nat :=
  Nat.add ec75964_1196_1_188 ec75964_1196_1_239

@[reducible] noncomputable def ec75964_1196_1_293 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec75964_1196_1_290

@[reducible] noncomputable def ec75964_1196_1_294 :
    Nat :=
  Nat.add ec75964_1196_1_235 ec75964_1196_1_206

@[reducible] noncomputable def ec75964_1196_1_295 :
    Nat :=
  Nat.add ec75964_1196_1_221 ec75964_1196_1_223

@[reducible] noncomputable def ec75964_1196_1_296 :
    Nat :=
  ec75964_1196_1_8 ec75964_1196_1_292

@[reducible] noncomputable def ec75964_1196_1_297 :
    Nat :=
  Nat.add ec75964_1196_1_242 ec75964_1196_1_207

@[reducible] noncomputable def ec75964_1196_1_298 :
    Nat :=
  Nat.add ec75964_1196_1_179 ec75964_1196_1_252

@[reducible] noncomputable def ec75964_1196_1_299 :
    Nat :=
  ec75964_1196_1_8 ec75964_1196_1_297

@[reducible] noncomputable def ec75964_1196_1_300 :
    Nat :=
  Nat.add ec75964_1196_1_238 ec75964_1196_1_224

@[reducible] noncomputable def ec75964_1196_1_301 :
    Nat :=
  Nat.add ec75964_1196_1_173 ec75964_1196_1_262

@[reducible] noncomputable def ec75964_1196_1_302 :
    Nat :=
  Nat.add ec75964_1196_1_176 ec75964_1196_1_260

@[reducible] noncomputable def ec75964_1196_1_303 :
    Nat :=
  ec75964_1196_1_8 ec75964_1196_1_300

@[reducible] noncomputable def ec75964_1196_1_304 :
    Nat :=
  Nat.add ec75964_1196_1_196 ec75964_1196_1_259

@[reducible] noncomputable def ec75964_1196_1_305 :
    Nat :=
  Nat.add ec75964_1196_1_271 ec75964_1196_1_146

@[reducible] noncomputable def ec75964_1196_1_306 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_53) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_53 (ec75964_1196_1_133 q p) (ec75964_1196_1_268 q p)

@[reducible] noncomputable def ec75964_1196_1_307 :
    Nat :=
  ec75964_1196_1_9 ec75964_1196_1_305

@[reducible] noncomputable def ec75964_1196_1_308 :
    Nat :=
  Nat.add ec75964_1196_1_253 ec75964_1196_1_230

@[reducible] noncomputable def ec75964_1196_1_309 :
    Nat :=
  ec75964_1196_1_9 ec75964_1196_1_308

@[reducible] noncomputable def ec75964_1196_1_310 :
    Nat :=
  Nat.add ec75964_1196_1_205 ec75964_1196_1_267

@[reducible] noncomputable def ec75964_1196_1_311 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec75964_1196_1_46) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec75964_1196_1_46 (ec75964_1196_1_132 q p) (ec75964_1196_1_282 q p f)

@[reducible] noncomputable def ec75964_1196_1_312 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec75964_1196_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec75964_1196_1_47 (ec75964_1196_1_132 q p) (ec75964_1196_1_278 q p f)

@[reducible] noncomputable def ec75964_1196_1_313 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_61) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_61 ec75964_1196_1_126 (ec75964_1196_1_276 q p f)

@[reducible] noncomputable def ec75964_1196_1_314 :
    Nat :=
  ec75964_1196_1_9 ec75964_1196_1_310

@[reducible] noncomputable def ec75964_1196_1_315 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_63) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_63 ec75964_1196_1_21 (ec75964_1196_1_306 q p)

@[reducible] noncomputable def ec75964_1196_1_317 :
    Nat :=
  Nat.add ec75964_1196_1_294 ec75964_1196_1_193

@[reducible] noncomputable def ec75964_1196_1_318 :
    Nat :=
  Nat.add ec75964_1196_1_295 ec75964_1196_1_202

@[reducible] noncomputable def ec75964_1196_1_319 :
    Nat :=
  ec75964_1196_1_8 ec75964_1196_1_317

@[reducible] noncomputable def ec75964_1196_1_320 :
    Nat :=
  ec75964_1196_1_9 ec75964_1196_1_318

@[reducible] noncomputable def ec75964_1196_1_321 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_79 (ec75964_1196_1_56 q p) (ec75964_1196_1_313 q p f)

@[reducible] noncomputable def ec75964_1196_1_322 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_75) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_75 (ec75964_1196_1_56 q p) (ec75964_1196_1_315 q p)

@[reducible] noncomputable def ec75964_1196_1_323 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec75964_1196_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24) ec75964_1196_1_60 (ec75964_1196_1_137 q p) (ec75964_1196_1_311 q p f)

@[reducible] noncomputable def ec75964_1196_1_324 :
    Nat :=
  Nat.add ec75964_1196_1_314 ec75964_1196_1_170

@[reducible] noncomputable def ec75964_1196_1_325 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec75964_1196_1_71) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec75964_1196_1_71 (ec75964_1196_1_137 q p) (ec75964_1196_1_312 q p f)

@[reducible] noncomputable def ec75964_1196_1_326 :
    Nat :=
  Nat.add ec75964_1196_1_264 ec75964_1196_1_279

@[reducible] noncomputable def ec75964_1196_1_327 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_91) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_91 ec75964_1196_1_20 (ec75964_1196_1_321 q p f)

@[reducible] noncomputable def ec75964_1196_1_328 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_92 ec75964_1196_1_18 (ec75964_1196_1_322 q p)

@[reducible] noncomputable def ec75964_1196_1_330 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec75964_1196_1_74 (ec75964_1196_1_323 q p f)

@[reducible] noncomputable def ec75964_1196_1_333 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec75964_1196_1_77 (ec75964_1196_1_325 q p f)

@[reducible] noncomputable def ec75964_1196_1_347 :
    Nat :=
  Nat.add ec75964_1196_1_280 ec75964_1196_1_287

@[reducible] noncomputable def ec75964_1196_1_348 :
    Nat :=
  Nat.add ec75964_1196_1_288 ec75964_1196_1_289

@[reducible] noncomputable def ec75964_1196_1_350 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_106) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_106 (ec75964_1196_1_81 q p) (ec75964_1196_1_327 q p f)

@[reducible] noncomputable def ec75964_1196_1_351 :
    Nat :=
  Nat.add ec75964_1196_1_185 ec75964_1196_1_326

@[reducible] noncomputable def ec75964_1196_1_352 :
    Nat :=
  Nat.add ec75964_1196_1_303 ec75964_1196_1_291

@[reducible] noncomputable def ec75964_1196_1_353 :
    Nat :=
  Nat.add ec75964_1196_1_293 ec75964_1196_1_301

@[reducible] noncomputable def ec75964_1196_1_354 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_105) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_105 (ec75964_1196_1_81 q p) (ec75964_1196_1_328 q p)

@[reducible] noncomputable def ec75964_1196_1_355 :
    Nat :=
  Nat.add ec75964_1196_1_281 ec75964_1196_1_309

@[reducible] noncomputable def ec75964_1196_1_356 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_111) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_111 ec75964_1196_1_22 (ec75964_1196_1_350 q p f)

@[reducible] noncomputable def ec75964_1196_1_357 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_110) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_110 (ec75964_1196_1_23 q p) (ec75964_1196_1_354 q p)

@[reducible] noncomputable def ec75964_1196_1_358 :
    Nat :=
  Nat.add ec75964_1196_1_296 ec75964_1196_1_319

@[reducible] noncomputable def ec75964_1196_1_359 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_118) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_118 ec75964_1196_1_19 (ec75964_1196_1_356 q p f)

@[reducible] noncomputable def ec75964_1196_1_360 :
    Nat :=
  Nat.add ec75964_1196_1_266 ec75964_1196_1_348

@[reducible] noncomputable def ec75964_1196_1_361 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_122) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_122 ec75964_1196_1_22 (ec75964_1196_1_357 q p)

@[reducible] noncomputable def ec75964_1196_1_362 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_125) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_125 ec75964_1196_1_19 (ec75964_1196_1_361 q p)

@[reducible] noncomputable def ec75964_1196_1_363 :
    Nat :=
  Nat.add ec75964_1196_1_299 ec75964_1196_1_352

@[reducible] noncomputable def ec75964_1196_1_364 :
    Nat :=
  Nat.add ec75964_1196_1_307 ec75964_1196_1_355

@[reducible] noncomputable def ec75964_1196_1_365 :
    Nat :=
  Nat.add ec75964_1196_1_320 ec75964_1196_1_347

@[reducible] noncomputable def ec75964_1196_1_366 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14992) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14992) ec75964_1196_1_127) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14992) ec75964_1196_1_127 (ec75964_1196_1_218 q p f) (ec75964_1196_1_359 q p f)

@[reducible] noncomputable def ec75964_1196_1_367 :
    Nat :=
  Nat.add ec75964_1196_1_285 ec75964_1196_1_358

@[reducible] noncomputable def ec75964_1196_1_368 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14992) ec75964_1196_1_139 (ec75964_1196_1_366 q p f)

@[reducible] noncomputable def ec75964_1196_1_381 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30640) ec75964_1196_1_141) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30640) ec75964_1196_1_141 ec75964_1196_1_203 (ec75964_1196_1_362 q p)

@[reducible] noncomputable def ec75964_1196_1_382 :
    Nat :=
  Nat.add ec75964_1196_1_324 ec75964_1196_1_351

@[reducible] noncomputable def ec75964_1196_1_383 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 30640) ec75964_1196_1_147 (ec75964_1196_1_381 q p)

@[reducible] noncomputable def ec75964_1196_1_394 :
    Nat :=
  Nat.add ec75964_1196_1_353 ec75964_1196_1_360

@[reducible] noncomputable def ec75964_1196_1_398 :
    Nat :=
  Nat.add ec75964_1196_1_367 ec75964_1196_1_363

@[reducible] noncomputable def ec75964_1196_1_399 :
    Nat :=
  Nat.add ec75964_1196_1_365 ec75964_1196_1_364

@[reducible] noncomputable def ec75964_1196_1_502 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_73 q p

@[reducible] noncomputable def ec75964_1196_1_503 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec75964_1196_1_1) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_269 q p

@[reducible] noncomputable def ec75964_1196_1_504 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_36 q p

@[reducible] noncomputable def ec75964_1196_1_505 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_132 q p

@[reducible] noncomputable def ec75964_1196_1_507 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_145 q p

@[reducible] noncomputable def ec75964_1196_1_509 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) ec75964_1196_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_270 q p

@[reducible] noncomputable def ec75964_1196_1_510 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_99 q p

@[reducible] noncomputable def ec75964_1196_1_511 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_171 q p

@[reducible] noncomputable def ec75964_1196_1_513 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_98 q p

@[reducible] noncomputable def ec75964_1196_1_514 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_244 q p

@[reducible] noncomputable def ec75964_1196_1_515 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_137 q p

@[reducible] noncomputable def ec75964_1196_1_517 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_234 q p

@[reducible] noncomputable def ec75964_1196_1_518 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1196_1_248 q p

@[reducible] noncomputable def ec75964_1196_1_522 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_218 q p f

@[reducible] noncomputable def ec75964_1196_1_524 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_209 q p f

@[reducible] noncomputable def ec75964_1196_1_536 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_333 q p f

@[reducible] noncomputable def ec75964_1196_1_537 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (f : Real) ↦ ec75964_1196_1_330 q p f

@[reducible] noncomputable def ec75964_1438_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_7 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec75964_1438_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_10 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec75964_1438_1_20 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_7 q p)

@[reducible] noncomputable def ec75964_1438_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec75964_1438_1_8

@[reducible] noncomputable def ec75964_1438_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_2

@[reducible] noncomputable def ec75964_1438_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec75964_1438_1_1

@[reducible] noncomputable def ec75964_1438_1_25 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_24

@[reducible] noncomputable def ec75964_1438_1_26 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_24

@[reducible] noncomputable def ec75964_1438_1_28 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_9 (ec75964_1438_1_10 q p)

@[reducible] noncomputable def ec75964_1438_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_22

@[reducible] noncomputable def ec75964_1438_1_31 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_22

@[reducible] noncomputable def ec75964_1438_1_33 :
    Nat :=
  ec75964_1438_1_31 (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_34 :
    Nat :=
  ec75964_1438_1_25 (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_36 :
    Nat :=
  ec75964_1438_1_29 (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_37 :
    Nat :=
  ec75964_1438_1_26 (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_23

@[reducible] noncomputable def ec75964_1438_1_39 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_28 q p)

@[reducible] noncomputable def ec75964_1438_1_41 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_1438_1_33

@[reducible] noncomputable def ec75964_1438_1_42 :
    Nat :=
  Nat.mul (nat_lit 10000) ec75964_1438_1_36

@[reducible] noncomputable def ec75964_1438_1_43 :
    Nat :=
  Nat.mul (nat_lit 2) ec75964_1438_1_37

@[reducible] noncomputable def ec75964_1438_1_44 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) (nat_lit 1) ec75964_1438_1_14 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32432))

@[reducible] noncomputable def ec75964_1438_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_38

@[reducible] noncomputable def ec75964_1438_1_46 :
    Nat :=
  ec75964_1438_1_25 ec75964_1438_1_1

@[reducible] noncomputable def ec75964_1438_1_47 :
    Nat :=
  ec75964_1438_1_31 ec75964_1438_1_8

@[reducible] noncomputable def ec75964_1438_1_48 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_1438_1_34

@[reducible] noncomputable def ec75964_1438_1_49 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) (nat_lit 1) ec75964_1438_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004))

@[reducible] noncomputable def ec75964_1438_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_45

@[reducible] noncomputable def ec75964_1438_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec75964_1438_1_30 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec75964_1438_1_52 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec75964_1438_1_48

@[reducible] noncomputable def ec75964_1438_1_54 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec75964_1438_1_41

@[reducible] noncomputable def ec75964_1438_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_50

@[reducible] noncomputable def ec75964_1438_1_57 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_53 (ec75964_1438_1_7 q p)

@[reducible] noncomputable def ec75964_1438_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_55

@[reducible] noncomputable def ec75964_1438_1_59 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec75964_1438_1_21 (ec75964_1438_1_10 q p)

@[reducible] noncomputable def ec75964_1438_1_60 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_58

@[reducible] noncomputable def ec75964_1438_1_61 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_9 (ec75964_1438_1_59 q p)

@[reducible] noncomputable def ec75964_1438_1_62 :
    Nat :=
  Nat.add ec75964_1438_1_42 ec75964_1438_1_47

@[reducible] noncomputable def ec75964_1438_1_63 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_60

@[reducible] noncomputable def ec75964_1438_1_65 :
    Nat :=
  Nat.add ec75964_1438_1_43 ec75964_1438_1_46

@[reducible] noncomputable def ec75964_1438_1_67 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_61 q p)

@[reducible] noncomputable def ec75964_1438_1_68 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_2 ec75964_1438_1_30 ec75964_1438_1_44

@[reducible] noncomputable def ec75964_1438_1_69 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_57 q p ec75964_1438_1_19

@[reducible] noncomputable def ec75964_1438_1_70 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_57 q p ec75964_1438_1_21

@[reducible] noncomputable def ec75964_1438_1_72 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_63

@[reducible] noncomputable def ec75964_1438_1_73 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_35 ec75964_1438_1_40 (ec75964_1438_1_28 q p)

@[reducible] noncomputable def ec75964_1438_1_74 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_69 q p)

@[reducible] noncomputable def ec75964_1438_1_77 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_70 q p)

@[reducible] noncomputable def ec75964_1438_1_79 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_73 q p)

@[reducible] noncomputable def ec75964_1438_1_80 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_6 (ec75964_1438_1_69 q p)

@[reducible] noncomputable def ec75964_1438_1_81 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_6 (ec75964_1438_1_70 q p)

@[reducible] noncomputable def ec75964_1438_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_72

@[reducible] noncomputable def ec75964_1438_1_83 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_80 q p)

@[reducible] noncomputable def ec75964_1438_1_84 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_81 q p)

@[reducible] noncomputable def ec75964_1438_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_82

@[reducible] noncomputable def ec75964_1438_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_85

@[reducible] noncomputable def ec75964_1438_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_86

@[reducible] noncomputable def ec75964_1438_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_88

@[reducible] noncomputable def ec75964_1438_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_23 ec75964_1438_1_11 ec75964_1438_1_68

@[reducible] noncomputable def ec75964_1438_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_89

@[reducible] noncomputable def ec75964_1438_1_93 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_35 (ec75964_1438_1_16 h) (ec75964_1438_1_80 q p)

@[reducible] noncomputable def ec75964_1438_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec75964_1438_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec75964_1438_1_1 ec75964_1438_1_66 ec75964_1438_1_51

@[reducible] noncomputable def ec75964_1438_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_92

@[reducible] noncomputable def ec75964_1438_1_96 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_1438_1_93 q p h)

@[reducible] noncomputable def ec75964_1438_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_95

@[reducible] noncomputable def ec75964_1438_1_99 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_1438_1_98

@[reducible] noncomputable def ec75964_1438_1_101 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_1438_1_98

@[reducible] noncomputable def ec75964_1438_1_102 :
    Nat :=
  ec75964_1438_1_101 (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_103 :
    Nat :=
  ec75964_1438_1_99 (nat_lit 1)

@[reducible] noncomputable def ec75964_1438_1_104 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_2

@[reducible] noncomputable def ec75964_1438_1_105 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_2

@[reducible] noncomputable def ec75964_1438_1_108 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_1438_1_24 ec75964_1438_1_94

@[reducible] noncomputable def ec75964_1438_1_110 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_23

@[reducible] noncomputable def ec75964_1438_1_111 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_1438_1_104

@[reducible] noncomputable def ec75964_1438_1_112 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_23

@[reducible] noncomputable def ec75964_1438_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_38) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_38 ec75964_1438_1_12 ec75964_1438_1_90

@[reducible] noncomputable def ec75964_1438_1_114 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_38

@[reducible] noncomputable def ec75964_1438_1_115 :
    Nat :=
  Nat.mul (nat_lit 4) ec75964_1438_1_112

@[reducible] noncomputable def ec75964_1438_1_116 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_38

@[reducible] noncomputable def ec75964_1438_1_117 :
    Nat :=
  Nat.mul (nat_lit 2) ec75964_1438_1_110

@[reducible] noncomputable def ec75964_1438_1_118 :
    Nat :=
  ec75964_1438_1_4 ec75964_1438_1_111

@[reducible] noncomputable def ec75964_1438_1_119 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_45

@[reducible] noncomputable def ec75964_1438_1_120 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_45

@[reducible] noncomputable def ec75964_1438_1_121 :
    Nat :=
  Nat.mul (nat_lit 594) ec75964_1438_1_119

@[reducible] noncomputable def ec75964_1438_1_122 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_50

@[reducible] noncomputable def ec75964_1438_1_123 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_50

@[reducible] noncomputable def ec75964_1438_1_124 :
    Nat :=
  Nat.mul (nat_lit 256) ec75964_1438_1_123

@[reducible] noncomputable def ec75964_1438_1_125 :
    Nat :=
  Nat.mul (nat_lit 4) ec75964_1438_1_122

@[reducible] noncomputable def ec75964_1438_1_126 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_55

@[reducible] noncomputable def ec75964_1438_1_127 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_55

@[reducible] noncomputable def ec75964_1438_1_128 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) ec75964_1438_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) ec75964_1438_1_8 ec75964_1438_1_97 ec75964_1438_1_49

@[reducible] noncomputable def ec75964_1438_1_129 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_58

@[reducible] noncomputable def ec75964_1438_1_130 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_58

@[reducible] noncomputable def ec75964_1438_1_131 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_60

@[reducible] noncomputable def ec75964_1438_1_132 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_60

@[reducible] noncomputable def ec75964_1438_1_133 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_63

@[reducible] noncomputable def ec75964_1438_1_134 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_63

@[reducible] noncomputable def ec75964_1438_1_138 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec75964_1438_1_22 ec75964_1438_1_128

@[reducible] noncomputable def ec75964_1438_1_139 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_72

@[reducible] noncomputable def ec75964_1438_1_140 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_72

@[reducible] noncomputable def ec75964_1438_1_141 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_82

@[reducible] noncomputable def ec75964_1438_1_142 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_82

@[reducible] noncomputable def ec75964_1438_1_143 :
    Nat :=
  Nat.mul (nat_lit 8) ec75964_1438_1_141

@[reducible] noncomputable def ec75964_1438_1_144 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_85

@[reducible] noncomputable def ec75964_1438_1_145 :
    Nat :=
  Nat.mul (nat_lit 4) ec75964_1438_1_142

@[reducible] noncomputable def ec75964_1438_1_146 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_85

@[reducible] noncomputable def ec75964_1438_1_147 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_86

@[reducible] noncomputable def ec75964_1438_1_148 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_86

@[reducible] noncomputable def ec75964_1438_1_149 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_88

@[reducible] noncomputable def ec75964_1438_1_150 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_88

@[reducible] noncomputable def ec75964_1438_1_151 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_89

@[reducible] noncomputable def ec75964_1438_1_152 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_89

@[reducible] noncomputable def ec75964_1438_1_153 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_92

@[reducible] noncomputable def ec75964_1438_1_154 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_92

@[reducible] noncomputable def ec75964_1438_1_155 :
    Nat :=
  ec75964_1438_1_99 ec75964_1438_1_95

@[reducible] noncomputable def ec75964_1438_1_156 :
    Nat :=
  ec75964_1438_1_101 ec75964_1438_1_95

@[reducible] noncomputable def ec75964_1438_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_45 ec75964_1438_1_71 ec75964_1438_1_113

@[reducible] noncomputable def ec75964_1438_1_158 :
    Nat :=
  Nat.add ec75964_1438_1_102 ec75964_1438_1_117

@[reducible] noncomputable def ec75964_1438_1_159 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_158

@[reducible] noncomputable def ec75964_1438_1_160 :
    Nat :=
  Nat.add ec75964_1438_1_105 ec75964_1438_1_120

@[reducible] noncomputable def ec75964_1438_1_161 :
    Nat :=
  Nat.add ec75964_1438_1_119 ec75964_1438_1_110

@[reducible] noncomputable def ec75964_1438_1_162 :
    Nat :=
  Nat.add ec75964_1438_1_115 ec75964_1438_1_116

@[reducible] noncomputable def ec75964_1438_1_163 :
    Nat :=
  ec75964_1438_1_4 ec75964_1438_1_160

@[reducible] noncomputable def ec75964_1438_1_164 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_50 ec75964_1438_1_15 ec75964_1438_1_157

@[reducible] noncomputable def ec75964_1438_1_165 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639)) ec75964_1438_1_161

@[reducible] noncomputable def ec75964_1438_1_166 :
    Nat :=
  Nat.add ec75964_1438_1_125 ec75964_1438_1_114

@[reducible] noncomputable def ec75964_1438_1_167 :
    Nat :=
  ec75964_1438_1_5 ec75964_1438_1_166

@[reducible] noncomputable def ec75964_1438_1_168 :
    Nat :=
  Nat.add ec75964_1438_1_121 ec75964_1438_1_124

@[reducible] noncomputable def ec75964_1438_1_169 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec75964_1438_1_168

@[reducible] noncomputable def ec75964_1438_1_170 :
    Nat :=
  Nat.add ec75964_1438_1_130 ec75964_1438_1_126

@[reducible] noncomputable def ec75964_1438_1_171 :
    Nat :=
  Nat.add ec75964_1438_1_127 ec75964_1438_1_131

@[reducible] noncomputable def ec75964_1438_1_172 :
    Nat :=
  Nat.add ec75964_1438_1_150 ec75964_1438_1_103

@[reducible] noncomputable def ec75964_1438_1_173 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_170

@[reducible] noncomputable def ec75964_1438_1_174 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_171

@[reducible] noncomputable def ec75964_1438_1_175 :
    Nat :=
  Nat.add ec75964_1438_1_129 ec75964_1438_1_145

@[reducible] noncomputable def ec75964_1438_1_176 :
    Nat :=
  Nat.add ec75964_1438_1_133 ec75964_1438_1_139

@[reducible] noncomputable def ec75964_1438_1_178 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_175

@[reducible] noncomputable def ec75964_1438_1_179 :
    Nat :=
  Nat.add ec75964_1438_1_140 ec75964_1438_1_144

@[reducible] noncomputable def ec75964_1438_1_180 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_179

@[reducible] noncomputable def ec75964_1438_1_181 :
    Nat :=
  Nat.add ec75964_1438_1_134 ec75964_1438_1_152

@[reducible] noncomputable def ec75964_1438_1_182 :
    Nat :=
  Nat.add ec75964_1438_1_143 ec75964_1438_1_146

@[reducible] noncomputable def ec75964_1438_1_183 :
    Nat :=
  Nat.add ec75964_1438_1_147 ec75964_1438_1_142

@[reducible] noncomputable def ec75964_1438_1_184 :
    Nat :=
  Nat.add ec75964_1438_1_149 ec75964_1438_1_142

@[reducible] noncomputable def ec75964_1438_1_185 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_181

@[reducible] noncomputable def ec75964_1438_1_186 :
    Nat :=
  ec75964_1438_1_5 ec75964_1438_1_183

@[reducible] noncomputable def ec75964_1438_1_187 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_182

@[reducible] noncomputable def ec75964_1438_1_188 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_184

@[reducible] noncomputable def ec75964_1438_1_189 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_55) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_55 (ec75964_1438_1_84 q p) ec75964_1438_1_164

@[reducible] noncomputable def ec75964_1438_1_190 :
    Nat :=
  Nat.add ec75964_1438_1_156 ec75964_1438_1_148

@[reducible] noncomputable def ec75964_1438_1_191 :
    Nat :=
  Nat.add ec75964_1438_1_151 ec75964_1438_1_153

@[reducible] noncomputable def ec75964_1438_1_192 :
    Nat :=
  ec75964_1438_1_5 ec75964_1438_1_190

@[reducible] noncomputable def ec75964_1438_1_193 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_191

@[reducible] noncomputable def ec75964_1438_1_194 :
    Nat :=
  Nat.add ec75964_1438_1_162 ec75964_1438_1_155

@[reducible] noncomputable def ec75964_1438_1_196 :
    Nat :=
  ec75964_1438_1_5 ec75964_1438_1_194

@[reducible] noncomputable def ec75964_1438_1_197 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_58) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_58 (ec75964_1438_1_77 q p) (ec75964_1438_1_189 q p)

@[reducible] noncomputable def ec75964_1438_1_198 :
    Nat :=
  Nat.add ec75964_1438_1_132 ec75964_1438_1_176

@[reducible] noncomputable def ec75964_1438_1_199 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_198

@[reducible] noncomputable def ec75964_1438_1_200 :
    Nat :=
  Nat.add ec75964_1438_1_188 ec75964_1438_1_118

@[reducible] noncomputable def ec75964_1438_1_201 :
    Nat :=
  Nat.add ec75964_1438_1_154 ec75964_1438_1_172

@[reducible] noncomputable def ec75964_1438_1_202 :
    Nat :=
  ec75964_1438_1_0 ec75964_1438_1_201

@[reducible] noncomputable def ec75964_1438_1_203 :
    Nat :=
  Nat.add ec75964_1438_1_167 ec75964_1438_1_169

@[reducible] noncomputable def ec75964_1438_1_204 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_60) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_60 (ec75964_1438_1_96 q p h) (ec75964_1438_1_197 q p)

@[reducible] noncomputable def ec75964_1438_1_205 :
    Nat :=
  Nat.add ec75964_1438_1_173 ec75964_1438_1_178

@[reducible] noncomputable def ec75964_1438_1_206 :
    Nat :=
  Nat.add ec75964_1438_1_163 ec75964_1438_1_193

@[reducible] noncomputable def ec75964_1438_1_207 :
    Nat :=
  Nat.add ec75964_1438_1_185 ec75964_1438_1_174

@[reducible] noncomputable def ec75964_1438_1_208 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_63) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_63 (ec75964_1438_1_27 h) (ec75964_1438_1_204 q p h)

@[reducible] noncomputable def ec75964_1438_1_209 :
    Nat :=
  Nat.add ec75964_1438_1_196 ec75964_1438_1_159

@[reducible] noncomputable def ec75964_1438_1_210 :
    Nat :=
  Nat.add ec75964_1438_1_187 ec75964_1438_1_192

@[reducible] noncomputable def ec75964_1438_1_211 :
    Nat :=
  Nat.add ec75964_1438_1_165 ec75964_1438_1_203

@[reducible] noncomputable def ec75964_1438_1_212 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_72) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_72 (ec75964_1438_1_83 q p) (ec75964_1438_1_208 q p h)

@[reducible] noncomputable def ec75964_1438_1_213 :
    Nat :=
  Nat.add ec75964_1438_1_186 ec75964_1438_1_202

@[reducible] noncomputable def ec75964_1438_1_214 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_82) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_82 (ec75964_1438_1_20 q p) (ec75964_1438_1_212 q p h)

@[reducible] noncomputable def ec75964_1438_1_215 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_85) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_85 (ec75964_1438_1_74 q p) (ec75964_1438_1_214 q p h)

@[reducible] noncomputable def ec75964_1438_1_216 :
    Nat :=
  Nat.add ec75964_1438_1_180 ec75964_1438_1_210

@[reducible] noncomputable def ec75964_1438_1_217 :
    Nat :=
  Nat.add ec75964_1438_1_200 ec75964_1438_1_206

@[reducible] noncomputable def ec75964_1438_1_218 :
    Nat :=
  Nat.add ec75964_1438_1_199 ec75964_1438_1_207

@[reducible] noncomputable def ec75964_1438_1_219 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_86) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_86 ec75964_1438_1_100 (ec75964_1438_1_215 q p h)

@[reducible] noncomputable def ec75964_1438_1_220 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_88) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_88 (ec75964_1438_1_39 q p) (ec75964_1438_1_219 q p h)

@[reducible] noncomputable def ec75964_1438_1_221 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_89) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_89 (ec75964_1438_1_67 q p) (ec75964_1438_1_220 q p h)

@[reducible] noncomputable def ec75964_1438_1_222 :
    Nat :=
  Nat.add ec75964_1438_1_209 ec75964_1438_1_211

@[reducible] noncomputable def ec75964_1438_1_223 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_92 (ec75964_1438_1_79 q p) (ec75964_1438_1_221 q p h)

@[reducible] noncomputable def ec75964_1438_1_224 :
    Nat :=
  Nat.add ec75964_1438_1_205 ec75964_1438_1_216

@[reducible] noncomputable def ec75964_1438_1_225 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32432) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32432) ec75964_1438_1_95) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32432) ec75964_1438_1_95 ec75964_1438_1_13 (ec75964_1438_1_223 q p h)

@[reducible] noncomputable def ec75964_1438_1_227 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32432) ec75964_1438_1_98 (ec75964_1438_1_225 q p h)

@[reducible] noncomputable def ec75964_1438_1_240 :
    Nat :=
  Nat.add ec75964_1438_1_213 ec75964_1438_1_218

@[reducible] noncomputable def ec75964_1438_1_241 :
    Nat :=
  Nat.add ec75964_1438_1_217 ec75964_1438_1_224

@[reducible] noncomputable def ec75964_1438_1_243 :
    Nat :=
  Nat.add ec75964_1438_1_222 ec75964_1438_1_240

@[reducible] noncomputable def ec75964_1438_1_383 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_1438_1_81 q p

@[reducible] noncomputable def ec75964_1438_1_387 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Nat) ↦ ec75964_1438_1_93 q p h

@[reducible] noncomputable def ec75964_2427_1_2 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec75964_2427_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec75964_2427_1_5 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p

@[reducible] noncomputable def ec75964_2427_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) (nat_lit 1)

@[reducible] noncomputable def ec75964_2427_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_8

@[reducible] noncomputable def ec75964_2427_1_14 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_2 q p)

@[reducible] noncomputable def ec75964_2427_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec75964_2427_1_3

@[reducible] noncomputable def ec75964_2427_1_18 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_2427_1_15

@[reducible] noncomputable def ec75964_2427_1_20 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_15

@[reducible] noncomputable def ec75964_2427_1_21 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_2427_1_9 (ec75964_2427_1_5 q p)

@[reducible] noncomputable def ec75964_2427_1_23 :
    Nat :=
  ec75964_2427_1_20 (nat_lit 1)

@[reducible] noncomputable def ec75964_2427_1_25 :
    Nat :=
  ec75964_2427_1_18 (nat_lit 1)

@[reducible] noncomputable def ec75964_2427_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_12

@[reducible] noncomputable def ec75964_2427_1_27 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_21 q p)

@[reducible] noncomputable def ec75964_2427_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_26

@[reducible] noncomputable def ec75964_2427_1_29 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_2427_1_23

@[reducible] noncomputable def ec75964_2427_1_30 :
    Nat :=
  ec75964_2427_1_20 ec75964_2427_1_3

@[reducible] noncomputable def ec75964_2427_1_31 :
    Nat :=
  Nat.mul (nat_lit 2) ec75964_2427_1_25

@[reducible] noncomputable def ec75964_2427_1_34 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) (nat_lit 1) ec75964_2427_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2460))

@[reducible] noncomputable def ec75964_2427_1_35 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec75964_2427_1_17 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec75964_2427_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_28

@[reducible] noncomputable def ec75964_2427_1_38 :
    Nat :=
  ec75964_2427_1_0 ec75964_2427_1_29

@[reducible] noncomputable def ec75964_2427_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_36

@[reducible] noncomputable def ec75964_2427_1_40 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : Real) ↦ ec75964_2427_1_22 l (ec75964_2427_1_21 q p)

@[reducible] noncomputable def ec75964_2427_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_39

@[reducible] noncomputable def ec75964_2427_1_43 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_40 q p l)

@[reducible] noncomputable def ec75964_2427_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_41

@[reducible] noncomputable def ec75964_2427_1_46 :
    Nat :=
  Nat.add ec75964_2427_1_31 ec75964_2427_1_30

@[reducible] noncomputable def ec75964_2427_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_44

@[reducible] noncomputable def ec75964_2427_1_49 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_2427_1_37 (ec75964_2427_1_2 q p) ec75964_2427_1_13

@[reducible] noncomputable def ec75964_2427_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_47

@[reducible] noncomputable def ec75964_2427_1_52 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_49 q p)

@[reducible] noncomputable def ec75964_2427_1_53 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_2427_1_6 (ec75964_2427_1_49 q p)

@[reducible] noncomputable def ec75964_2427_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_50

@[reducible] noncomputable def ec75964_2427_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_54

@[reducible] noncomputable def ec75964_2427_1_57 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_53 q p)

@[reducible] noncomputable def ec75964_2427_1_58 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : Real) ↦ @abs Real (@DistribLattice.toLattice Real (@instDistribLatticeOfLinearOrder Real Real.linearOrder)) (@AddGroupWithOne.toAddGroup Real (@Ring.toAddGroupWithOne Real Real.instRing)) (ec75964_2427_1_40 q p l)

@[reducible] noncomputable def ec75964_2427_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_56

@[reducible] noncomputable def ec75964_2427_1_63 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_58 q p l)

@[reducible] noncomputable def ec75964_2427_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_61

@[reducible] noncomputable def ec75964_2427_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_65

@[reducible] noncomputable def ec75964_2427_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec75964_2427_1_67

@[reducible] noncomputable def ec75964_2427_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec75964_2427_1_67

@[reducible] noncomputable def ec75964_2427_1_71 :
    Nat :=
  ec75964_2427_1_70 (nat_lit 1)

@[reducible] noncomputable def ec75964_2427_1_72 :
    Nat :=
  ec75964_2427_1_69 (nat_lit 1)

@[reducible] noncomputable def ec75964_2427_1_73 :
    Nat :=
  Nat.add (nat_lit 0) ec75964_2427_1_71

@[reducible] noncomputable def ec75964_2427_1_74 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_8

@[reducible] noncomputable def ec75964_2427_1_75 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec75964_2427_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec75964_2427_1_3 ec75964_2427_1_48 ec75964_2427_1_35

@[reducible] noncomputable def ec75964_2427_1_76 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_8

@[reducible] noncomputable def ec75964_2427_1_77 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_8 ec75964_2427_1_51 ec75964_2427_1_34

@[reducible] noncomputable def ec75964_2427_1_78 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_12

@[reducible] noncomputable def ec75964_2427_1_79 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_12

@[reducible] noncomputable def ec75964_2427_1_80 :
    Nat :=
  ec75964_2427_1_1 ec75964_2427_1_73

@[reducible] noncomputable def ec75964_2427_1_81 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_26

@[reducible] noncomputable def ec75964_2427_1_83 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_26

@[reducible] noncomputable def ec75964_2427_1_85 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l δ : Real) ↦ @ec75964_2427_1_11 (@instHMul Real (@Distrib.toMul Real (@instDistribOfSemiring Real (@Ring.toSemiring Real Real.instRing)))) (ec75964_2427_1_58 q p l) δ

@[reducible] noncomputable def ec75964_2427_1_86 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_28

@[reducible] noncomputable def ec75964_2427_1_87 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_28

@[reducible] noncomputable def ec75964_2427_1_89 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec75964_2427_1_15 ec75964_2427_1_75

@[reducible] noncomputable def ec75964_2427_1_90 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec75964_2427_1_85 q p l δ)

@[reducible] noncomputable def ec75964_2427_1_94 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_36

@[reducible] noncomputable def ec75964_2427_1_95 :
    Nat :=
  Nat.mul (nat_lit 100) ec75964_2427_1_87

@[reducible] noncomputable def ec75964_2427_1_96 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_36

@[reducible] noncomputable def ec75964_2427_1_97 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_39

@[reducible] noncomputable def ec75964_2427_1_98 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_39

@[reducible] noncomputable def ec75964_2427_1_99 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_41

@[reducible] noncomputable def ec75964_2427_1_100 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_41

@[reducible] noncomputable def ec75964_2427_1_101 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_44

@[reducible] noncomputable def ec75964_2427_1_102 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_44

@[reducible] noncomputable def ec75964_2427_1_103 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_47

@[reducible] noncomputable def ec75964_2427_1_104 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_47

@[reducible] noncomputable def ec75964_2427_1_105 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_50

@[reducible] noncomputable def ec75964_2427_1_106 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_50

@[reducible] noncomputable def ec75964_2427_1_107 :
    Nat :=
  Nat.mul (nat_lit 4) ec75964_2427_1_105

@[reducible] noncomputable def ec75964_2427_1_108 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_54

@[reducible] noncomputable def ec75964_2427_1_109 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_54

@[reducible] noncomputable def ec75964_2427_1_110 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_56

@[reducible] noncomputable def ec75964_2427_1_111 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_56

@[reducible] noncomputable def ec75964_2427_1_112 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_61

@[reducible] noncomputable def ec75964_2427_1_113 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_61

@[reducible] noncomputable def ec75964_2427_1_114 :
    Nat :=
  ec75964_2427_1_70 ec75964_2427_1_65

@[reducible] noncomputable def ec75964_2427_1_115 :
    Nat :=
  ec75964_2427_1_69 ec75964_2427_1_65

@[reducible] noncomputable def ec75964_2427_1_116 :
    Nat :=
  Nat.add ec75964_2427_1_72 ec75964_2427_1_74

@[reducible] noncomputable def ec75964_2427_1_117 :
    Nat :=
  ec75964_2427_1_1 ec75964_2427_1_116

@[reducible] noncomputable def ec75964_2427_1_118 :
    Nat :=
  Nat.add ec75964_2427_1_76 ec75964_2427_1_86

@[reducible] noncomputable def ec75964_2427_1_119 :
    Nat :=
  ec75964_2427_1_1 ec75964_2427_1_118

@[reducible] noncomputable def ec75964_2427_1_120 :
    Nat :=
  Nat.add ec75964_2427_1_95 ec75964_2427_1_83

@[reducible] noncomputable def ec75964_2427_1_121 :
    Nat :=
  Nat.add ec75964_2427_1_79 ec75964_2427_1_99

@[reducible] noncomputable def ec75964_2427_1_122 :
    Nat :=
  ec75964_2427_1_0 ec75964_2427_1_120

@[reducible] noncomputable def ec75964_2427_1_123 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_12) :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_12 (ec75964_2427_1_93 q sa s) ec75964_2427_1_77

@[reducible] noncomputable def ec75964_2427_1_124 :
    Nat :=
  Nat.add ec75964_2427_1_96 ec75964_2427_1_98

@[reducible] noncomputable def ec75964_2427_1_125 :
    Nat :=
  Nat.add ec75964_2427_1_109 ec75964_2427_1_78

@[reducible] noncomputable def ec75964_2427_1_126 :
    Nat :=
  Nat.add ec75964_2427_1_81 ec75964_2427_1_106

@[reducible] noncomputable def ec75964_2427_1_127 :
    Nat :=
  Nat.add ec75964_2427_1_83 ec75964_2427_1_108

@[reducible] noncomputable def ec75964_2427_1_128 :
    Nat :=
  Nat.add ec75964_2427_1_104 ec75964_2427_1_94

@[reducible] noncomputable def ec75964_2427_1_129 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2)) ec75964_2427_1_126

@[reducible] noncomputable def ec75964_2427_1_130 :
    Nat :=
  Nat.add ec75964_2427_1_112 ec75964_2427_1_86

@[reducible] noncomputable def ec75964_2427_1_131 :
    Nat :=
  Nat.add ec75964_2427_1_107 ec75964_2427_1_97

@[reducible] noncomputable def ec75964_2427_1_132 :
    Nat :=
  Nat.add ec75964_2427_1_102 ec75964_2427_1_103

@[reducible] noncomputable def ec75964_2427_1_133 :
    Nat :=
  Nat.add ec75964_2427_1_101 ec75964_2427_1_110

@[reducible] noncomputable def ec75964_2427_1_135 :
    Nat :=
  Nat.add ec75964_2427_1_115 ec75964_2427_1_106

@[reducible] noncomputable def ec75964_2427_1_137 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_26) :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_26 (ec75964_2427_1_60 q sa s) (ec75964_2427_1_123 q sa s)

@[reducible] noncomputable def ec75964_2427_1_138 :
    Nat :=
  Nat.add ec75964_2427_1_113 ec75964_2427_1_114

@[reducible] noncomputable def ec75964_2427_1_139 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_28) :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_28 (ec75964_2427_1_33 q sa s) (ec75964_2427_1_137 q sa s)

@[reducible] noncomputable def ec75964_2427_1_140 :
    Nat :=
  Nat.add ec75964_2427_1_100 ec75964_2427_1_132

@[reducible] noncomputable def ec75964_2427_1_141 :
    Nat :=
  Nat.add ec75964_2427_1_135 ec75964_2427_1_80

@[reducible] noncomputable def ec75964_2427_1_142 :
    Nat :=
  Nat.add ec75964_2427_1_117 ec75964_2427_1_122

@[reducible] noncomputable def ec75964_2427_1_143 :
    Nat :=
  Nat.add ec75964_2427_1_119 ec75964_2427_1_129

@[reducible] noncomputable def ec75964_2427_1_144 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_36) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_36 (ec75964_2427_1_57 q p) (ec75964_2427_1_139 q sa s)

@[reducible] noncomputable def ec75964_2427_1_145 :
    Nat :=
  Nat.add ec75964_2427_1_111 ec75964_2427_1_138

@[reducible] noncomputable def ec75964_2427_1_146 :
    Nat :=
  Nat.add ec75964_2427_1_124 ec75964_2427_1_125

@[reducible] noncomputable def ec75964_2427_1_147 :
    Nat :=
  Nat.add ec75964_2427_1_131 ec75964_2427_1_127

@[reducible] noncomputable def ec75964_2427_1_148 :
    Nat :=
  Nat.add ec75964_2427_1_133 ec75964_2427_1_130

@[reducible] noncomputable def ec75964_2427_1_149 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_39 (ec75964_2427_1_52 q p) (ec75964_2427_1_144 q p sa s)

@[reducible] noncomputable def ec75964_2427_1_150 :
    Nat :=
  Nat.add ec75964_2427_1_140 ec75964_2427_1_128

@[reducible] noncomputable def ec75964_2427_1_151 :
    Nat :=
  Nat.add ec75964_2427_1_145 ec75964_2427_1_121

@[reducible] noncomputable def ec75964_2427_1_152 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_41) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_41 (ec75964_2427_1_90 q p l δ) (ec75964_2427_1_149 q p sa s)

@[reducible] noncomputable def ec75964_2427_1_154 :
    Nat :=
  Nat.add ec75964_2427_1_141 ec75964_2427_1_142

@[reducible] noncomputable def ec75964_2427_1_155 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_44) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_44 (ec75964_2427_1_63 q p l) (ec75964_2427_1_152 q p sa s l δ)

@[reducible] noncomputable def ec75964_2427_1_156 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_47) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_47 (ec75964_2427_1_7 δ) (ec75964_2427_1_155 q p sa s l δ)

@[reducible] noncomputable def ec75964_2427_1_157 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_50) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_50 (ec75964_2427_1_14 q p) (ec75964_2427_1_156 q p sa s l δ)

@[reducible] noncomputable def ec75964_2427_1_158 :
    Nat :=
  Nat.add ec75964_2427_1_146 ec75964_2427_1_147

@[reducible] noncomputable def ec75964_2427_1_159 :
    Nat :=
  Nat.add ec75964_2427_1_148 ec75964_2427_1_143

@[reducible] noncomputable def ec75964_2427_1_160 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_54 (ec75964_2427_1_64 q sa s) (ec75964_2427_1_157 q p sa s l δ)

@[reducible] noncomputable def ec75964_2427_1_161 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_56) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_56 (ec75964_2427_1_43 q p l) (ec75964_2427_1_160 q p sa s l δ)

@[reducible] noncomputable def ec75964_2427_1_162 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_61) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_61 (ec75964_2427_1_4 l) (ec75964_2427_1_161 q p sa s l δ)

@[reducible] noncomputable def ec75964_2427_1_163 :
    Nat :=
  Nat.add ec75964_2427_1_151 ec75964_2427_1_150

@[reducible] noncomputable def ec75964_2427_1_164 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2460) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2460) ec75964_2427_1_65) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2460) ec75964_2427_1_65 (ec75964_2427_1_27 q p) (ec75964_2427_1_162 q p sa s l δ)

@[reducible] noncomputable def ec75964_2427_1_169 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) (l δ : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2460) ec75964_2427_1_67 (ec75964_2427_1_164 q p sa s l δ)

@[reducible] noncomputable def ec75964_2427_1_178 :
    Nat :=
  Nat.add ec75964_2427_1_154 ec75964_2427_1_158

@[reducible] noncomputable def ec75964_2427_1_179 :
    Nat :=
  Nat.add ec75964_2427_1_159 ec75964_2427_1_163

@[reducible] noncomputable def ec75964_2427_1_271 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ ec75964_2427_1_84 q sa s

@[reducible] noncomputable def ec75964_2427_1_272 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ ec75964_2427_1_62 q sa s

@[reducible] noncomputable def ec75964_2427_1_273 :
    (q : Nat) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa → Real :=
  fun (q : Nat) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale q sa) ↦ ec75964_2427_1_24 q sa s

@[reducible] noncomputable def ec75964_2427_1_274 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real → Real → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l δ : Real) ↦ ec75964_2427_1_85 q p l δ

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Low
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

section Peel

variable (Q : DigitPrime K) (N : ℕ)

/-- Residual at degree `i`, reduced modulo `α^N`. -/
def resid (i : ℕ) (x : 𝓞 K × 𝓞 K) : ZMod (Q.q ^ N) :=
  Q.red N (x.2 - Q.α ^ i * x.1)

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

@[reducible] noncomputable def ec62705_1375_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec62705_1375_1_12

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Secant_Accounting
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

def cone : Set Plane := {P | 0 < P 0} ∩ {P | P 0 < P 1}
def vert : Set Plane := {P | |P 0| ≤ 2 / p.W}

/-! ## Cancellation and gain -/

/-! ## Combining -/

/-! ## Price secant -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant
end
end


