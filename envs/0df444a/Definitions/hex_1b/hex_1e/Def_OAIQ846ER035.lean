-- Prove2me | Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
-- name    : OAIQ846ER035
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T15:38:51.9377+00:00
-- url     : https://prove2.me/theorems/1b1ee29e-c891-5e2e-a044-d6549c597141
-- title:
--   Definitions bundle OAIQ846ER035 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 563 declarations of OpenAI's Lean: 183 definitions, 2 inductive types or structures and 378 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.back`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.combine`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.job`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.lows`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.p`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.reads`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.start`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.u`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.η`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Correct`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.HasDigit`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1182`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1184`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1185`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1186`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1190`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1192`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1207`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1216`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1227`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1231`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1237`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1240`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_1242`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_2004`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_2005`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_2009`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_2010`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_2011`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_2016`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_2018`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_340`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_350`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_369`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_391`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_414`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_423`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_469`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4874_1_476` and 145 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ExtendedRiemannHypothesis_Clock_Upgrade_Finish`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Finish.lean), [`ExtendedRiemannHypothesis_Clock_Upgrade_Packet`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Packet.lean), [`ExtendedRiemannHypothesis_Clock_Upgrade_Sizing`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Upgrade/Sizing.lean), [`ExtendedRiemannHypothesis_Resonance_Contract`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Contract.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Band`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Band.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Engine`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Engine.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_LowBand`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/LowBand.lean), [`ExtendedRiemannHypothesis_Resonance_Propagate_Potential`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Propagate/Potential.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Locate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Locate.lean), [`Transcendence_Arith_Scl_Rules`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Arith/Scl/Rules.lean).
--
--   **Imports.** It imports the bundles `OAIQ846ER025`, `OAIQ846ER026`, `OAIQ846ER027` and `OAIQ846ER028` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER040`, `OAIQ846ER041` and `OAIQ846ER042`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.correct_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.endpoint_identity_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.digit_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.pulse_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_1551_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_1565_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_1570_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_1572_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_728_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.ec45655_2140_1_1880_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.exists_good_freq_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.expansion_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.inv_freq_le_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1180_1_1508_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1604_1_1829_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1604_1_1834_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_4806_1_509_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.leaves_bound_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.mass_bound_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.solve_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.abs_ell_le_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1251_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.ec76579_4939_1_1269_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.exists_grid_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.tiny_letter_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Frame.tiny_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.control_fast_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.Grid.peel_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.ec48090_3697_1_1013_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Geometry.rates_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4248_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4269_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4297_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4310_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4323_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4324_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4337_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.ec53995_4549_1_4338_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.width_le_Q_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Realization.width_with_charge_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.correct_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Batch.endpoint_identity_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1581_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size.ec11169_4270_1_1623_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.digit_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.ec11169_2319_1_3482_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.slack_ok_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.formulaThm_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.realization_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3954_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_3961_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4083_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.ec81416_4995_1_4085_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.eventually_margin_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.high_polylog_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.low_polylog_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.DigitSum.unboundedGain_of_digitCircuits_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Build.Width.sub_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Build.toolkit_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Extract.pass_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Retain.pin_of_near_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Retain.toClock_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.Wall.sector_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Bin.near_sector_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.Kin_slope_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Realization.priced_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.price_secant_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Secant.strip_cost_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.ec57982_10032_1_3445_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.SeedBank.exists_split_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.ctrl_dominates_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.construct_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.digits_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Equiv
import Mathlib.Algebra.Ring.Prod
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Function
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
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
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
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
import Mathlib.Probability.Distributions.Gaussian.Multivariate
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
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Definitions.hex_91.hex_c6.Def_OAIQ846ER025
import Definitions.hex_74.hex_16.Def_OAIQ846ER026
import Definitions.hex_86.hex_0c.Def_OAIQ846ER027
import Definitions.hex_d6.hex_b8.Def_OAIQ846ER028

section
-- module Solutions.OAIQ846ER.Transcendence_Arith_Scl_Rules
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Inference rules for `scl`

First the log-linear rules, then some for asymptotics. Finally define
the shared metavocabulary for the solver (`Pf`, `Rule`, `Edges`, `LP`).

We use a single logarithm `L` globally within a problem. It transforms
products into sums; we choose its scale (base 2 or natural) according to
the input. Like Mathlib's logarithm, it is even and zero at zero.
-/

noncomputable section
namespace OAI.NumberTheory.Transcendence.Arith.Scl.Rules

variable {b : Bool} {x y : ℝ}

local infixl:65 " +ₗ " => RealTerm.add

-- The shape of the following lemmas is used by a light-weight rule parser.
section

/-! ## Rational scaling
A compact path for literals and multiplications/divisions by them.
We do not aim to normalize arbitrary numerical expressions.
-/

namespace Scale

theorem lift (b : Bool) (z x : ℝ) (s : Bool) (n d : Nat) (h : Scale z x s n d)
    (p : ((1 : Nat).ble n && (1 : Nat).ble d) = true) :
    (0 < x → L b z = L b x +ₗ K b n d) ∧
    (x < 0 → L b z = L b x +ₗ K b n d) := by
  unfold Scale at h
  rw [h, Lsign, RealTerm.add, add_comm (L b x)]
  have u := (div_pos (pos p).1 (pos p).2).ne'
  exact ⟨fun hx => L_mul u hx.ne', fun hx => L_mul u hx.ne⟩

theorem liftUnit (b : Bool) (z : ℝ) (s : Bool) (n d : Nat) (h : Scale z 1 s n d) :
    L b z = K b n d := by
  unfold Scale at h
  rw [h, Lsign, mul_one, K]

end Scale

end
end OAI.NumberTheory.Transcendence.Arith.Scl.Rules
end

/-!
# More inference rules: asymptotics

At a generic point, event hypotheses can be used directly, and
a function tending to +infinity can beat any finite collection of
terms in the outer context—even after taking logs any fixed number
of times. We use a common threshold `t` enveloping such terms.
-/

/-!
# Proof-producing linear solver interface

Compiles simplex oracle certificates into Lean proofs using Pack.
-/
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

namespace Size

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C : ℕ} (sz : Size Q s C)

section

variable {M : ℝ} (lo : 1000 * (Q.q : ℝ) ≤ M) (hi : M ≤ (s.m : ℝ) ^ C)

@[reducible] noncomputable def ec11169_4874_1_340 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_314

@[reducible] noncomputable def ec11169_4874_1_350 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_340

@[reducible] noncomputable def ec11169_4874_1_369 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_350

@[reducible] noncomputable def ec11169_4874_1_391 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_369

@[reducible] noncomputable def ec11169_4874_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_391

@[reducible] noncomputable def ec11169_4874_1_423 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_414

@[reducible] noncomputable def ec11169_4874_1_469 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5898704) ec11169_4874_1_451

@[reducible] noncomputable def ec11169_4874_1_476 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11559920) ec11169_4874_1_457

@[reducible] noncomputable def ec11169_4874_1_503 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11559920) ec11169_4874_1_476

@[reducible] noncomputable def ec11169_4874_1_1182 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8264141345021879125856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_305) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8264141345021879125856) ec11169_4874_1_305 (ec11169_4874_1_643 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4874_1_1165 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1184 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11559920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11559920) ec11169_4874_1_457) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11559920) ec11169_4874_1_457 (ec11169_4874_1_400 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4874_1_1179 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1185 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 5898704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 5898704) ec11169_4874_1_451) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 5898704) ec11169_4874_1_451 (ec11169_4874_1_394 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4874_1_1181 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1186 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8264141345021879125856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_314) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8264141345021879125856) ec11169_4874_1_314 (ec11169_4874_1_551 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4874_1_1182 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1190 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 11559920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 11559920) ec11169_4874_1_476) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 11559920) ec11169_4874_1_476 (ec11169_4874_1_96 K ec_h0 ec_h1 Q) (ec11169_4874_1_1184 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1192 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 5898704) ec11169_4874_1_469 (ec11169_4874_1_1185 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1207 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8264141345021879125856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_340) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8264141345021879125856) ec11169_4874_1_340 (ec11169_4874_1_479 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4874_1_1186 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1216 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 11559920) ec11169_4874_1_503 (ec11169_4874_1_1190 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1227 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8264141345021879125856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_350) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8264141345021879125856) ec11169_4874_1_350 (ec11169_4874_1_837 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4874_1_1207 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1231 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8264141345021879125856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_369) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8264141345021879125856) ec11169_4874_1_369 (ec11169_4874_1_448 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4874_1_1227 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1237 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8264141345021879125856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_391) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8264141345021879125856) ec11169_4874_1_391 (ec11169_4874_1_363 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4874_1_1231 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1240 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8264141345021879125856) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8264141345021879125856) ec11169_4874_1_414) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8264141345021879125856) ec11169_4874_1_414 (ec11169_4874_1_707 K ec_h0 ec_h1 sa Q s C sz) (ec11169_4874_1_1237 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_1242 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8264141345021879125856) ec11169_4874_1_423 (ec11169_4874_1_1240 K ec_h0 ec_h1 sa Q s C sz)

@[reducible] noncomputable def ec11169_4874_1_2004 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec11169_4874_1_53 K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec11169_4874_1_2005 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4874_1_668 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_4874_1_2009 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4874_1_201 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_4874_1_2010 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4874_1_325 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_4874_1_2011 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 68) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 68) (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4874_1_543 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_4874_1_2016 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4874_1_899 K ec_h0 ec_h1 sa Q s C sz

@[reducible] noncomputable def ec11169_4874_1_2018 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) → (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) → (C : Nat) → @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (sa : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.ScaleParams) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) (s : OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Scale (@OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.q K ec_h0 ec_h1 Q) sa) (C : Nat) (sz : @OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade.Size K ec_h0 ec_h1 sa Q s C) ↦ ec11169_4874_1_479 K ec_h0 ec_h1 sa Q s C sz

end

end Size

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Packet
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Birth.Hom.id_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Birth.Hom.trans_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Applying job results to seed packets

After bit decomposition and pad preparation, we have the inputs to all the jobs.
We explain, for one packet and one lane, how to use job results (one job per bit).
Scaling and summing over bits gives a packet correction with a tag-test guarantee
that **subtracting it zeroes out** the scaled packet in a neighborhood of horizontal
momentum 1. This uses not only job correctness, but also the bank property (a packet
vanishes outside its output sector and within the sector agrees with a product).

Job results will be obtained at some *later* state, so we allow for that already in
this file.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {sa : ScaleParams}

/-- Packet correction contract. Here `w` is the original packet signal (in one lane)
and `z` the correction. -/
structure Correct (Q : DigitPrime K) {s : Scale Q.q sa} (d : Digit s) (B : ℕ)
    {E : Type} (V : View Plane E) {ι : Type} [Finite ι]
    (lows : ι → Low Q E) (w z : E → 𝓞 K) : Prop where
  width (e : E) : WidthLE (z e) (d.j * Q.c - B)
  peel : (V.withLows lows).Knows Q.q (Q.red s.N ∘ z) (fun P => max (P 0) 0)
  tag {k : Type} [Field k] {A : SpectralAlgebra k s.m}
      (t : TagTest Q s A E) (good : t.Good V lows)
      (P : Momentum) (h : P.ClockHoriz) :
    A.Pass s.m (t.eval (Q.β d.j • w - z)) P

/-- Inputs for a batch of jobs. -/
structure Batch (Q : DigitPrime K) (s : Scale Q.q sa) (C n : ℕ) where
  sz : Size Q s C
  base : State
  bank : SeedBank K n base.E
  o : Sig n base.E (𝓞 K)
  valid : bank.Valid Q.q s.m C base.view o
  bits : Bits Q (sz.params valid.M_lower valid.M_upper) C s.b base.view n bank.x bank.Ux

variable {Q : DigitPrime K} {s : Scale Q.q sa} {C n : ℕ}

namespace Batch

variable (b : Batch Q s C n)

/-- Clock parameters. -/
abbrev p : Params := b.sz.params b.valid.M_lower b.valid.M_upper

/-- Starting state for all the jobs. -/
abbrev start : State where
  E := b.base.E × b.bits.Fresh
  view := b.base.view.prod b.bits.fresh

/-- Log width allowance for the scale of low letters. -/
abbrev η : ℝ := b.p.r * Q.c

/-- One job. -/
def job (a : b.bank.W) (j : Fin n) (k : b.bits.Bit) :
    Job b.p (Q.β b.p.r) b.start.E where
  Ix := b.bank.Ix (b.bank.key a)
  Iy := b.bank.Iy a
  Iw := b.bank.Iw a
  triple := b.valid.sectors a
  Ux := b.bank.Ux (b.bank.key a)
  Uy := b.bank.Uy a
  wx := b.valid.x_wall _
  wy := b.valid.y_wall _
  y := b.bank.y a j ∘ Prod.fst
  bit := b.bits.bit (b.bank.key a) j k
  pad := b.bits.pad (b.bank.key a) j k
  bit_idem e := by
    rcases b.bits.bit_idem (b.bank.key a) j k e with h | h <;> simp [h]

variable {T : State}

/-- Low signals pulled to a later stage. -/
abbrev lows (f : Hom b.start T) (k : Bits.Idx b.bank.X n b.bits.Bit b.p) : Low Q T.E :=
  (b.bits.low k).comap f

/-- Passing back to initial labels. -/
def back (f : Hom b.start T) : T.E → b.base.E :=
  Prod.fst ∘ f

/-- Multiplier that clears the γ denominator (and applies the digit-index scaling). -/
abbrev u (d : Digit s) : 𝓞 K := Q.quotPow d.j b.p.r b.p.d

/-- Take the job results `r`, linearly combine and scale by `u`. -/
def combine (d : Digit s) (r : b.bits.Bit → 𝓞 K) : 𝓞 K :=
  b.u d * ∑ k, b.bits.c k * r k

end Batch

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Contract
attribute [-instance] _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Statement of the pulse theorem

Variant of Theorem t:pulse. See `FullDigit` and `IsSeed` (also
`SeedBank`) for conventions. The low and high uniformities are
stated separately; this makes no important difference.

Notes on the interface:

* Uses the regular scales (`Primes.Scale`) of this development,
  e.g. `m = b ^ J` and the frequency buffer fixed at `1 / m ^ 100`.
* Lane count: we produce the circuits at **all** sufficiently large
  `n` (after fixing the scale, digit and profile). This facilitates
  taking a common (positive) lane count for finitely many circuits.
* Low-digit result targets exactly `FullDigit`; in particular
  uses availability in the convex-deterministic closure,
  a weighted angular budget, and closed bands.
* The high seeds incorporate a preliminary splitting of first factors,
  to make the downstream interface simpler. They also dispense with
  some auxiliary size requirements and use virtual packet localization.
  But the crucial height bound on `o` is still polylog in `R`.
-/

section

open OAI.NumberTheory.Transcendence.Tensor (Plane)
open NumberField

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open Primes

/-- Supply low full digits and high seeds. -/
def PulseTheorem : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (Q : DigitPrime K), 10^6 ≤ Q.q →
    ∀ (sa : ScaleParams) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q)),
      CanLowDigit Q sa H J ∧ CanSeed Q sa H J

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Clock_Upgrade_Finish
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.Transcendence.Arith.FinPlace.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Local.instFiniteRes _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenCompletionCoeSubringSubring _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFactForallIsOpenUnitsCompletionCoeSubgroupSubgroup _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.instFintypePPlace _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Upgrading seeds in an extended tensor context

Use `Can` to run all the jobs. Nominal pricing ensures an error small enough to maintain
the birth and standalone saturation estimates. With the packet corrections this gives
a full digit jointly satisfying the tag, peel, width and pricing properties.

Here we abstract over the job theorem (one job!) and bit theorem; only their
interfaces matter.
-/

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade

open Birth Resonance Primes NumberField OAI.NumberTheory.Transcendence.Tensor

variable {K : Type} [Field K] [NumberField K] {Q : DigitPrime K} {sa : ScaleParams}
  {H : ColdPrice K} {J : ColdPrice (ZMod Q.q)} {F : Profile} {C n : ℕ}

/-- Full digit exists (in a single instance). -/
def HasDigit (Q : DigitPrime K) (H : ColdPrice K) (J : ColdPrice (ZMod Q.q))
    (C : ℕ) {s : Scale Q.q sa} (d : Digit s) (F : Profile) (n : ℕ) : Prop :=
  ∃ (E : Type) (_ : Finite E) (_ : Nonempty E)
    (ι : Type) (_ : Fintype ι)
    (V : View Plane E) (lows : ι → Low Q E) (o z : Fin n → E → 𝓞 K),
    FullDigit Q H J C d F V lows o z

variable {s : Scale Q.q sa}

namespace Batch

variable (b : Batch Q s C n)

/-- The extra destinations for reading the lows, as a view. -/
noncomputable def reads : View Plane b.start.E :=
  View.join (fun i => View.copy (b.bits.low i).dest (b.bits.low i).res)

end Batch

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Upgrade
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Band
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The band of normalized horizontal momentum

In the propagation lemma (t:prop), an estimate is sought at each node
when the normalized horizontal momentum (horizontal momentum divided
by assigned degree) lies in the node's band. This is a fixed interval
(the window) progressively trimmed with node height.

This file controls errors when the estimate is propagated across

* a multiplication with pinning as in (t:pin);
* a permutation, using the large wall of the controller.

In each case we want to propagate through a product `x * y`. If output
momentum `P = Px + Py` is in band, the relevant operand momenta are
again in band: their normalized horizontals are sufficiently close to
the output's. Across other gates propagation costs no band loss.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance

open OAI.NumberTheory.Transcendence.Tensor
variable {q : ℕ}

namespace Propagate

namespace Window

variable {p : Params q}

variable (w : Window p) {h h' i : ℕ} {P : Plane}

theorem ec63037_3387_1_314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_94 ec63037_3387_1_143) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_311 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec63037_3387_1_79 Bool.false (nat_lit 10000) (nat_lit 1) ec63037_3387_1_74)

theorem ec63037_3387_1_320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.mul (Nat.succ (nat_lit 95807)) ec63037_3387_1_167) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_225 q p i Px ec63037_3387_1_167 Bool.false (nat_lit 95807) (ec63037_3387_1_314 q p i Px)

theorem ec63037_3387_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_185 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_168 ec63037_3387_1_185) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_168 ec63037_3387_1_185 Bool.false Bool.false (ec63037_3387_1_320 q p i Px)

theorem ec63037_3387_1_366 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_168 ec63037_3387_1_185) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_323 q p i Px (ec63037_3387_1_362 q p i Px)

theorem ec63037_3387_1_367 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_199 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_196 ec63037_3387_1_199) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_196 ec63037_3387_1_199 Bool.false Bool.false (ec63037_3387_1_366 q p i Px)

theorem ec63037_3387_1_370 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_196 ec63037_3387_1_199) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_367 q p i Px (ec63037_3387_1_369 q p i Px)

theorem ec63037_3387_1_371 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) ec63037_3387_1_214 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec63037_3387_1_217 q p i Px) (Nat.add ec63037_3387_1_209 ec63037_3387_1_214) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec63037_3387_1_228 q p i Px ec63037_3387_1_209 ec63037_3387_1_214 Bool.false Bool.true (ec63037_3387_1_370 q p i Px)

theorem ec63037_3387_1_383 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i → ∀ (Px : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000)))) (@abs Real Real.lattice Real.instAddGroup (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) Px (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) → Not (@LE.le Real Real.instLE (ec63037_3387_1_149 i Px) (ec63037_3387_1_68 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (hi : @LT.lt Nat instLTNat (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) i) (Px : OAI.NumberTheory.Transcendence.Tensor.Plane) (hctrl : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 6000) (instOfNatNat (nat_lit 6000)))) (@abs Real Real.lattice Real.instAddGroup (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) Px (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))))) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4))))) (h : Not (@LE.le Real Real.instLE (ec63037_3387_1_149 i Px) (ec63037_3387_1_68 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 14779792) ec63037_3387_1_80 (ec63037_3387_1_215 q p i Px) (Nat.add ec63037_3387_1_232 ec63037_3387_1_233) (ec63037_3387_1_379 q p i Px ec63037_3387_1_232 ec63037_3387_1_233 Bool.true Bool.true (ec63037_3387_1_379 q p i Px ec63037_3387_1_198 ec63037_3387_1_212 Bool.true Bool.false (ec63037_3387_1_379 q p i Px ec63037_3387_1_186 ec63037_3387_1_178 Bool.true Bool.false (ec63037_3387_1_379 q p i Px ec63037_3387_1_164 ec63037_3387_1_93 Bool.false Bool.true (ec63037_3387_1_378 q p i Px ec63037_3387_1_160 Bool.false (nat_lit 15) (ec63037_3387_1_336 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec63037_3387_1_141 q p Px) (ec63037_3387_1_59 q p) hctrl (ec63037_3387_1_382 q p i Px h)))) (ec63037_3387_1_321 q p i Px)) (ec63037_3387_1_364 q p i Px)) (ec63037_3387_1_368 q p i Px)) (ec63037_3387_1_371 q p i Px (ec63037_3387_1_379 q p i Px ec63037_3387_1_202 ec63037_3387_1_206 Bool.false Bool.true (ec63037_3387_1_285 q p i Px (ec63037_3387_1_378 q p i Px ec63037_3387_1_190 Bool.false (nat_lit 15) (ec63037_3387_1_333 q p i Px ((ec63037_3387_1_376 i Px).2.2.2.2.1 (ec63037_3387_1_381 q p i Px h))))) (ec63037_3387_1_335 q p i hi Px (ec63037_3387_1_379 q p i Px ec63037_3387_1_179 ec63037_3387_1_189 Bool.true Bool.false (ec63037_3387_1_378 q p i Px ec63037_3387_1_175 Bool.true (nat_lit 15) (ec63037_3387_1_280 q p i Px (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec63037_3387_1_375 q p) (ec63037_3387_1_372 i Px) (ec63037_3387_1_380 q p i Px h) ((ec63037_3387_1_373 q p).1 ((ec63037_3387_1_50 q p).1 (ec63037_3387_1_374 q p)))))) (ec63037_3387_1_378 q p i Px ec63037_3387_1_187 Bool.false (nat_lit 15) (ec63037_3387_1_357 q p i Px ((ec63037_3387_1_377 q p Px).2.2.2.2.2.2.2.2.2.2.1 (ec63037_3387_1_382 q p i Px h))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma step_controller (hi : 0 < i)
    {Px Py : Plane} (hP : Px + Py ∈ w.band i (h + 1))
    (hctrl : p.B ^ 6000 * |Px 0| ≤ p.B ^ 4) :
    Py ∈ w.band i h := by
  refine w.backstep hP ?_
  change |Py 0 / i - (Px 0 + Py 0) / i| ≤ (p.B ^ 8)⁻¹
  rw [← sub_div, show Py 0 - (Px 0 + Py 0) = -Px 0 by ring,
    abs_div, abs_neg, Nat.abs_cast]
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec63037_3387_1_149 i Px) (ec63037_3387_1_68 q p)) (ec63037_3387_1_383 q p i hi Px hctrl))

end Window
end Propagate
end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Engine
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The propagation induction

An interface `Propagator` capturing the three variants of the propagation
induction: tags, knowledge of lower coefficients, convex depth.

In our implementation the full pulse circuit computes a pair (leading, full).
For Peel we do not track the lower coefficients separately; rather we
propagate knowledge bounds directly on the residual “full minus leading term”.

The inductive invariant will be a predicate `Good i x U` for

* a degree `i`;
* a signal `x`, i.e., a scalar label function (e.g. into a ring of pairs);
* a region `U` of the momentum plane.

It asserts success in attaining the target throughout `U`. We aim to
establish it for every lane of every node on the corresponding band.
For knowledge and probe depth, the invariant requires an appropriate
derivation attaining the target *simultaneously* everywhere on `U`,
not merely separate derivations for each momentum.

For Tags, the invariant asks for passing on momenta of the compactification
that are approximated rigidly by `U`, roughly including "points at infinity
of `U`". In the interface itself we only use actual plane geometry.

Fix pulse parameters, a window (of momentum per degree), the view,
and the signal ring. To carry out propagation it suffices to provide
the data below. This is proved in `Propagator.propagate`.
-/

section
noncomputable section
namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

open OAI.NumberTheory.Transcendence.Tensor

variable {q : ℕ}

variable {p : Params q}

lemma Wide.step {K : Cell} (hK : Wide p K) {w : Window p}
    {i h : ℕ} (hi : 0 < i)
    {X Y : Plane} (hP : X + Y ∈ w.band i (h + 1))
    (hX : X ∈ thin p K) : Y ∈ w.band i h :=
  w.step_controller hi hP ((hK X).trans hX)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate

/-!
## Shared propagation induction

The pulse geometry ensures that the operations supplied by a
`Propagator` suffice to attain the targets at the bands of
*all* derived nodes of degree up to `k`, assuming attainment
at the input.

Proved once here for the three variants of (t:prop).
-/

/-!
## Target-depth indicators

A convenient way to request a depth bound `f` on `U` is by the target
`U.indicator f`: outside `U` this only asks for depth zero.

Both Peel and Probe use depth rules formulated to allow targets of
such crude form. We collect a few estimates used for both.
-/
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_LowBand
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem ec75964_876_1_1436 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec75964_876_1_1092 (Nat.add ec75964_876_1_780 ec75964_876_1_802) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_876_1_1092 ec75964_876_1_780 ec75964_876_1_802 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec75964_876_1_1092 ec75964_876_1_198 ec75964_876_1_110 ec75964_876_1_372 ec75964_876_1_573 (ec75964_876_1_1100 ec75964_876_1_114 ec75964_876_1_274 (nat_lit 425) (ec75964_876_1_1091 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec75964_876_1_1369)) (ec75964_876_1_1099 ec75964_876_1_57 ec75964_876_1_525 (nat_lit 32) (ec75964_876_1_1093 ec75964_876_1_97 ec75964_876_1_57 ec75964_876_1_965 ec75964_876_1_1090)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec75964_876_1_270 ec75964_876_1_913 (Nat.add ec75964_876_1_818 ec75964_876_1_1156) ec75964_876_1_198 ec75964_876_1_110 (Nat.mul (nat_lit 425) ec75964_876_1_424) (Nat.mul (nat_lit 32) ec75964_876_1_489) (ec75964_876_1_981 ec75964_876_1_114 ec75964_876_1_424 (nat_lit 425) (ec75964_876_1_973 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec75964_876_1_1368)) (ec75964_876_1_977 ec75964_876_1_57 ec75964_876_1_489 (nat_lit 32) (ec75964_876_1_975 ec75964_876_1_12 ec75964_876_1_57 ec75964_876_1_351 ec75964_876_1_1348)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec75964_876_1_984 ec75964_876_1_818 ec75964_876_1_1156 Bool.false Bool.false (ec75964_876_1_983 ec75964_876_1_779 Bool.false (nat_lit 127) (ec75964_876_1_980 ec75964_876_1_114 ec75964_876_1_55 ec75964_876_1_402 ec75964_876_1_569 ec75964_876_1_1378 (ec75964_876_1_973 ec75964_876_1_86 ec75964_876_1_55 ec75964_876_1_647 ec75964_876_1_1284) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec75964_876_1_114 ec75964_876_1_666 ec75964_876_1_55 ec75964_876_1_1028 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec75964_876_1_55 ec75964_876_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec75964_876_1_984 ec75964_876_1_861 ec75964_876_1_954 Bool.false Bool.false (ec75964_876_1_980 ec75964_876_1_217 ec75964_876_1_105 ec75964_876_1_520 ec75964_876_1_641 (ec75964_876_1_977 ec75964_876_1_114 ec75964_876_1_402 (nat_lit 297) ec75964_876_1_1378) (ec75964_876_1_981 ec75964_876_1_53 ec75964_876_1_597 (nat_lit 32) (ec75964_876_1_973 ec75964_876_1_162 ec75964_876_1_53 ec75964_876_1_833 ec75964_876_1_971)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec75964_876_1_155 ec75964_876_1_830 (Nat.add ec75964_876_1_796 ec75964_876_1_826) ec75964_876_1_217 ec75964_876_1_105 (Nat.mul (nat_lit 297) ec75964_876_1_253) (Nat.mul (nat_lit 32) ec75964_876_1_477) (ec75964_876_1_903 ec75964_876_1_114 ec75964_876_1_253 (nat_lit 297) (ec75964_876_1_892 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec75964_876_1_1295)) (ec75964_876_1_896 ec75964_876_1_53 ec75964_876_1_477 (nat_lit 32) (ec75964_876_1_893 ec75964_876_1_91 ec75964_876_1_53 ec75964_876_1_649 ec75964_876_1_894)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_876_1_895 ec75964_876_1_796 ec75964_876_1_826 Bool.false Bool.false (ec75964_876_1_897 ec75964_876_1_745 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec75964_876_1_895 ec75964_876_1_217 ec75964_876_1_108 ec75964_876_1_404 ec75964_876_1_481 (ec75964_876_1_896 ec75964_876_1_114 ec75964_876_1_243 (nat_lit 297) (ec75964_876_1_893 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec75964_876_1_1295)) (ec75964_876_1_903 ec75964_876_1_54 ec75964_876_1_419 (nat_lit 128) (ec75964_876_1_892 ec75964_876_1_2 ec75964_876_1_54 ec75964_876_1_410 ec75964_876_1_1243)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec75964_876_1_147 ec75964_876_1_923 (Nat.add ec75964_876_1_758 ec75964_876_1_804) ec75964_876_1_217 ec75964_876_1_108 (Nat.mul (nat_lit 297) ec75964_876_1_262) (Nat.mul (nat_lit 128) ec75964_876_1_382) (ec75964_876_1_996 ec75964_876_1_114 ec75964_876_1_262 (nat_lit 297) (ec75964_876_1_987 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec75964_876_1_1346)) (ec75964_876_1_994 ec75964_876_1_54 ec75964_876_1_382 (nat_lit 128) (ec75964_876_1_988 ec75964_876_1_39 ec75964_876_1_54 ec75964_876_1_329 ec75964_876_1_1286)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_876_1_993 ec75964_876_1_758 ec75964_876_1_804 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_876_1_993 ec75964_876_1_682 Bool.false (nat_lit 593) (ec75964_876_1_997 ec75964_876_1_114 ec75964_876_1_666 ec75964_876_1_290 ec75964_876_1_496 (ec75964_876_1_988 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec75964_876_1_1346) (ec75964_876_1_987 ec75964_876_1_63 ec75964_876_1_666 ec75964_876_1_648 ec75964_876_1_986) ec75964_876_1_1028)) (ec75964_876_1_997 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec75964_876_1_666) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec75964_876_1_54) ec75964_876_1_579 ec75964_876_1_498 (ec75964_876_1_994 ec75964_876_1_666 ec75964_876_1_505 (nat_lit 594) (ec75964_876_1_988 ec75964_876_1_63 ec75964_876_1_666 ec75964_876_1_648 ec75964_876_1_986)) (ec75964_876_1_996 ec75964_876_1_54 ec75964_876_1_369 (nat_lit 256) (ec75964_876_1_987 ec75964_876_1_39 ec75964_876_1_54 ec75964_876_1_329 ec75964_876_1_1286)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1))))) (ec75964_876_1_897 ec75964_876_1_789 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_876_1_895 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_876_1_54) ec75964_876_1_53 ec75964_876_1_509 ec75964_876_1_508 (ec75964_876_1_896 ec75964_876_1_54 ec75964_876_1_339 (nat_lit 4) (ec75964_876_1_893 ec75964_876_1_2 ec75964_876_1_54 ec75964_876_1_410 ec75964_876_1_1243)) (ec75964_876_1_892 ec75964_876_1_91 ec75964_876_1_53 ec75964_876_1_649 ec75964_876_1_894) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))))) (ec75964_876_1_983 ec75964_876_1_929 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_876_1_974 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_876_1_113 ec75964_876_1_53) ec75964_876_1_57 ec75964_876_1_882 ec75964_876_1_472 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec75964_876_1_974 ec75964_876_1_113 ec75964_876_1_53 ec75964_876_1_595 ec75964_876_1_618 (ec75964_876_1_977 ec75964_876_1_55 ec75964_876_1_550 (nat_lit 4) (ec75964_876_1_975 ec75964_876_1_86 ec75964_876_1_55 ec75964_876_1_647 ec75964_876_1_1284)) (ec75964_876_1_975 ec75964_876_1_162 ec75964_876_1_53 ec75964_876_1_833 ec75964_876_1_971)) (ec75964_876_1_973 ec75964_876_1_12 ec75964_876_1_57 ec75964_876_1_351 ec75964_876_1_1348) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_876_1_1092 ec75964_876_1_733 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_876_1_1092 ec75964_876_1_57 ec75964_876_1_887 ec75964_876_1_474 ec75964_876_1_391 (ec75964_876_1_1091 ec75964_876_1_97 ec75964_876_1_57 ec75964_876_1_965 ec75964_876_1_1090) (ec75964_876_1_1093 ec75964_876_1_26 ec75964_876_1_887 ec75964_876_1_362 ec75964_876_1_1336) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec75964_876_1_885 Bool.false (nat_lit 10000) (nat_lit 1) ec75964_876_1_805)))

theorem ec75964_876_1_1437 :
    @LE.le Real Real.instLE ec75964_876_1_198 ec75964_876_1_891 :=
  ec75964_876_1_261 ec75964_876_1_1067 ec75964_876_1_982 ec75964_876_1_198 ec75964_876_1_891 ec75964_876_1_433 ec75964_876_1_491 (ec75964_876_1_1099 ec75964_876_1_114 ec75964_876_1_286 (nat_lit 425) (ec75964_876_1_1093 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec75964_876_1_1369)) (ec75964_876_1_1100 ec75964_876_1_887 ec75964_876_1_380 (nat_lit 32) (ec75964_876_1_1091 ec75964_876_1_26 ec75964_876_1_887 ec75964_876_1_362 ec75964_876_1_1336)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec75964_876_1_1436

theorem ec75964_876_1_1438 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1096 q p) (Nat.add ec75964_876_1_372 ec75964_876_1_573) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1102 q p ec75964_876_1_198 ec75964_876_1_891 ec75964_876_1_372 ec75964_876_1_573 (ec75964_876_1_1104 q p ec75964_876_1_114 ec75964_876_1_274 (nat_lit 425) (ec75964_876_1_1097 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec75964_876_1_1367 q p))) (ec75964_876_1_1103 q p ec75964_876_1_887 ec75964_876_1_525 (nat_lit 32) (ec75964_876_1_1094 q p ec75964_876_1_97 ec75964_876_1_887 (ec75964_876_1_661 q p) (ec75964_876_1_1101 q p))) ec75964_876_1_1437

theorem ec75964_876_1_1439 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1096 q p) ec75964_876_1_802 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1096 q p) (Nat.add ec75964_876_1_780 ec75964_876_1_802) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1096 q p) ec75964_876_1_780 ec75964_876_1_802 Bool.false Bool.false (ec75964_876_1_1438 q p)

theorem ec75964_876_1_1440 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1096 q p) (Nat.add ec75964_876_1_780 ec75964_876_1_802) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1439 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1096 q p) ec75964_876_1_733 Bool.false (nat_lit 31) (ec75964_876_1_1102 q p ec75964_876_1_887 (ec75964_876_1_96 q p) ec75964_876_1_474 ec75964_876_1_391 (ec75964_876_1_1097 q p ec75964_876_1_97 ec75964_876_1_887 (ec75964_876_1_661 q p) (ec75964_876_1_1101 q p)) (ec75964_876_1_1094 q p ec75964_876_1_26 (ec75964_876_1_96 q p) ec75964_876_1_362 (ec75964_876_1_1337 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec75964_876_1_885 (ec75964_876_1_23 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec75964_876_1_68 ec75964_876_1_960 (Nat.add ec75964_876_1_440 ec75964_876_1_637) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_885 (nat_lit 0) (ec75964_876_1_116 ec75964_876_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec75964_876_1_1010) (ec75964_876_1_1014 ec75964_876_1_16 ec75964_876_1_885 ec75964_876_1_388 ec75964_876_1_1004) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_876_1_1010 ec75964_876_1_440 ec75964_876_1_637 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_876_1_1010 ec75964_876_1_282 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec75964_876_1_1010 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec75964_876_1_1010) (ec75964_876_1_1012 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec75964_876_1_1296) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_876_1_1010 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec75964_876_1_114) ec75964_876_1_885 ec75964_876_1_281 ec75964_876_1_227 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec75964_876_1_1010 ec75964_876_1_114 ec75964_876_1_161 (nat_lit 10000) (ec75964_876_1_1014 (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec75964_876_1_1296)) (ec75964_876_1_1012 ec75964_876_1_16 ec75964_876_1_885 ec75964_876_1_388 ec75964_876_1_1004) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_876_1_885 ec75964_876_1_114 Bool.false (nat_lit 10000) (nat_lit 0) ec75964_876_1_805)))))))

theorem ec75964_876_1_1442 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec75964_876_1_198 (ec75964_876_1_149 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_261 (ec75964_876_1_1069 q p) ec75964_876_1_982 ec75964_876_1_198 (ec75964_876_1_149 q p) ec75964_876_1_433 ec75964_876_1_491 (ec75964_876_1_1103 q p ec75964_876_1_114 ec75964_876_1_286 (nat_lit 425) (ec75964_876_1_1094 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec75964_876_1_1367 q p))) (ec75964_876_1_1104 q p (ec75964_876_1_96 q p) ec75964_876_1_380 (nat_lit 32) (ec75964_876_1_1097 q p ec75964_876_1_26 (ec75964_876_1_96 q p) ec75964_876_1_362 (ec75964_876_1_1337 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec75964_876_1_1440 q p)

theorem ec75964_876_1_1444 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1002 q p) (Nat.add ec75964_876_1_340 ec75964_876_1_538) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_876_1_1002 q p) ec75964_876_1_198 (ec75964_876_1_149 q p) ec75964_876_1_340 ec75964_876_1_538 (ec75964_876_1_1031 q p ec75964_876_1_114 ec75964_876_1_259 (nat_lit 425) (ec75964_876_1_998 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec75964_876_1_1354 q p))) (ec75964_876_1_1036 q p (ec75964_876_1_96 q p) ec75964_876_1_490 (nat_lit 32) (ec75964_876_1_1009 q p ec75964_876_1_77 (ec75964_876_1_96 q p) (ec75964_876_1_888 q p) (ec75964_876_1_1005 q p))) (ec75964_876_1_1442 q p)

theorem ec75964_876_1_1445 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1016 q p) (Nat.add ec75964_876_1_352 ec75964_876_1_515) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_876_1_1016 q p) ec75964_876_1_198 (ec75964_876_1_149 q p) ec75964_876_1_352 ec75964_876_1_515 (ec75964_876_1_1038 q p ec75964_876_1_114 ec75964_876_1_269 (nat_lit 425) (ec75964_876_1_1003 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec75964_876_1_1350 q p))) (ec75964_876_1_1034 q p (ec75964_876_1_96 q p) ec75964_876_1_435 (nat_lit 32) (ec75964_876_1_999 q p ec75964_876_1_49 (ec75964_876_1_96 q p) ec75964_876_1_383 (ec75964_876_1_1294 q p))) (ec75964_876_1_1442 q p)

theorem ec75964_876_1_1446 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1002 q p) (Nat.mul (Nat.succ (nat_lit 3)) ec75964_876_1_788) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1030 q p ec75964_876_1_788 Bool.false (nat_lit 3) (ec75964_876_1_1444 q p)

theorem ec75964_876_1_1447 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1016 q p) (Nat.mul (Nat.succ (nat_lit 1)) ec75964_876_1_741) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1037 q p ec75964_876_1_741 Bool.false (nat_lit 1) (ec75964_876_1_1445 q p)

theorem ec75964_876_1_1449 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1002 q p) ec75964_876_1_821 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1002 q p) (Nat.add ec75964_876_1_820 ec75964_876_1_821) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1002 q p) ec75964_876_1_820 ec75964_876_1_821 Bool.false Bool.false (ec75964_876_1_1446 q p)

theorem ec75964_876_1_1450 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1016 q p) ec75964_876_1_829 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1016 q p) (Nat.add ec75964_876_1_798 ec75964_876_1_829) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1016 q p) ec75964_876_1_798 ec75964_876_1_829 Bool.false Bool.false (ec75964_876_1_1447 q p)

theorem ec75964_876_1_1452 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1002 q p) (Nat.add ec75964_876_1_820 ec75964_876_1_821) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1449 q p (ec75964_876_1_1030 q p ec75964_876_1_784 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1002 q p) (ec75964_876_1_137 q p) (ec75964_876_1_667 q p) ec75964_876_1_539 ec75964_876_1_431 (ec75964_876_1_1031 q p (ec75964_876_1_96 q p) ec75964_876_1_468 (nat_lit 4) (ec75964_876_1_998 q p ec75964_876_1_77 (ec75964_876_1_96 q p) (ec75964_876_1_888 q p) (ec75964_876_1_1005 q p))) (ec75964_876_1_1009 q p ec75964_876_1_15 (ec75964_876_1_667 q p) ec75964_876_1_371 (ec75964_876_1_1291 q p)) (ec75964_876_1_537 q p)))

theorem ec75964_876_1_1453 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1016 q p) (Nat.add ec75964_876_1_798 ec75964_876_1_829) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1450 q p (ec75964_876_1_1037 q p ec75964_876_1_775 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1016 q p) (ec75964_876_1_145 q p) (ec75964_876_1_668 q p) ec75964_876_1_469 ec75964_876_1_485 (ec75964_876_1_1038 q p (ec75964_876_1_96 q p) ec75964_876_1_357 (nat_lit 2) (ec75964_876_1_1003 q p ec75964_876_1_49 (ec75964_876_1_96 q p) ec75964_876_1_383 (ec75964_876_1_1294 q p))) (ec75964_876_1_999 q p ec75964_876_1_73 (ec75964_876_1_668 q p) (ec75964_876_1_660 q p) (ec75964_876_1_1015 q p)) (ec75964_876_1_536 q p)))

theorem ec75964_876_1_1454 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec75964_876_1_198 (ec75964_876_1_713 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3784) ec75964_876_1_132 (ec75964_876_1_937 q p) (Nat.add ec75964_876_1_798 ec75964_876_1_829) ec75964_876_1_198 (ec75964_876_1_713 q p) (Nat.mul (nat_lit 425) ec75964_876_1_237) (Nat.mul (nat_lit 16) ec75964_876_1_504) (ec75964_876_1_1034 q p ec75964_876_1_114 ec75964_876_1_237 (nat_lit 425) (ec75964_876_1_999 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec75964_876_1_1350 q p))) (ec75964_876_1_1038 q p (ec75964_876_1_668 q p) ec75964_876_1_504 (nat_lit 16) (ec75964_876_1_1003 q p ec75964_876_1_73 (ec75964_876_1_668 q p) (ec75964_876_1_660 q p) (ec75964_876_1_1015 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec75964_876_1_1453 q p)

theorem ec75964_876_1_1455 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec75964_876_1_198 (ec75964_876_1_714 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7440) ec75964_876_1_152 (ec75964_876_1_936 q p) (Nat.add ec75964_876_1_820 ec75964_876_1_821) ec75964_876_1_198 (ec75964_876_1_714 q p) (Nat.mul (nat_lit 425) ec75964_876_1_251) (Nat.mul (nat_lit 8) ec75964_876_1_343) (ec75964_876_1_1036 q p ec75964_876_1_114 ec75964_876_1_251 (nat_lit 425) (ec75964_876_1_1009 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec75964_876_1_1354 q p))) (ec75964_876_1_1031 q p (ec75964_876_1_667 q p) ec75964_876_1_343 (nat_lit 8) (ec75964_876_1_998 q p ec75964_876_1_15 (ec75964_876_1_667 q p) ec75964_876_1_371 (ec75964_876_1_1291 q p))) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (ec75964_876_1_1452 q p)

theorem ec75964_876_1_1456 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1126 q p) (Nat.add ec75964_876_1_377 ec75964_876_1_540) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_876_1_1126 q p) ec75964_876_1_198 (ec75964_876_1_713 q p) ec75964_876_1_377 ec75964_876_1_540 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1126 q p) ec75964_876_1_114 ec75964_876_1_230 (nat_lit 425) (ec75964_876_1_1109 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) (ec75964_876_1_1372 q p))) (ec75964_876_1_1133 q p (ec75964_876_1_668 q p) ec75964_876_1_479 (nat_lit 16) (ec75964_876_1_1124 q p ec75964_876_1_95 (ec75964_876_1_668 q p) (ec75964_876_1_904 q p) (ec75964_876_1_1112 q p))) (ec75964_876_1_1454 q p)

theorem ec75964_876_1_1457 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1110 q p) (Nat.add ec75964_876_1_327 ec75964_876_1_572) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_876_1_1110 q p) ec75964_876_1_198 (ec75964_876_1_714 q p) ec75964_876_1_327 ec75964_876_1_572 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1110 q p) ec75964_876_1_114 ec75964_876_1_233 (nat_lit 425) (ec75964_876_1_1116 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec75964_876_1_1373 q p))) (ec75964_876_1_1132 q p (ec75964_876_1_667 q p) ec75964_876_1_495 (nat_lit 8) (ec75964_876_1_1108 q p ec75964_876_1_92 (ec75964_876_1_667 q p) (ec75964_876_1_905 q p) (ec75964_876_1_1120 q p))) (ec75964_876_1_1455 q p)

theorem ec75964_876_1_1458 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1126 q p) ec75964_876_1_797 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1126 q p) (Nat.add ec75964_876_1_785 ec75964_876_1_797) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1126 q p) ec75964_876_1_785 ec75964_876_1_797 Bool.false Bool.false (ec75964_876_1_1456 q p)

theorem ec75964_876_1_1459 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1110 q p) ec75964_876_1_794 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1110 q p) (Nat.add ec75964_876_1_765 ec75964_876_1_794) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1110 q p) ec75964_876_1_765 ec75964_876_1_794 Bool.false Bool.false (ec75964_876_1_1457 q p)

theorem ec75964_876_1_1460 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1126 q p) (Nat.add ec75964_876_1_785 ec75964_876_1_797) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1458 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1126 q p) ec75964_876_1_753 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_876_1_1126 q p) (ec75964_876_1_754 q p) (ec75964_876_1_691 q p) ec75964_876_1_394 ec75964_876_1_460 (ec75964_876_1_1109 q p ec75964_876_1_11 (ec75964_876_1_754 q p) ec75964_876_1_345 (ec75964_876_1_1344 q p)) (ec75964_876_1_1109 q p ec75964_876_1_95 (ec75964_876_1_668 q p) (ec75964_876_1_904 q p) (ec75964_876_1_1112 q p)) (ec75964_876_1_670 q p)))

theorem ec75964_876_1_1461 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1110 q p) (Nat.add ec75964_876_1_765 ec75964_876_1_794) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1459 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1110 q p) ec75964_876_1_735 Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_876_1_1110 q p) (ec75964_876_1_718 q p) (ec75964_876_1_692 q p) ec75964_876_1_437 ec75964_876_1_457 (ec75964_876_1_1116 q p ec75964_876_1_5 (ec75964_876_1_718 q p) ec75964_876_1_430 (ec75964_876_1_1345 q p)) (ec75964_876_1_1116 q p ec75964_876_1_92 (ec75964_876_1_667 q p) (ec75964_876_1_905 q p) (ec75964_876_1_1120 q p)) (ec75964_876_1_671 q p)))

theorem ec75964_876_1_1462 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec75964_876_1_769 q p) ec75964_876_1_272 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1828) ec75964_876_1_126 (ec75964_876_1_1080 q p) (Nat.add ec75964_876_1_785 ec75964_876_1_797) (ec75964_876_1_769 q p) ec75964_876_1_272 (Nat.mul (nat_lit 16) ec75964_876_1_336) ec75964_876_1_320 (ec75964_876_1_1133 q p (ec75964_876_1_754 q p) ec75964_876_1_336 (nat_lit 16) (ec75964_876_1_1124 q p ec75964_876_1_11 (ec75964_876_1_754 q p) ec75964_876_1_345 (ec75964_876_1_1344 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1126 q p) ec75964_876_1_198 ec75964_876_1_320 (ec75964_876_1_1133 q p ec75964_876_1_114 ec75964_876_1_245 (nat_lit 425) (ec75964_876_1_1124 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) (ec75964_876_1_1372 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec75964_876_1_1460 q p)

theorem ec75964_876_1_1463 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec75964_876_1_783 q p) ec75964_876_1_272 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1764) ec75964_876_1_124 (ec75964_876_1_1083 q p) (Nat.add ec75964_876_1_765 ec75964_876_1_794) (ec75964_876_1_783 q p) ec75964_876_1_272 (Nat.mul (nat_lit 8) ec75964_876_1_436) ec75964_876_1_321 (ec75964_876_1_1132 q p (ec75964_876_1_718 q p) ec75964_876_1_436 (nat_lit 8) (ec75964_876_1_1108 q p ec75964_876_1_5 (ec75964_876_1_718 q p) ec75964_876_1_430 (ec75964_876_1_1345 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1110 q p) ec75964_876_1_198 ec75964_876_1_321 (ec75964_876_1_1132 q p ec75964_876_1_114 ec75964_876_1_228 (nat_lit 425) (ec75964_876_1_1108 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec75964_876_1_1373 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec75964_876_1_1461 q p)

theorem ec75964_876_1_1464 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1175 q p) (Nat.add ec75964_876_1_634 ec75964_876_1_448) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1220 q p (ec75964_876_1_769 q p) ec75964_876_1_272 ec75964_876_1_634 ec75964_876_1_448 (ec75964_876_1_1211 q p (ec75964_876_1_754 q p) ec75964_876_1_608 (nat_lit 16) (ec75964_876_1_1185 q p ec75964_876_1_146 (ec75964_876_1_754 q p) ec75964_876_1_953 (ec75964_876_1_1176 q p))) (ec75964_876_1_1211 q p ec75964_876_1_114 ec75964_876_1_400 (nat_lit 425) (ec75964_876_1_1185 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3492)) (ec75964_876_1_1395 q p))) (ec75964_876_1_1462 q p)

theorem ec75964_876_1_1465 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1175 q p) ec75964_876_1_822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1175 q p) (Nat.add ec75964_876_1_858 ec75964_876_1_822) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1202 q p ec75964_876_1_858 ec75964_876_1_822 Bool.false Bool.false (ec75964_876_1_1464 q p)

theorem ec75964_876_1_1466 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1181 q p) (Nat.add ec75964_876_1_604 ec75964_876_1_503) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1219 q p (ec75964_876_1_783 q p) ec75964_876_1_272 ec75964_876_1_604 ec75964_876_1_503 (ec75964_876_1_1205 q p (ec75964_876_1_718 q p) ec75964_876_1_561 (nat_lit 8) (ec75964_876_1_1177 q p ec75964_876_1_94 (ec75964_876_1_718 q p) ec75964_876_1_705 (ec75964_876_1_1363 q p))) (ec75964_876_1_1205 q p ec75964_876_1_114 ec75964_876_1_334 (nat_lit 425) (ec75964_876_1_1177 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460)) (ec75964_876_1_1396 q p))) (ec75964_876_1_1463 q p)

theorem ec75964_876_1_1467 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1181 q p) ec75964_876_1_850 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1181 q p) (Nat.add ec75964_876_1_838 ec75964_876_1_850) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1203 q p ec75964_876_1_838 ec75964_876_1_850 Bool.false Bool.false (ec75964_876_1_1466 q p)

theorem ec75964_876_1_1468 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1175 q p) (Nat.add ec75964_876_1_858 ec75964_876_1_822) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1465 q p (ec75964_876_1_1201 q p ec75964_876_1_771 Bool.false (nat_lit 415) (ec75964_876_1_1220 q p ec75964_876_1_666 ec75964_876_1_114 ec75964_876_1_582 ec75964_876_1_322 (ec75964_876_1_1185 q p ec75964_876_1_72 ec75964_876_1_666 ec75964_876_1_707 (ec75964_876_1_1360 q p)) (ec75964_876_1_1403 q p) ec75964_876_1_1033))

theorem ec75964_876_1_1469 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1181 q p) (Nat.add ec75964_876_1_838 ec75964_876_1_850) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1467 q p (ec75964_876_1_1206 q p ec75964_876_1_809 Bool.false (nat_lit 423) (ec75964_876_1_1219 q p ec75964_876_1_666 ec75964_876_1_114 ec75964_876_1_614 ec75964_876_1_392 (ec75964_876_1_1177 q p ec75964_876_1_153 ec75964_876_1_666 (ec75964_876_1_978 q p) (ec75964_876_1_1184 q p)) (ec75964_876_1_1405 q p) ec75964_876_1_1033))

theorem ec75964_876_1_1470 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1175 q p) ec75964_876_1_881 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1175 q p) (Nat.add ec75964_876_1_1061 ec75964_876_1_881) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1202 q p ec75964_876_1_1061 ec75964_876_1_881 Bool.false Bool.true (ec75964_876_1_1468 q p)

theorem ec75964_876_1_1471 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1181 q p) ec75964_876_1_851 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1181 q p) (Nat.add ec75964_876_1_1062 ec75964_876_1_851) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1203 q p ec75964_876_1_1062 ec75964_876_1_851 Bool.false Bool.true (ec75964_876_1_1469 q p)

theorem ec75964_876_1_1472 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1181 q p) (Nat.add ec75964_876_1_1062 ec75964_876_1_851) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1471 q p (ec75964_876_1_1203 q p ec75964_876_1_624 ec75964_876_1_466 Bool.false Bool.true (ec75964_876_1_1206 q p ec75964_876_1_586 Bool.false (nat_lit 7) (ec75964_876_1_1219 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_219 (nat_lit 0) ec75964_876_1_462 (ec75964_876_1_1204 q p) (ec75964_876_1_1198 q p ec75964_876_1_13 ec75964_876_1_219 ec75964_876_1_386 (ec75964_876_1_1386 q p)) ec75964_876_1_442)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1181 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_392 (ec75964_876_1_1204 q p) (ec75964_876_1_1405 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec75964_876_1_1473 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1175 q p) (Nat.add ec75964_876_1_1061 ec75964_876_1_881) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1470 q p (ec75964_876_1_1202 q p ec75964_876_1_626 ec75964_876_1_589 Bool.false Bool.true (ec75964_876_1_1201 q p ec75964_876_1_580 Bool.false (nat_lit 15) (ec75964_876_1_1220 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_219 (nat_lit 0) ec75964_876_1_482 (ec75964_876_1_1221 q p) (ec75964_876_1_1192 q p ec75964_876_1_31 ec75964_876_1_219 ec75964_876_1_360 (ec75964_876_1_1384 q p)) ec75964_876_1_442)) (ec75964_876_1_1201 q p ec75964_876_1_526 Bool.true (nat_lit 8) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1175 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_322 (ec75964_876_1_1221 q p) (ec75964_876_1_1403 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

theorem ec75964_876_1_1474 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec75964_876_1_930 q p) ec75964_876_1_219 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3460) ec75964_876_1_279 (ec75964_876_1_1158 q p) (Nat.add ec75964_876_1_1062 ec75964_876_1_851) (ec75964_876_1_930 q p) ec75964_876_1_219 (Nat.add ec75964_876_1_566 ec75964_876_1_639) (ec75964_876_1_305 ec75964_876_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_876_1_1181 q p) (ec75964_876_1_718 q p) ec75964_876_1_697 ec75964_876_1_566 ec75964_876_1_639 (ec75964_876_1_1198 q p ec75964_876_1_94 (ec75964_876_1_718 q p) ec75964_876_1_705 (ec75964_876_1_1363 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1181 q p) ec75964_876_1_666 ec75964_876_1_603 (nat_lit 53) (ec75964_876_1_1198 q p ec75964_876_1_153 ec75964_876_1_666 (ec75964_876_1_978 q p) (ec75964_876_1_1184 q p)))) (ec75964_876_1_1177 q p ec75964_876_1_13 ec75964_876_1_219 ec75964_876_1_386 (ec75964_876_1_1386 q p)) (nat_lit 7) (@Eq.refl Bool Bool.true) (ec75964_876_1_1472 q p)

theorem ec75964_876_1_1475 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec75964_876_1_924 q p) ec75964_876_1_219 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3492) ec75964_876_1_263 (ec75964_876_1_1159 q p) (Nat.add ec75964_876_1_1061 ec75964_876_1_881) (ec75964_876_1_924 q p) ec75964_876_1_219 (Nat.add ec75964_876_1_615 ec75964_876_1_617) (ec75964_876_1_302 ec75964_876_1_31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_876_1_1175 q p) (ec75964_876_1_754 q p) ec75964_876_1_678 ec75964_876_1_615 ec75964_876_1_617 (ec75964_876_1_1192 q p ec75964_876_1_146 (ec75964_876_1_754 q p) ec75964_876_1_953 (ec75964_876_1_1176 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1175 q p) ec75964_876_1_666 ec75964_876_1_588 (nat_lit 26) (ec75964_876_1_1192 q p ec75964_876_1_72 ec75964_876_1_666 ec75964_876_1_707 (ec75964_876_1_1360 q p)))) (ec75964_876_1_1185 q p ec75964_876_1_31 ec75964_876_1_219 ec75964_876_1_360 (ec75964_876_1_1384 q p)) (nat_lit 15) (@Eq.refl Bool Bool.true) (ec75964_876_1_1473 q p)

theorem ec75964_876_1_1476 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), ec75964_876_1_123 (ec75964_876_1_731 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec75964_876_1_123 (ec75964_876_1_731 q p)) ec75964_876_1_219 (ec75964_876_1_930 q p) (ec75964_876_1_58 (nat_lit 53) ec75964_876_1_114 (ec75964_876_1_688 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec75964_876_1_1474 q p)

theorem ec75964_876_1_1477 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), ec75964_876_1_123 (ec75964_876_1_739 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec75964_876_1_123 (ec75964_876_1_739 q p)) ec75964_876_1_219 (ec75964_876_1_924 q p) (ec75964_876_1_58 (nat_lit 26) ec75964_876_1_114 (ec75964_876_1_693 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec75964_876_1_1475 q p)

theorem ec75964_876_1_1478 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec75964_876_1_731 q p) ec75964_876_1_114 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_164 (ec75964_876_1_731 q p) (ec75964_876_1_1476 q p)

theorem ec75964_876_1_1479 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec75964_876_1_739 q p) ec75964_876_1_114 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_164 (ec75964_876_1_739 q p) (ec75964_876_1_1477 q p)

theorem ec75964_876_1_1480 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1228 q p) (Nat.add ec75964_876_1_544 ec75964_876_1_277) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1239 q p (ec75964_876_1_739 q p) ec75964_876_1_114 ec75964_876_1_544 ec75964_876_1_277 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1228 q p) (ec75964_876_1_693 q p) ec75964_876_1_480 (nat_lit 67108864) (ec75964_876_1_1237 q p ec75964_876_1_100 (ec75964_876_1_693 q p) (ec75964_876_1_1072 q p) (ec75964_876_1_1231 q p))) (ec75964_876_1_1226 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 536870916)) (ec75964_876_1_1390 q p)) (ec75964_876_1_1479 q p)

theorem ec75964_876_1_1481 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1228 q p) ec75964_876_1_801 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1228 q p) (Nat.add ec75964_876_1_742 ec75964_876_1_801) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1228 q p) ec75964_876_1_742 ec75964_876_1_801 Bool.true Bool.true (ec75964_876_1_1480 q p)

theorem ec75964_876_1_1482 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1263 q p) (Nat.add ec75964_876_1_630 ec75964_876_1_335) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1279 q p (ec75964_876_1_731 q p) ec75964_876_1_114 ec75964_876_1_630 ec75964_876_1_335 (ec75964_876_1_1269 q p (ec75964_876_1_688 q p) ec75964_876_1_596 (nat_lit 9007199254740992) (ec75964_876_1_1258 q p ec75964_876_1_119 (ec75964_876_1_688 q p) (ec75964_876_1_1170 q p) (ec75964_876_1_1253 q p))) (ec75964_876_1_1415 q p) (ec75964_876_1_1478 q p)

theorem ec75964_876_1_1483 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1263 q p) (Nat.mul (Nat.succ (nat_lit 67108863)) ec75964_876_1_839) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1276 q p ec75964_876_1_839 Bool.true (nat_lit 67108863) (ec75964_876_1_1482 q p)

theorem ec75964_876_1_1484 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1263 q p) ec75964_876_1_1135 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1263 q p) (Nat.add ec75964_876_1_874 ec75964_876_1_1135) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_876_1_1277 q p ec75964_876_1_874 ec75964_876_1_1135 Bool.true Bool.true (ec75964_876_1_1483 q p)

theorem ec75964_876_1_1779 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) → @LT.lt Real Real.instLT ec75964_876_1_174 (ec75964_876_1_1518 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec75964_876_1_174 (ec75964_876_1_1533 q p) (ec75964_876_1_1518 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 108) ec75964_876_1_163 (ec75964_876_1_908 q p) (Nat.add ec75964_876_1_694 ec75964_876_1_752) ec75964_876_1_174 (ec75964_876_1_1533 q p) (Nat.mul (nat_lit 25) ec75964_876_1_283) (ec75964_876_1_184 ec75964_876_1_81) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1597 q p) ec75964_876_1_114 ec75964_876_1_283 (nat_lit 25) (ec75964_876_1_1698 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) (ec75964_876_1_1759 q p))) (ec75964_876_1_1515 q p ec75964_876_1_81 (ec75964_876_1_1533 q p) (ec75964_876_1_1699 q p) (ec75964_876_1_1662 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1597 q p) ec75964_876_1_694 ec75964_876_1_752 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1597 q p) (ec75964_876_1_1746 q p) ec75964_876_1_297 ec75964_876_1_376 ec75964_876_1_365 (ec75964_876_1_1515 q p ec75964_876_1_44 (ec75964_876_1_1746 q p) ec75964_876_1_384 (ec75964_876_1_1695 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1597 q p) ec75964_876_1_114 ec75964_876_1_295 (nat_lit 25) (ec75964_876_1_1515 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 108)) (ec75964_876_1_1759 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 208) ec75964_876_1_273 (ec75964_876_1_1087 q p) (Nat.add ec75964_876_1_574 ec75964_876_1_1131) (ec75964_876_1_1746 q p) ec75964_876_1_297 (ec75964_876_1_300 ec75964_876_1_142) ec75964_876_1_461 (ec75964_876_1_1513 q p ec75964_876_1_142 (ec75964_876_1_1746 q p) ec75964_876_1_957 (ec75964_876_1_1696 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1742 q p) ec75964_876_1_174 ec75964_876_1_461 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1742 q p) ec75964_876_1_114 ec75964_876_1_416 (nat_lit 25) (ec75964_876_1_1513 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 208)) (ec75964_876_1_1658 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_876_1_1764 q p ec75964_876_1_574 ec75964_876_1_1131 Bool.false Bool.true (ec75964_876_1_1623 q p ec75964_876_1_219 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_467 (nat_lit 0) (ec75964_876_1_1554 q p ec75964_876_1_47 ec75964_876_1_219 ec75964_876_1_346 (ec75964_876_1_1689 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec75964_876_1_1742 q p)) ec75964_876_1_438) (ec75964_876_1_1764 q p ec75964_876_1_828 ec75964_876_1_932 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1742 q p) ec75964_876_1_767 Bool.false (nat_lit 24) (ec75964_876_1_1623 q p ec75964_876_1_114 ec75964_876_1_666 ec75964_876_1_417 ec75964_876_1_564 (ec75964_876_1_1554 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 208)) (ec75964_876_1_1658 q p)) (ec75964_876_1_1513 q p ec75964_876_1_90 ec75964_876_1_666 ec75964_876_1_708 (ec75964_876_1_1558 q p)) ec75964_876_1_1028)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1742 q p) (ec75964_876_1_1644 q p ec75964_876_1_677) ec75964_876_1_219 ec75964_876_1_879 ec75964_876_1_499 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_876_1_1742 q p) (ec75964_876_1_1746 q p) ec75964_876_1_677 ec75964_876_1_612 ec75964_876_1_600 (ec75964_876_1_1554 q p ec75964_876_1_142 (ec75964_876_1_1746 q p) ec75964_876_1_957 (ec75964_876_1_1696 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1742 q p) ec75964_876_1_666 ec75964_876_1_565 (nat_lit 25) (ec75964_876_1_1554 q p ec75964_876_1_90 ec75964_876_1_666 ec75964_876_1_708 (ec75964_876_1_1558 q p)))) (ec75964_876_1_1513 q p ec75964_876_1_47 ec75964_876_1_219 ec75964_876_1_346 (ec75964_876_1_1689 q p)) (ec75964_876_1_56 (nat_lit 25) (nat_lit 0) (ec75964_876_1_1569 q p) ec75964_876_1_114 (ec75964_876_1_1501 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1208925855643426193670144) ec75964_876_1_64 (ec75964_876_1_732 q p) (Nat.add ec75964_876_1_710 ec75964_876_1_530) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 33554432) (ec75964_876_1_1569 q p)) ec75964_876_1_114 (Nat.mul (nat_lit 33554432) ec75964_876_1_120) (ec75964_876_1_107 ec75964_876_1_37) (ec75964_876_1_1547 q p (ec75964_876_1_1569 q p) ec75964_876_1_120 (nat_lit 33554432) (ec75964_876_1_847 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925855643426193670144)) (ec75964_876_1_1686 q p))) (ec75964_876_1_1726 q p ec75964_876_1_37 ec75964_876_1_114 (ec75964_876_1_534 q p) (ec75964_876_1_854 q p)) (nat_lit 9007199254740991) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1649 q p) ec75964_876_1_710 ec75964_876_1_530 Bool.true Bool.true (ec75964_876_1_1516 q p ec75964_876_1_656 Bool.true (nat_lit 33554431) (ec75964_876_1_1667 q p (ec75964_876_1_1713 q p) ec75964_876_1_197 ec75964_876_1_257 ec75964_876_1_324 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1649 q p) (ec75964_876_1_1569 q p) ec75964_876_1_144 (nat_lit 9007199254740992) (ec75964_876_1_1726 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925855643426193670144)) (ec75964_876_1_1686 q p))) (ec75964_876_1_1547 q p ec75964_876_1_114 ec75964_876_1_271 (nat_lit 134217729) (ec75964_876_1_1505 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 72057594574798852) ec75964_876_1_151 (ec75964_876_1_968 q p) (Nat.add ec75964_876_1_814 ec75964_876_1_759) (ec75964_876_1_1713 q p) ec75964_876_1_197 (Nat.mul (nat_lit 9007199254740992) ec75964_876_1_240) (Nat.mul (nat_lit 134217729) ec75964_876_1_342) (ec75964_876_1_1760 q p (ec75964_876_1_1569 q p) ec75964_876_1_240 (nat_lit 9007199254740992) (ec75964_876_1_1646 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72057594574798852)) (ec75964_876_1_1598 q p))) (ec75964_876_1_1775 q p ec75964_876_1_114 ec75964_876_1_342 (nat_lit 134217729) (ec75964_876_1_1637 q p ec75964_876_1_34 ec75964_876_1_114 (ec75964_876_1_1763 q p) (ec75964_876_1_1578 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1522 q p) ec75964_876_1_814 ec75964_876_1_759 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1522 q p) (ec75964_876_1_1590 q p) ec75964_876_1_197 ec75964_876_1_571 ec75964_876_1_456 (ec75964_876_1_1775 q p (ec75964_876_1_1629 q p) ec75964_876_1_451 (nat_lit 9007199254740992) (ec75964_876_1_1637 q p ec75964_876_1_69 (ec75964_876_1_1629 q p) (ec75964_876_1_1586 q p) (ec75964_876_1_1715 q p))) (ec75964_876_1_1760 q p ec75964_876_1_114 ec75964_876_1_326 (nat_lit 134217729) (ec75964_876_1_1646 q p ec75964_876_1_34 ec75964_876_1_114 (ec75964_876_1_1763 q p) (ec75964_876_1_1578 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 7253554953716572335636480) ec75964_876_1_292 (ec75964_876_1_1249 q p) (Nat.add ec75964_876_1_874 ec75964_876_1_1135) (ec75964_876_1_1590 q p) ec75964_876_1_197 (Nat.mul (nat_lit 9007199254740992) ec75964_876_1_575) (Nat.mul (nat_lit 134217729) ec75964_876_1_426) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1771 q p) (ec75964_876_1_1629 q p) ec75964_876_1_575 (nat_lit 9007199254740992) (ec75964_876_1_1661 q p ec75964_876_1_102 (ec75964_876_1_1629 q p) (ec75964_876_1_1568 q p) (ec75964_876_1_1719 q p))) (ec75964_876_1_1635 q p ec75964_876_1_114 ec75964_876_1_426 (nat_lit 134217729) (ec75964_876_1_1576 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7253554953716572335636480)) (ec75964_876_1_1409 q p))) (nat_lit 67108863) (@Eq.refl Bool Bool.true) (ec75964_876_1_1484 q p (ec75964_876_1_1277 q p ec75964_876_1_823 ec75964_876_1_940 Bool.true Bool.false (ec75964_876_1_1749 q p ec75964_876_1_772 Bool.true (nat_lit 9007199254740991) (ec75964_876_1_1279 q p (ec75964_876_1_1587 q p) ec75964_876_1_114 ec75964_876_1_557 ec75964_876_1_335 (ec75964_876_1_1635 q p (ec75964_876_1_1765 q p) ec75964_876_1_501 (nat_lit 67108864) (ec75964_876_1_1576 q p ec75964_876_1_6 (ec75964_876_1_1765 q p) ec75964_876_1_427 (ec75964_876_1_1748 q p))) (ec75964_876_1_1415 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 536870916) ec75964_876_1_122 (ec75964_876_1_1186 q p) (Nat.add ec75964_876_1_742 ec75964_876_1_801) (ec75964_876_1_1587 q p) ec75964_876_1_114 (Nat.mul (nat_lit 67108864) ec75964_876_1_348) (ec75964_876_1_216 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1738 q p) (ec75964_876_1_1765 q p) ec75964_876_1_348 (nat_lit 67108864) (ec75964_876_1_1708 q p ec75964_876_1_3 (ec75964_876_1_1765 q p) ec75964_876_1_323 (ec75964_876_1_1773 q p))) (ec75964_876_1_1753 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 536870916)) (ec75964_876_1_1390 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_876_1_1481 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1738 q p) ec75964_876_1_724 Bool.true (nat_lit 67108863) (ec75964_876_1_1239 q p (ec75964_876_1_1765 q p) (ec75964_876_1_1691 q p) ec75964_876_1_393 ec75964_876_1_511 (ec75964_876_1_1753 q p ec75964_876_1_3 (ec75964_876_1_1765 q p) ec75964_876_1_323 (ec75964_876_1_1773 q p)) (ec75964_876_1_1708 q p ec75964_876_1_100 (ec75964_876_1_1691 q p) (ec75964_876_1_1072 q p) (ec75964_876_1_1231 q p)) (ec75964_876_1_1778 q p h))))))) (ec75964_876_1_1749 q p ec75964_876_1_920 Bool.false (nat_lit 604462909807314587353087) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1771 q p) (ec75964_876_1_1624 q p) (ec75964_876_1_1765 q p) ec75964_876_1_873 ec75964_876_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_876_1_1771 q p) (ec75964_876_1_1629 q p) (ec75964_876_1_1555 q p) ec75964_876_1_559 ec75964_876_1_593 (ec75964_876_1_1576 q p ec75964_876_1_102 (ec75964_876_1_1629 q p) (ec75964_876_1_1568 q p) (ec75964_876_1_1719 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1771 q p) (ec75964_876_1_1751 q p) ec75964_876_1_593 (ec75964_876_1_1661 q p ec75964_876_1_119 (ec75964_876_1_1751 q p) (ec75964_876_1_1170 q p) (ec75964_876_1_1253 q p)))) (ec75964_876_1_1661 q p ec75964_876_1_6 (ec75964_876_1_1765 q p) ec75964_876_1_427 (ec75964_876_1_1748 q p)) (ec75964_876_1_1675 q p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1522 q p) ec75964_876_1_672 Bool.false (nat_lit 9007199254740991) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1522 q p) (ec75964_876_1_1569 q p) (ec75964_876_1_1629 q p) ec75964_876_1_264 ec75964_876_1_506 (ec75964_876_1_1637 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 72057594574798852)) (ec75964_876_1_1598 q p)) (ec75964_876_1_1646 q p ec75964_876_1_69 (ec75964_876_1_1629 q p) (ec75964_876_1_1586 q p) (ec75964_876_1_1715 q p)) (ec75964_876_1_1672 q p))))))) (ec75964_876_1_1516 q p ec75964_876_1_429 Bool.true (nat_lit 4503599593816063) (ec75964_876_1_1667 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_876_1_1649 q p)) (ec75964_876_1_1505 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1597 q p) (ec75964_876_1_1692 q p) (ec75964_876_1_1746 q p) ec75964_876_1_483 ec75964_876_1_325 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1597 q p) (ec75964_876_1_1533 q p) ec75964_876_1_483 (ec75964_876_1_1698 q p ec75964_876_1_81 (ec75964_876_1_1533 q p) (ec75964_876_1_1699 q p) (ec75964_876_1_1662 q p))) (ec75964_876_1_1698 q p ec75964_876_1_44 (ec75964_876_1_1746 q p) ec75964_876_1_384 (ec75964_876_1_1695 q p)) (ec75964_876_1_1723 q p)))) (ec75964_876_1_1549 q p)

theorem ec75964_876_1_1780 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) → @LT.lt Real Real.instLT (ec75964_876_1_1574 q p) ec75964_876_1_114 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p))) ↦ ec75964_876_1_164 (ec75964_876_1_1574 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec75964_876_1_123 (ec75964_876_1_1574 q p)) ec75964_876_1_219 (ec75964_876_1_1720 q p) (ec75964_876_1_439 (ec75964_876_1_1751 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 664) ec75964_876_1_260 (ec75964_876_1_1160 q p) (Nat.add ec75964_876_1_1042 ec75964_876_1_848) (ec75964_876_1_1720 q p) ec75964_876_1_219 (Nat.add ec75964_876_1_581 ec75964_876_1_632) (ec75964_876_1_317 ec75964_876_1_42) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_876_1_1531 q p) (ec75964_876_1_1666 q p) ec75964_876_1_689 ec75964_876_1_581 ec75964_876_1_632 (ec75964_876_1_1641 q p ec75964_876_1_82 (ec75964_876_1_1666 q p) ec75964_876_1_701 (ec75964_876_1_1739 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1531 q p) ec75964_876_1_666 ec75964_876_1_598 (nat_lit 64) (ec75964_876_1_1641 q p ec75964_876_1_130 ec75964_876_1_666 (ec75964_876_1_1659 q p) (ec75964_876_1_1609 q p)))) (ec75964_876_1_1593 q p ec75964_876_1_42 ec75964_876_1_219 ec75964_876_1_356 (ec75964_876_1_1777 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_876_1_1611 q p ec75964_876_1_1042 ec75964_876_1_848 Bool.true Bool.true (ec75964_876_1_1611 q p ec75964_876_1_812 ec75964_876_1_853 Bool.true Bool.false (ec75964_876_1_1656 q p (ec75964_876_1_1666 q p) ec75964_876_1_293 ec75964_876_1_555 ec75964_876_1_493 (ec75964_876_1_1593 q p ec75964_876_1_82 (ec75964_876_1_1666 q p) ec75964_876_1_701 (ec75964_876_1_1739 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1531 q p) ec75964_876_1_114 ec75964_876_1_379 (nat_lit 100) (ec75964_876_1_1593 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 664)) (ec75964_876_1_1397 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 408) ec75964_876_1_158 (ec75964_876_1_1085 q p) (Nat.add ec75964_876_1_720 ec75964_876_1_721) (ec75964_876_1_1666 q p) ec75964_876_1_293 (ec75964_876_1_200 ec75964_876_1_17) ec75964_876_1_374 (ec75964_876_1_1618 q p ec75964_876_1_17 (ec75964_876_1_1666 q p) ec75964_876_1_422 (ec75964_876_1_1670 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1718 q p) ec75964_876_1_190 ec75964_876_1_374 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1718 q p) ec75964_876_1_114 ec75964_876_1_294 (nat_lit 100) (ec75964_876_1_1618 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 408)) (ec75964_876_1_1620 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1718 q p) ec75964_876_1_720 ec75964_876_1_721 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1718 q p) ec75964_876_1_190 (ec75964_876_1_1580 q p) ec75964_876_1_418 ec75964_876_1_470 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1718 q p) ec75964_876_1_114 ec75964_876_1_226 (nat_lit 100) (ec75964_876_1_1722 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 408)) (ec75964_876_1_1620 q p))) (ec75964_876_1_1618 q p ec75964_876_1_71 (ec75964_876_1_1580 q p) (ec75964_876_1_1526 q p) (ec75964_876_1_1732 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 420) ec75964_876_1_118 (ec75964_876_1_935 q p) (Nat.add ec75964_876_1_803 ec75964_876_1_774) ec75964_876_1_190 (ec75964_876_1_1580 q p) (Nat.mul (nat_lit 100) ec75964_876_1_248) (ec75964_876_1_211 ec75964_876_1_52) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1498 q p) ec75964_876_1_114 ec75964_876_1_248 (nat_lit 100) (ec75964_876_1_1521 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 420)) (ec75964_876_1_1647 q p))) (ec75964_876_1_1539 q p ec75964_876_1_52 (ec75964_876_1_1580 q p) ec75964_876_1_415 (ec75964_876_1_1700 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1498 q p) ec75964_876_1_803 ec75964_876_1_774 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1498 q p) ec75964_876_1_750 Bool.true (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1498 q p) ec75964_876_1_174 (ec75964_876_1_1518 q p) ec75964_876_1_378 ec75964_876_1_458 (ec75964_876_1_1602 q p ec75964_876_1_114 ec75964_876_1_250 (nat_lit 25) (ec75964_876_1_1539 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 420)) (ec75964_876_1_1647 q p))) (ec75964_876_1_1521 q p ec75964_876_1_85 (ec75964_876_1_1518 q p) (ec75964_876_1_1664 q p) (ec75964_876_1_1486 q p)) (ec75964_876_1_1779 q p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1498 q p) (ec75964_876_1_1557 q p) (ec75964_876_1_1580 q p) ec75964_876_1_560 ec75964_876_1_434 (ec75964_876_1_1602 q p (ec75964_876_1_1518 q p) ec75964_876_1_475 (nat_lit 4) (ec75964_876_1_1539 q p ec75964_876_1_85 (ec75964_876_1_1518 q p) (ec75964_876_1_1664 q p) (ec75964_876_1_1486 q p))) (ec75964_876_1_1521 q p ec75964_876_1_52 (ec75964_876_1_1580 q p) ec75964_876_1_415 (ec75964_876_1_1700 q p)) (ec75964_876_1_1596 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_876_1_1718 q p) (ec75964_876_1_1666 q p) (ec75964_876_1_1499 q p) ec75964_876_1_373 ec75964_876_1_453 (ec75964_876_1_1722 q p ec75964_876_1_17 (ec75964_876_1_1666 q p) ec75964_876_1_422 (ec75964_876_1_1670 q p)) (ec75964_876_1_1722 q p ec75964_876_1_71 (ec75964_876_1_1580 q p) (ec75964_876_1_1526 q p) (ec75964_876_1_1732 q p)) (ec75964_876_1_1754 q p))))) (ec75964_876_1_1488 q p ec75964_876_1_816 Bool.false (nat_lit 63) (ec75964_876_1_1683 q p ec75964_876_1_666 ec75964_876_1_114 ec75964_876_1_613 ec75964_876_1_425 (ec75964_876_1_1593 q p ec75964_876_1_130 ec75964_876_1_666 (ec75964_876_1_1659 q p) (ec75964_876_1_1609 q p)) (ec75964_876_1_1655 q p) ec75964_876_1_1033))) (ec75964_876_1_1611 q p ec75964_876_1_583 ec75964_876_1_591 Bool.false Bool.true (ec75964_876_1_1683 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_219 (nat_lit 0) ec75964_876_1_510 (ec75964_876_1_1701 q p) (ec75964_876_1_1641 q p ec75964_876_1_42 ec75964_876_1_219 ec75964_876_1_356 (ec75964_876_1_1777 q p)) ec75964_876_1_442) (ec75964_876_1_1488 q p ec75964_876_1_492 Bool.true (nat_lit 35) (ec75964_876_1_1656 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_425 (ec75964_876_1_1701 q p) (ec75964_876_1_1655 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))

theorem ec75964_876_1_1781 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 63) (ec75964_876_1_1569 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) ec75964_876_1_114) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p))) ↦ ec75964_876_1_56 (nat_lit 63) (nat_lit 0) (ec75964_876_1_1569 q p) ec75964_876_1_114 (ec75964_876_1_1501 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 73786976294838206468) ec75964_876_1_156 (ec75964_876_1_967 q p) (Nat.add ec75964_876_1_778 ec75964_876_1_757) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 9223372036854775808) (ec75964_876_1_1569 q p)) ec75964_876_1_114 (Nat.mul (nat_lit 9223372036854775808) ec75964_876_1_266) (ec75964_876_1_202 ec75964_876_1_40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1508 q p) (ec75964_876_1_1569 q p) ec75964_876_1_266 (nat_lit 9223372036854775808) (ec75964_876_1_1639 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec75964_876_1_1703 q p))) (ec75964_876_1_1562 q p ec75964_876_1_40 ec75964_876_1_114 (ec75964_876_1_1665 q p) (ec75964_876_1_1645 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1508 q p) ec75964_876_1_778 ec75964_876_1_757 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1508 q p) (ec75964_876_1_1734 q p) ec75964_876_1_114 ec75964_876_1_577 ec75964_876_1_398 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM
    (ec75964_876_1_1508 q p) (ec75964_876_1_1629 q p) ec75964_876_1_450 (nat_lit 9223372036854775808) (ec75964_876_1_1562 q p ec75964_876_1_65 (ec75964_876_1_1629 q p) (ec75964_876_1_1601 q p) (ec75964_876_1_1544 q p))) (ec75964_876_1_1639 q p ec75964_876_1_40 ec75964_876_1_114 (ec75964_876_1_1665 q p) (ec75964_876_1_1645 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 4083388403051261561708069241770894950400) ec75964_876_1_276 (ec75964_876_1_1248 q p) (Nat.add ec75964_876_1_875 ec75964_876_1_1137) (ec75964_876_1_1734 q p) ec75964_876_1_114 (Nat.mul (nat_lit 9223372036854775808) ec75964_876_1_547) (ec75964_876_1_312 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1638 q p) (ec75964_876_1_1629 q p) ec75964_876_1_547 (nat_lit 9223372036854775808) (ec75964_876_1_1625 q p ec75964_876_1_75 (ec75964_876_1_1629 q p) (ec75964_876_1_1770 q p) (ec75964_876_1_1532 q p))) (ec75964_876_1_1517 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4083388403051261561708069241770894950400)) (ec75964_876_1_1410 q p)) (nat_lit 36893488147419103231) (@Eq.refl Bool Bool.true) (ec75964_876_1_1514 q p ec75964_876_1_875 ec75964_876_1_1137 Bool.true Bool.true (ec75964_876_1_1489 q p ec75964_876_1_836 Bool.true (nat_lit 18446744073709551615) (ec75964_876_1_1548 q p (ec75964_876_1_1574 q p) ec75964_876_1_114 ec75964_876_1_640 ec75964_876_1_405 (ec75964_876_1_1654 q p (ec75964_876_1_1751 q p) ec75964_876_1_607
    (nat_lit 18446744073709551616) (ec75964_876_1_1517 q p ec75964_876_1_136 (ec75964_876_1_1751 q p) (ec75964_876_1_1566 q p) (ec75964_876_1_1615 q p))) (ec75964_876_1_1648 q p) (ec75964_876_1_1780 q p h))) (ec75964_876_1_1514 q p ec75964_876_1_817 ec75964_876_1_934 Bool.true Bool.false (ec75964_876_1_1489 q p ec75964_876_1_790 Bool.true (nat_lit 18446744073709551615) (ec75964_876_1_1548 q p (ec75964_876_1_1575 q p) ec75964_876_1_114 ec75964_876_1_551 ec75964_876_1_405 (ec75964_876_1_1654 q p (ec75964_876_1_1765 q p) ec75964_876_1_523 (nat_lit 18446744073709551616) (ec75964_876_1_1517 q p ec75964_876_1_35 (ec75964_876_1_1765 q p) ec75964_876_1_395 (ec75964_876_1_1571 q p))) (ec75964_876_1_1648 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 147573952589676412932) ec75964_876_1_157 (ec75964_876_1_1194 q p) (Nat.add ec75964_876_1_736 ec75964_876_1_795) (ec75964_876_1_1575 q p) ec75964_876_1_114 (Nat.mul (nat_lit 18446744073709551616) ec75964_876_1_401) (ec75964_876_1_188 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1541 q p) (ec75964_876_1_1765 q p) ec75964_876_1_401 (nat_lit 18446744073709551616) (ec75964_876_1_1520 q p ec75964_876_1_48 (ec75964_876_1_1765 q p) ec75964_876_1_363 (ec75964_876_1_1540 q p))) (ec75964_876_1_1607 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412932)) (ec75964_876_1_1577 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum
    (ec75964_876_1_1541 q p) ec75964_876_1_736 ec75964_876_1_795 Bool.true Bool.true (ec75964_876_1_1671 q p (ec75964_876_1_1495 q p) ec75964_876_1_114 ec75964_876_1_587 ec75964_876_1_267 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1541 q p) (ec75964_876_1_1691 q p) ec75964_876_1_454 (nat_lit 18446744073709551616) (ec75964_876_1_1607 q p ec75964_876_1_66 (ec75964_876_1_1691 q p) (ec75964_876_1_1733 q p) (ec75964_876_1_1545 q p))) (ec75964_876_1_1520 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676412932)) (ec75964_876_1_1577 q p)) (ec75964_876_1_164 (ec75964_876_1_1495 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec75964_876_1_123 (ec75964_876_1_1495 q p)) ec75964_876_1_219 (ec75964_876_1_1537 q p) (ec75964_876_1_439 (ec75964_876_1_1691 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 656) ec75964_876_1_221 (ec75964_876_1_1155 q p) (Nat.add ec75964_876_1_1043 ec75964_876_1_845) (ec75964_876_1_1537 q p) ec75964_876_1_219 (Nat.add ec75964_876_1_594 ec75964_876_1_609) (ec75964_876_1_310 ec75964_876_1_27) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_876_1_1745 q p) (ec75964_876_1_1585 q p) ec75964_876_1_689 ec75964_876_1_594 ec75964_876_1_609 (ec75964_876_1_1643 q p ec75964_876_1_129 (ec75964_876_1_1585 q p) ec75964_876_1_955 (ec75964_876_1_1579 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP
    (ec75964_876_1_1745 q p) ec75964_876_1_666 ec75964_876_1_548 (nat_lit 64) (ec75964_876_1_1643 q p ec75964_876_1_74 ec75964_876_1_666 ec75964_876_1_703 (ec75964_876_1_1543 q p)))) (ec75964_876_1_1626 q p ec75964_876_1_27 ec75964_876_1_219 ec75964_876_1_333 (ec75964_876_1_1710 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_876_1_1717 q p ec75964_876_1_1043 ec75964_876_1_845 Bool.true Bool.true (ec75964_876_1_1717 q p ec75964_876_1_832 ec75964_876_1_827 Bool.true Bool.false (ec75964_876_1_1756 q p (ec75964_876_1_1585 q p) ec75964_876_1_285 ec75964_876_1_606 ec75964_876_1_455 (ec75964_876_1_1626 q p ec75964_876_1_129 (ec75964_876_1_1585 q p) ec75964_876_1_955 (ec75964_876_1_1579 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1745 q p) ec75964_876_1_114 ec75964_876_1_390 (nat_lit 98) (ec75964_876_1_1626 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 656)) (ec75964_876_1_1393 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400) ec75964_876_1_133 (ec75964_876_1_1081 q p) (Nat.add ec75964_876_1_749 ec75964_876_1_740) (ec75964_876_1_1585 q p) ec75964_876_1_285 (ec75964_876_1_205 ec75964_876_1_19) ec75964_876_1_331 (ec75964_876_1_1668 q p ec75964_876_1_19 (ec75964_876_1_1585 q p) ec75964_876_1_355 (ec75964_876_1_1774 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1694 q p) ec75964_876_1_171 ec75964_876_1_331 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP
    (ec75964_876_1_1694 q p) ec75964_876_1_114 ec75964_876_1_288 (nat_lit 98) (ec75964_876_1_1668 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400)) (ec75964_876_1_1636 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1694 q p) ec75964_876_1_749 ec75964_876_1_740 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1694 q p) ec75964_876_1_171 (ec75964_876_1_1772 q p) ec75964_876_1_344 ec75964_876_1_452 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1694 q p) ec75964_876_1_114 ec75964_876_1_236 (nat_lit 98) (ec75964_876_1_1693 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400)) (ec75964_876_1_1636 q p))) (ec75964_876_1_1668 q p ec75964_876_1_60 (ec75964_876_1_1772 q p) (ec75964_876_1_1685 q p) (ec75964_876_1_1736 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec75964_876_1_117 (ec75964_876_1_939 q p) (Nat.add ec75964_876_1_760 ec75964_876_1_792) ec75964_876_1_171 (ec75964_876_1_1772 q p) (Nat.mul (nat_lit 98) ec75964_876_1_265) (ec75964_876_1_208 ec75964_876_1_93) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1588 q p) ec75964_876_1_114 ec75964_876_1_265 (nat_lit 98) (ec75964_876_1_1728 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec75964_876_1_1731 q p)))
    (ec75964_876_1_1584 q p ec75964_876_1_93 (ec75964_876_1_1772 q p) (ec75964_876_1_1740 q p) (ec75964_876_1_1487 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1588 q p) ec75964_876_1_760 ec75964_876_1_792 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1588 q p) ec75964_876_1_684 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1588 q p) ec75964_876_1_215 (ec75964_876_1_1518 q p) ec75964_876_1_432 ec75964_876_1_421 (ec75964_876_1_1519 q p ec75964_876_1_114 ec75964_876_1_241 (nat_lit 49) (ec75964_876_1_1584 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec75964_876_1_1731 q p))) (ec75964_876_1_1728 q p ec75964_876_1_8 (ec75964_876_1_1518 q p) ec75964_876_1_375 (ec75964_876_1_1682 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec75964_876_1_215 (ec75964_876_1_1533 q p) (ec75964_876_1_1518 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 204) ec75964_876_1_150 (ec75964_876_1_907 q p) (Nat.add ec75964_876_1_696 ec75964_876_1_717) ec75964_876_1_215 (ec75964_876_1_1533 q p) (Nat.mul (nat_lit 49) ec75964_876_1_225) (ec75964_876_1_191 ec75964_876_1_70) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1485 q p) ec75964_876_1_114 ec75964_876_1_225 (nat_lit 49) (ec75964_876_1_1690 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil
    (nat_lit 204)) (ec75964_876_1_1608 q p))) (ec75964_876_1_1711 q p ec75964_876_1_70 (ec75964_876_1_1533 q p) (ec75964_876_1_1527 q p) (ec75964_876_1_1634 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1485 q p) ec75964_876_1_696 ec75964_876_1_717 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1485 q p) (ec75964_876_1_1746 q p) ec75964_876_1_229 ec75964_876_1_407 ec75964_876_1_332 (ec75964_876_1_1711 q p ec75964_876_1_38 (ec75964_876_1_1746 q p) ec75964_876_1_359 (ec75964_876_1_1614 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1485 q p) ec75964_876_1_114 ec75964_876_1_256 (nat_lit 49) (ec75964_876_1_1711 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 204)) (ec75964_876_1_1608 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 400) ec75964_876_1_255 (ec75964_876_1_1086 q p) (Nat.add ec75964_876_1_563 ec75964_876_1_1134) (ec75964_876_1_1746 q p) ec75964_876_1_229 (ec75964_876_1_304 ec75964_876_1_133) ec75964_876_1_502 (ec75964_876_1_1673 q p ec75964_876_1_133 (ec75964_876_1_1746 q p) ec75964_876_1_956 (ec75964_876_1_1538 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1758 q p) ec75964_876_1_215 ec75964_876_1_502 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1758 q p) ec75964_876_1_114 ec75964_876_1_387 (nat_lit 49) (ec75964_876_1_1673 q p
    (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400)) (ec75964_876_1_1727 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_876_1_1628 q p ec75964_876_1_563 ec75964_876_1_1134 Bool.false Bool.true (ec75964_876_1_1660 q p ec75964_876_1_219 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_521 (nat_lit 0) (ec75964_876_1_1642 q p ec75964_876_1_19 ec75964_876_1_219 ec75964_876_1_355 (ec75964_876_1_1591 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec75964_876_1_1758 q p)) ec75964_876_1_438) (ec75964_876_1_1628 q p ec75964_876_1_824 ec75964_876_1_928 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1758 q p) ec75964_876_1_776 Bool.false (nat_lit 48) (ec75964_876_1_1660 q p ec75964_876_1_114 ec75964_876_1_666 ec75964_876_1_420 ec75964_876_1_543 (ec75964_876_1_1642 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400)) (ec75964_876_1_1727 q p)) (ec75964_876_1_1673 q p ec75964_876_1_60 ec75964_876_1_666 ec75964_876_1_699 (ec75964_876_1_1606 q p)) ec75964_876_1_1028)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1758 q p) (ec75964_876_1_1644 q p ec75964_876_1_676) ec75964_876_1_219 ec75964_876_1_877 ec75964_876_1_447 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_876_1_1758 q p) (ec75964_876_1_1746 q p) ec75964_876_1_676 ec75964_876_1_605 ec75964_876_1_601 (ec75964_876_1_1642 q p ec75964_876_1_133
    (ec75964_876_1_1746 q p) ec75964_876_1_956 (ec75964_876_1_1538 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1758 q p) ec75964_876_1_666 ec75964_876_1_556 (nat_lit 49) (ec75964_876_1_1642 q p ec75964_876_1_60 ec75964_876_1_666 ec75964_876_1_699 (ec75964_876_1_1606 q p)))) (ec75964_876_1_1673 q p ec75964_876_1_19 ec75964_876_1_219 ec75964_876_1_355 (ec75964_876_1_1591 q p)) (ec75964_876_1_56 (nat_lit 49) (nat_lit 0) (ec75964_876_1_1569 q p) ec75964_876_1_114 (ec75964_876_1_1501 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 41538374868278694815220265471967232) ec75964_876_1_80 (ec75964_876_1_748 q p) (Nat.add ec75964_876_1_698 ec75964_876_1_532) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 562949953421312) (ec75964_876_1_1569 q p)) ec75964_876_1_114 (Nat.mul (nat_lit 562949953421312) ec75964_876_1_165) (ec75964_876_1_109 ec75964_876_1_36) (ec75964_876_1_1724 q p (ec75964_876_1_1569 q p) ec75964_876_1_165 (nat_lit 562949953421312) (ec75964_876_1_852 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41538374868278694815220265471967232)) (ec75964_876_1_1511 q p))) (ec75964_876_1_1707 q p ec75964_876_1_36 ec75964_876_1_114 (ec75964_876_1_535 q p) (ec75964_876_1_843 q p)) (nat_lit 18446744073709551615) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1496 q p) ec75964_876_1_698 ec75964_876_1_532 Bool.true Bool.true
    (ec75964_876_1_1559 q p ec75964_876_1_657 Bool.true (nat_lit 562949953421311) (ec75964_876_1_1528 q p (ec75964_876_1_1684 q p) ec75964_876_1_194 ec75964_876_1_258 ec75964_876_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1496 q p) (ec75964_876_1_1569 q p) ec75964_876_1_131 (nat_lit 18446744073709551616) (ec75964_876_1_1707 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 41538374868278694815220265471967232)) (ec75964_876_1_1511 q p))) (ec75964_876_1_1724 q p ec75964_876_1_114 ec75964_876_1_234 (nat_lit 16385) (ec75964_876_1_1556 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 147573952589676478468) ec75964_876_1_121 (ec75964_876_1_966 q p) (Nat.add ec75964_876_1_810 ec75964_876_1_763) (ec75964_876_1_1684 q p) ec75964_876_1_194 (Nat.mul (nat_lit 18446744073709551616) ec75964_876_1_247) (Nat.mul (nat_lit 16385) ec75964_876_1_381) (ec75964_876_1_1752 q p (ec75964_876_1_1569 q p) ec75964_876_1_247 (nat_lit 18446744073709551616) (ec75964_876_1_1767 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676478468)) (ec75964_876_1_1632 q p))) (ec75964_876_1_1627 q p ec75964_876_1_114 ec75964_876_1_381 (nat_lit 16385) (ec75964_876_1_1750 q p ec75964_876_1_22 ec75964_876_1_114 (ec75964_876_1_1534 q p) (ec75964_876_1_1494 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum
    (ec75964_876_1_1679 q p) ec75964_876_1_810 ec75964_876_1_763 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1679 q p) (ec75964_876_1_1619 q p) ec75964_876_1_194 ec75964_876_1_570 ec75964_876_1_478 (ec75964_876_1_1627 q p (ec75964_876_1_1629 q p) ec75964_876_1_484 (nat_lit 18446744073709551616) (ec75964_876_1_1750 q p ec75964_876_1_83 (ec75964_876_1_1629 q p) (ec75964_876_1_1706 q p) (ec75964_876_1_1633 q p))) (ec75964_876_1_1752 q p ec75964_876_1_114 ec75964_876_1_349 (nat_lit 16385) (ec75964_876_1_1767 q p ec75964_876_1_22 ec75964_876_1_114 (ec75964_876_1_1534 q p) (ec75964_876_1_1494 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 249230249209671799960943718268141568) ec75964_876_1_291 (ec75964_876_1_1250 q p) (Nat.add ec75964_876_1_876 ec75964_876_1_1136) (ec75964_876_1_1619 q p) ec75964_876_1_194 (Nat.mul (nat_lit 18446744073709551616) ec75964_876_1_584) (Nat.mul (nat_lit 16385) ec75964_876_1_338) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1504 q p) (ec75964_876_1_1629 q p) ec75964_876_1_584 (nat_lit 18446744073709551616) (ec75964_876_1_1761 q p ec75964_876_1_62 (ec75964_876_1_1629 q p) (ec75964_876_1_1743 q p) (ec75964_876_1_1657 q p))) (ec75964_876_1_1491 q p ec75964_876_1_114 ec75964_876_1_338 (nat_lit 16385) (ec75964_876_1_1565 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 249230249209671799960943718268141568)) (ec75964_876_1_1408 q p)))
    (nat_lit 1125899906842623) (@Eq.refl Bool Bool.true) (ec75964_876_1_1529 q p ec75964_876_1_876 ec75964_876_1_1136 Bool.true Bool.true (ec75964_876_1_1583 q p ec75964_876_1_831 Bool.true (nat_lit 1125899906842623) (ec75964_876_1_1563 q p (ec75964_876_1_1574 q p) ec75964_876_1_114 ec75964_876_1_645 ec75964_876_1_408 (ec75964_876_1_1491 q p (ec75964_876_1_1751 q p) ec75964_876_1_616 (nat_lit 18446744073709551616) (ec75964_876_1_1565 q p ec75964_876_1_159 (ec75964_876_1_1751 q p) (ec75964_876_1_1622 q p) (ec75964_876_1_1757 q p))) (ec75964_876_1_1725 q p) (ec75964_876_1_1780 q p h))) (ec75964_876_1_1529 q p ec75964_876_1_825 ec75964_876_1_941 Bool.true Bool.false (ec75964_876_1_1583 q p ec75964_876_1_786 Bool.true (nat_lit 18446744073709551615) (ec75964_876_1_1563 q p (ec75964_876_1_1600 q p) ec75964_876_1_114 ec75964_876_1_562 ec75964_876_1_408 (ec75964_876_1_1491 q p (ec75964_876_1_1765 q p) ec75964_876_1_500 (nat_lit 1125899906842624) (ec75964_876_1_1565 q p ec75964_876_1_20 (ec75964_876_1_1765 q p) ec75964_876_1_413 (ec75964_876_1_1721 q p))) (ec75964_876_1_1725 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9007199254740996) ec75964_876_1_154 (ec75964_876_1_1173 q p) (Nat.add ec75964_876_1_727 ec75964_876_1_793) (ec75964_876_1_1600 q p) ec75964_876_1_114 (Nat.mul (nat_lit 1125899906842624) ec75964_876_1_364) (ec75964_876_1_193 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1523 q p) (ec75964_876_1_1765 q p) ec75964_876_1_364
    (nat_lit 1125899906842624) (ec75964_876_1_1564 q p ec75964_876_1_9 (ec75964_876_1_1765 q p) ec75964_876_1_347 (ec75964_876_1_1502 q p))) (ec75964_876_1_1572 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9007199254740996)) (ec75964_876_1_1747 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1523 q p) ec75964_876_1_727 ec75964_876_1_793 Bool.true Bool.true (ec75964_876_1_1621 q p (ec75964_876_1_1616 q p) ec75964_876_1_114 ec75964_876_1_558 ec75964_876_1_268 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1523 q p) (ec75964_876_1_1691 q p) ec75964_876_1_488 (nat_lit 1125899906842624) (ec75964_876_1_1572 q p ec75964_876_1_67 (ec75964_876_1_1691 q p) (ec75964_876_1_1663 q p) (ec75964_876_1_1497 q p))) (ec75964_876_1_1564 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9007199254740996)) (ec75964_876_1_1747 q p)) (ec75964_876_1_164 (ec75964_876_1_1616 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec75964_876_1_123 (ec75964_876_1_1616 q p)) ec75964_876_1_219 (ec75964_876_1_1702 q p) (ec75964_876_1_58 (nat_lit 50) ec75964_876_1_114 (ec75964_876_1_1691 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 408) ec75964_876_1_254 (ec75964_876_1_1157 q p) (Nat.add ec75964_876_1_841 ec75964_876_1_915) (ec75964_876_1_1702 q p) ec75964_876_1_219
    (Nat.add ec75964_876_1_619 ec75964_876_1_622) (ec75964_876_1_316 ec75964_876_1_17) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_876_1_1744 q p) (ec75964_876_1_1585 q p) ec75964_876_1_680 ec75964_876_1_619 ec75964_876_1_622 (ec75964_876_1_1512 q p ec75964_876_1_158 (ec75964_876_1_1585 q p) ec75964_876_1_959 (ec75964_876_1_1546 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1744 q p) ec75964_876_1_666 ec75964_876_1_542 (nat_lit 50) (ec75964_876_1_1512 q p ec75964_876_1_71 ec75964_876_1_666 ec75964_876_1_711 (ec75964_876_1_1500 q p)))) (ec75964_876_1_1542 q p ec75964_876_1_17 ec75964_876_1_219 ec75964_876_1_422 (ec75964_876_1_1653 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_876_1_1510 q p ec75964_876_1_841 ec75964_876_1_915 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1744 q p) (ec75964_876_1_1585 q p) ec75964_876_1_252 ec75964_876_1_611 ec75964_876_1_465 (ec75964_876_1_1542 q p ec75964_876_1_158 (ec75964_876_1_1585 q p) ec75964_876_1_959 (ec75964_876_1_1546 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1744 q p) ec75964_876_1_114 ec75964_876_1_341 (nat_lit 50) (ec75964_876_1_1542 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 408)) (ec75964_876_1_1561 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 208) ec75964_876_1_142 (ec75964_876_1_1079 q p) (Nat.add ec75964_876_1_747 ec75964_876_1_738)
    (ec75964_876_1_1585 q p) ec75964_876_1_252 (ec75964_876_1_169 ec75964_876_1_47) ec75964_876_1_361 (ec75964_876_1_1490 q p ec75964_876_1_47 (ec75964_876_1_1585 q p) ec75964_876_1_346 (ec75964_876_1_1650 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1594 q p) ec75964_876_1_180 ec75964_876_1_361 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1594 q p) ec75964_876_1_114 ec75964_876_1_239 (nat_lit 50) (ec75964_876_1_1490 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 208)) (ec75964_876_1_1581 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1594 q p) ec75964_876_1_747 ec75964_876_1_738 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1594 q p) ec75964_876_1_180 (ec75964_876_1_1772 q p) ec75964_876_1_389 ec75964_876_1_517 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_876_1_1594 q p) ec75964_876_1_114 ec75964_876_1_278 (nat_lit 50) (ec75964_876_1_1712 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 208)) (ec75964_876_1_1581 q p))) (ec75964_876_1_1490 q p ec75964_876_1_90 (ec75964_876_1_1772 q p) (ec75964_876_1_1612 q p) (ec75964_876_1_1493 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 212) ec75964_876_1_135 (ec75964_876_1_938 q p) (Nat.add ec75964_876_1_761 ec75964_876_1_777) ec75964_876_1_180
    (ec75964_876_1_1772 q p) (Nat.mul (nat_lit 50) ec75964_876_1_238) (ec75964_876_1_189 ec75964_876_1_99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1524 q p) ec75964_876_1_114 ec75964_876_1_238 (nat_lit 50) (ec75964_876_1_1603 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212)) (ec75964_876_1_1652 q p))) (ec75964_876_1_1551 q p ec75964_876_1_99 (ec75964_876_1_1772 q p) (ec75964_876_1_1610 q p) (ec75964_876_1_1697 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_876_1_1524 q p) ec75964_876_1_761 ec75964_876_1_777 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1524 q p) ec75964_876_1_681 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_876_1_1524 q p) ec75964_876_1_174 (ec75964_876_1_1518 q p) ec75964_876_1_328 ec75964_876_1_368 (ec75964_876_1_1768 q p ec75964_876_1_114 ec75964_876_1_284 (nat_lit 25) (ec75964_876_1_1551 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212)) (ec75964_876_1_1652 q p))) (ec75964_876_1_1603 q p ec75964_876_1_30 (ec75964_876_1_1518 q p) ec75964_876_1_367 (ec75964_876_1_1567 q p)) (ec75964_876_1_1779 q p h))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1524 q p) (ec75964_876_1_1604 q p) (ec75964_876_1_1772 q p) ec75964_876_1_522 ec75964_876_1_494 (ec75964_876_1_1768 q p
    (ec75964_876_1_1518 q p) ec75964_876_1_411 (nat_lit 2) (ec75964_876_1_1551 q p ec75964_876_1_30 (ec75964_876_1_1518 q p) ec75964_876_1_367 (ec75964_876_1_1567 q p))) (ec75964_876_1_1603 q p ec75964_876_1_99 (ec75964_876_1_1772 q p) (ec75964_876_1_1610 q p) (ec75964_876_1_1697 q p)) (ec75964_876_1_1680 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_876_1_1594 q p) (ec75964_876_1_1585 q p) (ec75964_876_1_1613 q p) ec75964_876_1_409 ec75964_876_1_459 (ec75964_876_1_1712 q p ec75964_876_1_47 (ec75964_876_1_1585 q p) ec75964_876_1_346 (ec75964_876_1_1650 q p)) (ec75964_876_1_1712 q p ec75964_876_1_90 (ec75964_876_1_1772 q p) (ec75964_876_1_1612 q p) (ec75964_876_1_1493 q p)) (ec75964_876_1_1769 q p))))) (ec75964_876_1_1510 q p ec75964_876_1_819 ec75964_876_1_554 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1744 q p) ec75964_876_1_782 Bool.false (nat_lit 49) (ec75964_876_1_1705 q p ec75964_876_1_666 ec75964_876_1_114 ec75964_876_1_552 ec75964_876_1_428 (ec75964_876_1_1542 q p ec75964_876_1_71 ec75964_876_1_666 ec75964_876_1_711 (ec75964_876_1_1500 q p)) (ec75964_876_1_1512 q p (nat_lit 1) ec75964_876_1_114 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 408)) (ec75964_876_1_1561 q p)) ec75964_876_1_1033)) (ec75964_876_1_1705 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_219 (nat_lit 0) ec75964_876_1_507 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_876_1_1744 q p))
    (ec75964_876_1_1512 q p ec75964_876_1_17 ec75964_876_1_219 ec75964_876_1_422 (ec75964_876_1_1653 q p)) ec75964_876_1_442))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1523 q p) ec75964_876_1_751 Bool.true (nat_lit 1125899906842623) (ec75964_876_1_1621 q p (ec75964_876_1_1765 q p) (ec75964_876_1_1691 q p) ec75964_876_1_406 ec75964_876_1_527 (ec75964_876_1_1572 q p ec75964_876_1_9 (ec75964_876_1_1765 q p) ec75964_876_1_347 (ec75964_876_1_1502 q p)) (ec75964_876_1_1564 q p ec75964_876_1_67 (ec75964_876_1_1691 q p) (ec75964_876_1_1663 q p) (ec75964_876_1_1497 q p)) (ec75964_876_1_1778 q p h))))))) (ec75964_876_1_1583 q p ec75964_876_1_921 Bool.false (nat_lit 20769187434139310514121985316880383) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1504 q p) (ec75964_876_1_1624 q p) (ec75964_876_1_1765 q p) ec75964_876_1_866 ec75964_876_1_463 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_876_1_1504 q p) (ec75964_876_1_1629 q p) (ec75964_876_1_1555 q p) ec75964_876_1_567 ec75964_876_1_621 (ec75964_876_1_1565 q p ec75964_876_1_62 (ec75964_876_1_1629 q p) (ec75964_876_1_1743 q p) (ec75964_876_1_1657 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1504 q p) (ec75964_876_1_1751 q p) ec75964_876_1_621 (ec75964_876_1_1761 q p ec75964_876_1_159 (ec75964_876_1_1751 q p) (ec75964_876_1_1622 q p) (ec75964_876_1_1757 q p)))) (ec75964_876_1_1761 q p ec75964_876_1_20 (ec75964_876_1_1765 q p) ec75964_876_1_413 (ec75964_876_1_1721 q p))
    (ec75964_876_1_1675 q p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1679 q p) ec75964_876_1_675 Bool.false (nat_lit 18446744073709551615) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1679 q p) (ec75964_876_1_1569 q p) (ec75964_876_1_1629 q p) ec75964_876_1_275 ec75964_876_1_518 (ec75964_876_1_1750 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 147573952589676478468)) (ec75964_876_1_1632 q p)) (ec75964_876_1_1767 q p ec75964_876_1_83 (ec75964_876_1_1629 q p) (ec75964_876_1_1706 q p) (ec75964_876_1_1633 q p)) (ec75964_876_1_1672 q p))))))) (ec75964_876_1_1559 q p ec75964_876_1_412 Bool.true (nat_lit 9222809086901354495) (ec75964_876_1_1528 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_234 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_876_1_1496 q p)) (ec75964_876_1_1556 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1485 q p) (ec75964_876_1_1692 q p) (ec75964_876_1_1746 q p) ec75964_876_1_513 ec75964_876_1_403 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1485 q p) (ec75964_876_1_1533 q p) ec75964_876_1_513 (ec75964_876_1_1690 q p ec75964_876_1_70 (ec75964_876_1_1533 q p) (ec75964_876_1_1527 q p) (ec75964_876_1_1634 q p))) (ec75964_876_1_1690 q p ec75964_876_1_38 (ec75964_876_1_1746 q p) ec75964_876_1_359
    (ec75964_876_1_1614 q p)) (ec75964_876_1_1723 q p)))) (ec75964_876_1_1549 q p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1588 q p) (ec75964_876_1_1604 q p) (ec75964_876_1_1772 q p) ec75964_876_1_464 ec75964_876_1_449 (ec75964_876_1_1519 q p (ec75964_876_1_1518 q p) ec75964_876_1_354 (nat_lit 2) (ec75964_876_1_1584 q p ec75964_876_1_8 (ec75964_876_1_1518 q p) ec75964_876_1_375 (ec75964_876_1_1682 q p))) (ec75964_876_1_1728 q p ec75964_876_1_93 (ec75964_876_1_1772 q p) (ec75964_876_1_1740 q p) (ec75964_876_1_1487 q p)) (ec75964_876_1_1680 q p))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_876_1_1694 q p) (ec75964_876_1_1585 q p) (ec75964_876_1_1613 q p) ec75964_876_1_366 ec75964_876_1_512 (ec75964_876_1_1693 q p ec75964_876_1_19 (ec75964_876_1_1585 q p) ec75964_876_1_355 (ec75964_876_1_1774 q p)) (ec75964_876_1_1693 q p ec75964_876_1_60 (ec75964_876_1_1772 q p) (ec75964_876_1_1685 q p) (ec75964_876_1_1736 q p)) (ec75964_876_1_1769 q p))))) (ec75964_876_1_1688 q p ec75964_876_1_764 Bool.false (nat_lit 63) (ec75964_876_1_1509 q p ec75964_876_1_666 ec75964_876_1_114 ec75964_876_1_576 ec75964_876_1_358 (ec75964_876_1_1626 q p ec75964_876_1_74 ec75964_876_1_666 ec75964_876_1_703 (ec75964_876_1_1543 q p)) (ec75964_876_1_1669 q p) ec75964_876_1_1033))) (ec75964_876_1_1717 q p ec75964_876_1_585 ec75964_876_1_590 Bool.false Bool.true (ec75964_876_1_1509 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_219 (nat_lit 0) ec75964_876_1_514
    (ec75964_876_1_1525 q p) (ec75964_876_1_1643 q p ec75964_876_1_27 ec75964_876_1_219 ec75964_876_1_333 (ec75964_876_1_1710 q p)) ec75964_876_1_442) (ec75964_876_1_1688 q p ec75964_876_1_524 Bool.true (nat_lit 33) (ec75964_876_1_1756 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_876_1_114 (nat_lit 0) ec75964_876_1_358 (ec75964_876_1_1525 q p) (ec75964_876_1_1669 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1541 q p) ec75964_876_1_734 Bool.true (nat_lit 18446744073709551615) (ec75964_876_1_1671 q p (ec75964_876_1_1765 q p) (ec75964_876_1_1691 q p) ec75964_876_1_399 ec75964_876_1_487 (ec75964_876_1_1607 q p ec75964_876_1_48 (ec75964_876_1_1765 q p) ec75964_876_1_363 (ec75964_876_1_1540 q p)) (ec75964_876_1_1520 q p ec75964_876_1_66 (ec75964_876_1_1691 q p) (ec75964_876_1_1733 q p) (ec75964_876_1_1545 q p)) (ec75964_876_1_1778 q p h))))))) (ec75964_876_1_1489 q p ec75964_876_1_922 Bool.false (nat_lit 340282366920938463463374607431768211455) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1638 q p) (ec75964_876_1_1624 q p) (ec75964_876_1_1765 q p) ec75964_876_1_872 ec75964_876_1_476 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_876_1_1638 q p) (ec75964_876_1_1629 q p) (ec75964_876_1_1555 q p) ec75964_876_1_546 ec75964_876_1_599 (ec75964_876_1_1517 q p ec75964_876_1_75 (ec75964_876_1_1629 q p) (ec75964_876_1_1770 q p) (ec75964_876_1_1532 q p))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1638 q p) (ec75964_876_1_1751 q p) ec75964_876_1_599 (ec75964_876_1_1625 q p ec75964_876_1_136 (ec75964_876_1_1751 q p) (ec75964_876_1_1566 q p) (ec75964_876_1_1615 q p)))) (ec75964_876_1_1625 q p ec75964_876_1_35 (ec75964_876_1_1765 q p) ec75964_876_1_395 (ec75964_876_1_1571 q p)) (ec75964_876_1_1675 q p))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_876_1_1508 q p) ec75964_876_1_690 Bool.false (nat_lit 9223372036854775807) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_876_1_1508 q p) (ec75964_876_1_1569 q p) (ec75964_876_1_1629 q p) ec75964_876_1_223 ec75964_876_1_473 (ec75964_876_1_1562 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206468)) (ec75964_876_1_1703 q p)) (ec75964_876_1_1639 q p ec75964_876_1_65 (ec75964_876_1_1629 q p) (ec75964_876_1_1601 q p) (ec75964_876_1_1544 q p)) (ec75964_876_1_1672 q p)))))

theorem ec75964_876_1_1782 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1316 q p) (Nat.add ec75964_876_1_1095 ec75964_876_1_1154) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p))) ↦ ec75964_876_1_1592 q p ec75964_876_1_1095 ec75964_876_1_1154 Bool.true Bool.false (ec75964_876_1_1327 q p (ec75964_876_1_1681 q p) ec75964_876_1_219 ec75964_876_1_964 ec75964_876_1_664 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_876_1_1776 q p) (ec75964_876_1_1746 q p) ec75964_876_1_679 ec75964_876_1_770 ec75964_876_1_726 (ec75964_876_1_1676 q p) (ec75964_876_1_1729 q p ec75964_876_1_666 ec75964_876_1_673 (nat_lit 63) (ec75964_876_1_1714 q p ec75964_876_1_84 ec75964_876_1_666 ec75964_876_1_704 (ec75964_876_1_1429 q p)))) (ec75964_876_1_1605 q p ec75964_876_1_0 ec75964_876_1_219 ec75964_876_1_370 (ec75964_876_1_1431 q p)) (ec75964_876_1_1781 q p h)) (ec75964_876_1_1330 q p (ec75964_876_1_1746 q p) (ec75964_876_1_762 q p ec75964_876_1_683) ec75964_876_1_770 ec75964_876_1_989 (ec75964_876_1_1676 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_876_1_1776 q p) (ec75964_876_1_1585 q p) ec75964_876_1_683 ec75964_876_1_835 ec75964_876_1_730 (ec75964_876_1_1605 q p ec75964_876_1_497 (ec75964_876_1_1585 q p) (ec75964_876_1_1709 q p) (ec75964_876_1_1530 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1776 q p) ec75964_876_1_666 ec75964_876_1_685 (nat_lit 1) (ec75964_876_1_1432 q p))) (ec75964_876_1_1766 q p (ec75964_876_1_1691 q p) (ec75964_876_1_1501 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 40) ec75964_876_1_396 (ec75964_876_1_1289 q p) (Nat.add ec75964_876_1_1179 ec75964_876_1_1089) (ec75964_876_1_1569 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec75964_876_1_1691 q p)) ec75964_876_1_516 (Nat.mul (nat_lit 2) ec75964_876_1_610) (ec75964_876_1_1570 q p) (ec75964_876_1_1730 q p (ec75964_876_1_1691 q p) ec75964_876_1_610 (nat_lit 2) (ec75964_876_1_1553 q p ec75964_876_1_78 (ec75964_876_1_1691 q p) (ec75964_876_1_1737 q p) (ec75964_876_1_1741 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec75964_876_1_1552 q p ec75964_876_1_1179 ec75964_876_1_1089 Bool.true Bool.true (ec75964_876_1_1552 q p ec75964_876_1_884 ec75964_876_1_1035 Bool.true Bool.false (ec75964_876_1_1550 q p ec75964_876_1_859 Bool.true (nat_lit 1) (ec75964_876_1_1503 q p (ec75964_876_1_1765 q p) (ec75964_876_1_1691 q p) ec75964_876_1_553 ec75964_876_1_602 (ec75964_876_1_1553 q p ec75964_876_1_45 (ec75964_876_1_1765 q p) (ec75964_876_1_1704 q p) (ec75964_876_1_1507 q p)) (ec75964_876_1_1573 q p ec75964_876_1_78 (ec75964_876_1_1691 q p) (ec75964_876_1_1737 q p) (ec75964_876_1_1741 q p)) (ec75964_876_1_1778 q p h))) (ec75964_876_1_1550 q p ec75964_876_1_985 Bool.false (nat_lit 1) (ec75964_876_1_1716 q p (ec75964_876_1_1624 q p) (ec75964_876_1_1765 q p) ec75964_876_1_899 ec75964_876_1_541 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_876_1_1631 q p) (ec75964_876_1_1629 q p) (ec75964_876_1_1555 q p) ec75964_876_1_643 ec75964_876_1_651 (ec75964_876_1_1553 q p ec75964_876_1_128 (ec75964_876_1_1629 q p) (ec75964_876_1_1560 q p) (ec75964_876_1_1677 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1631 q p) (ec75964_876_1_1751 q p) ec75964_876_1_651 (ec75964_876_1_1573 q p ec75964_876_1_249 (ec75964_876_1_1751 q p) (ec75964_876_1_1599 q p) (ec75964_876_1_1492 q p)))) (ec75964_876_1_1573 q p ec75964_876_1_45 (ec75964_876_1_1765 q p) (ec75964_876_1_1704 q p) (ec75964_876_1_1507 q p)) (ec75964_876_1_1675 q p)))) (ec75964_876_1_1552 q p ec75964_876_1_883 ec75964_876_1_886 Bool.false Bool.true (ec75964_876_1_1550 q p ec75964_876_1_857 Bool.false (nat_lit 1) (ec75964_876_1_1716 q p (ec75964_876_1_1569 q p) (ec75964_876_1_1629 q p) ec75964_876_1_519 ec75964_876_1_644 (ec75964_876_1_1553 q p (nat_lit 1) (ec75964_876_1_1569 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec75964_876_1_1423 q p)) (ec75964_876_1_1573 q p ec75964_876_1_128 (ec75964_876_1_1629 q p) (ec75964_876_1_1560 q p) (ec75964_876_1_1677 q p)) (ec75964_876_1_1672 q p))) (ec75964_876_1_1503 q p (ec75964_876_1_1735 q p) (ec75964_876_1_1569 q p) ec75964_876_1_695 ec75964_876_1_516 (ec75964_876_1_1730 q p (ec75964_876_1_1751 q p) ec75964_876_1_659 (nat_lit 2) (ec75964_876_1_1553 q p ec75964_876_1_249 (ec75964_876_1_1751 q p) (ec75964_876_1_1599 q p) (ec75964_876_1_1492 q p))) (ec75964_876_1_1570 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec75964_876_1_1569 q p) (ec75964_876_1_1735 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec75964_876_1_1569 q p) (ec75964_876_1_1735 q p)) (ec75964_876_1_1746 q p) (ec75964_876_1_1582 q p) (ec75964_876_1_1766 q p (ec75964_876_1_1751 q p) (ec75964_876_1_1501 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1576) ec75964_876_1_592 (ec75964_876_1_1312 q p) (Nat.add ec75964_876_1_1297 ec75964_876_1_1355) (ec75964_876_1_1582 q p) (ec75964_876_1_1746 q p) (Nat.add ec75964_876_1_653 ec75964_876_1_807) ec75964_876_1_842 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_876_1_1536 q p) (ec75964_876_1_1666 q p) ec75964_876_1_683 ec75964_876_1_653 ec75964_876_1_807 (ec75964_876_1_1687 q p ec75964_876_1_7 (ec75964_876_1_1666 q p) ec75964_876_1_397 (ec75964_876_1_1506 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_876_1_1536 q p) ec75964_876_1_666 ec75964_876_1_768 (nat_lit 1) (ec75964_876_1_1428 q p))) (ec75964_876_1_1678 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_876_1_1443 q p (ec75964_876_1_1617 q p ec75964_876_1_1244 ec75964_876_1_1282 Bool.false Bool.true (ec75964_876_1_1617 q p ec75964_876_1_918 ec75964_876_1_1078 Bool.false Bool.false (ec75964_876_1_1334 q p (ec75964_876_1_1666 q p) (ec75964_876_1_1499 q p) ec75964_876_1_662 ec75964_876_1_719 (ec75964_876_1_1630 q p ec75964_876_1_7 (ec75964_876_1_1666 q p) ec75964_876_1_397 (ec75964_876_1_1506 q p)) (ec75964_876_1_1630 q p ec75964_876_1_139 (ec75964_876_1_1580 q p) (ec75964_876_1_1755 q p) (ec75964_876_1_1674 q p)) (ec75964_876_1_1754 q p)) (ec75964_876_1_1651 q p ec75964_876_1_1068 Bool.false (nat_lit 3) (ec75964_876_1_1595 q p (ec75964_876_1_1692 q p) (ec75964_876_1_1746 q p) ec75964_876_1_865 ec75964_876_1_834 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1536 q p) (ec75964_876_1_1533 q p) ec75964_876_1_865 (ec75964_876_1_1687 q p ec75964_876_1_545 (ec75964_876_1_1533 q p) (ec75964_876_1_1288 q p) (ec75964_876_1_1321 q p))) (ec75964_876_1_1687 q p ec75964_876_1_486 (ec75964_876_1_1746 q p) (ec75964_876_1_1252 q p) (ec75964_876_1_1398 q p)) (ec75964_876_1_1723 q p)))) (ec75964_876_1_1617 q p ec75964_876_1_990 ec75964_876_1_1166 Bool.false Bool.true (ec75964_876_1_1595 q p (ec75964_876_1_1557 q p) (ec75964_876_1_1580 q p) ec75964_876_1_837 ec75964_876_1_744 (ec75964_876_1_1535 q p (ec75964_876_1_1518 q p) ec75964_876_1_806 (nat_lit 4) (ec75964_876_1_1630 q p ec75964_876_1_330 (ec75964_876_1_1518 q p) (ec75964_876_1_1246 q p) (ec75964_876_1_1412 q p))) (ec75964_876_1_1687 q p ec75964_876_1_139 (ec75964_876_1_1580 q p) (ec75964_876_1_1755 q p) (ec75964_876_1_1674 q p)) (ec75964_876_1_1596 q p)) (ec75964_876_1_1651 q p ec75964_876_1_1153 Bool.true (nat_lit 2) (ec75964_876_1_1328 q p (ec75964_876_1_1681 q p) ec75964_876_1_219 ec75964_876_1_1040 ec75964_876_1_674 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec75964_876_1_1536 q p) (ec75964_876_1_1746 q p) ec75964_876_1_679 ec75964_876_1_842 ec75964_876_1_815 (ec75964_876_1_1678 q p) (ec75964_876_1_1535 q p ec75964_876_1_666 ec75964_876_1_781 (nat_lit 63) (ec75964_876_1_1630 q p ec75964_876_1_296 ec75964_876_1_666 (ec75964_876_1_1163 q p) (ec75964_876_1_1422 q p)))) (ec75964_876_1_1687 q p ec75964_876_1_89 ec75964_876_1_219 (ec75964_876_1_902 q p) (ec75964_876_1_1430 q p)) (ec75964_876_1_1781 q p h)))))))))))))))

theorem ec75964_876_1_1783 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1316 q p) (Nat.add ec75964_876_1_1032 ec75964_876_1_1287) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p))) ↦ ec75964_876_1_1592 q p ec75964_876_1_1032 ec75964_876_1_1287 Bool.false Bool.true (ec75964_876_1_1329 q p ec75964_876_1_991 Bool.false (nat_lit 1) (ec75964_876_1_1762 q p (ec75964_876_1_1692 q p) (ec75964_876_1_1746 q p) ec75964_876_1_811 ec75964_876_1_787 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_876_1_1776 q p) (ec75964_876_1_1533 q p) ec75964_876_1_811 (ec75964_876_1_1605 q p ec75964_876_1_385 (ec75964_876_1_1533 q p) (ec75964_876_1_1167 q p) (ec75964_876_1_1411 q p))) (ec75964_876_1_1605 q p ec75964_876_1_224 (ec75964_876_1_1746 q p) (ec75964_876_1_1070 q p) (ec75964_876_1_1421 q p)) (ec75964_876_1_1723 q p))) (ec75964_876_1_1782 q p h)

theorem ec75964_876_1_1784 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1316 q p) (Nat.add ec75964_876_1_1247 ec75964_876_1_1340) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p))) ↦ ec75964_876_1_1592 q p ec75964_876_1_1247 ec75964_876_1_1340 Bool.false Bool.true (ec75964_876_1_1592 q p ec75964_876_1_1066 ec75964_876_1_1041 Bool.false Bool.false (ec75964_876_1_1326 q p (ec75964_876_1_1585 q p) (ec75964_876_1_1613 q p) ec75964_876_1_840 ec75964_876_1_869 (ec75964_876_1_1714 q p ec75964_876_1_497 (ec75964_876_1_1585 q p) (ec75964_876_1_1709 q p) (ec75964_876_1_1530 q p)) (ec75964_876_1_1714 q p ec75964_876_1_578 (ec75964_876_1_1772 q p) (ec75964_876_1_1589 q p) (ec75964_876_1_1640 q p)) (ec75964_876_1_1769 q p)) (ec75964_876_1_1762 q p (ec75964_876_1_1604 q p) (ec75964_876_1_1772 q p) ec75964_876_1_766 ec75964_876_1_862 (ec75964_876_1_1729 q p (ec75964_876_1_1518 q p) ec75964_876_1_737 (nat_lit 2) (ec75964_876_1_1714 q p ec75964_876_1_143 (ec75964_876_1_1518 q p) ec75964_876_1_958 (ec75964_876_1_1425 q p))) (ec75964_876_1_1605 q p ec75964_876_1_578 (ec75964_876_1_1772 q p) (ec75964_876_1_1589 q p) (ec75964_876_1_1640 q p)) (ec75964_876_1_1680 q p))) (ec75964_876_1_1783 q p h)

theorem ec75964_876_1_1785 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_876_1_1316 q p) (Nat.add ec75964_876_1_1285 ec75964_876_1_1375) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p))) ↦ ec75964_876_1_1451 q p (ec75964_876_1_1784 q p h)

theorem ec75964_876_1_1786 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) → @Eq Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 536) ec75964_876_1_620 (Nat.add ec75964_876_1_1285 ec75964_876_1_1375)) Bool.true → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 536) ec75964_876_1_620 (ec75964_876_1_1311 q p) (Nat.add ec75964_876_1_1285 ec75964_876_1_1375) (ec75964_876_1_1785 q p h)

theorem ec75964_876_1_1787 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p))) ↦ ec75964_876_1_1786 q p h (@Eq.refl Bool Bool.true)

theorem ec75964_910_1_488 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec75964_910_1_403 (Nat.add ec75964_910_1_283 ec75964_910_1_291) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_910_1_403 ec75964_910_1_283 ec75964_910_1_291 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec75964_910_1_403 ec75964_910_1_75 ec75964_910_1_48 ec75964_910_1_136 ec75964_910_1_215 (ec75964_910_1_409 ec75964_910_1_52 ec75964_910_1_123 (nat_lit 425) (ec75964_910_1_404 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec75964_910_1_475)) (ec75964_910_1_410 ec75964_910_1_27 ec75964_910_1_193 (nat_lit 32) (ec75964_910_1_406 ec75964_910_1_30 ec75964_910_1_27 ec75964_910_1_352 ec75964_910_1_402)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec75964_910_1_105 ec75964_910_1_334 (Nat.add ec75964_910_1_295 ec75964_910_1_432) ec75964_910_1_75 ec75964_910_1_48 (Nat.mul (nat_lit 425) ec75964_910_1_158) (Nat.mul (nat_lit 32) ec75964_910_1_184) (ec75964_910_1_360 ec75964_910_1_52 ec75964_910_1_158 (nat_lit 425) (ec75964_910_1_356 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec75964_910_1_474)) (ec75964_910_1_358 ec75964_910_1_27 ec75964_910_1_184 (nat_lit 32) (ec75964_910_1_355 ec75964_910_1_2 ec75964_910_1_27 ec75964_910_1_154 ec75964_910_1_467)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec75964_910_1_363 ec75964_910_1_295 ec75964_910_1_432 Bool.false Bool.false (ec75964_910_1_361 ec75964_910_1_282 Bool.false (nat_lit 127) (ec75964_910_1_362 ec75964_910_1_52 ec75964_910_1_24 ec75964_910_1_167 ec75964_910_1_211 ec75964_910_1_479 (ec75964_910_1_356 ec75964_910_1_42 ec75964_910_1_24 ec75964_910_1_248 ec75964_910_1_457) (ec75964_910_1_288 ec75964_910_1_24 ec75964_910_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec75964_910_1_24 ec75964_910_1_251 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec75964_910_1_363 ec75964_910_1_308 ec75964_910_1_349 Bool.false Bool.false (ec75964_910_1_362 ec75964_910_1_77 ec75964_910_1_50 ec75964_910_1_192 ec75964_910_1_245 (ec75964_910_1_358 ec75964_910_1_52 ec75964_910_1_167 (nat_lit 297) ec75964_910_1_479) (ec75964_910_1_360 ec75964_910_1_26 ec75964_910_1_228 (nat_lit 32) (ec75964_910_1_356 ec75964_910_1_64 ec75964_910_1_26 ec75964_910_1_302 ec75964_910_1_357)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec75964_910_1_68 ec75964_910_1_301 (Nat.add ec75964_910_1_296 ec75964_910_1_298) ec75964_910_1_77 ec75964_910_1_50 (Nat.mul (nat_lit 297) ec75964_910_1_100) (Nat.mul (nat_lit 32) ec75964_910_1_137) (ec75964_910_1_325 ec75964_910_1_52 ec75964_910_1_100 (nat_lit 297) (ec75964_910_1_317 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec75964_910_1_460)) (ec75964_910_1_323 ec75964_910_1_26 ec75964_910_1_137 (nat_lit 32) (ec75964_910_1_321 ec75964_910_1_5 ec75964_910_1_26 ec75964_910_1_150 ec75964_910_1_444)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_910_1_320 ec75964_910_1_296 ec75964_910_1_298 Bool.false Bool.false (ec75964_910_1_324 ec75964_910_1_274 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec75964_910_1_320 ec75964_910_1_77 ec75964_910_1_45 ec75964_910_1_173 ec75964_910_1_221 (ec75964_910_1_323 ec75964_910_1_52 ec75964_910_1_110 (nat_lit 297) (ec75964_910_1_321 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec75964_910_1_460)) (ec75964_910_1_325 ec75964_910_1_23 ec75964_910_1_203 (nat_lit 128) (ec75964_910_1_317 ec75964_910_1_39 ec75964_910_1_23 ec75964_910_1_247 ec75964_910_1_319)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec75964_910_1_60 ec75964_910_1_336 (Nat.add ec75964_910_1_261 ec75964_910_1_293) ec75964_910_1_77 ec75964_910_1_45 (Nat.mul (nat_lit 297) ec75964_910_1_118) (Nat.mul (nat_lit 128) ec75964_910_1_198) (ec75964_910_1_372 ec75964_910_1_52 ec75964_910_1_118 (nat_lit 297) (ec75964_910_1_368 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec75964_910_1_470)) (ec75964_910_1_371 ec75964_910_1_23 ec75964_910_1_198 (nat_lit 128) (ec75964_910_1_364 ec75964_910_1_41 ec75964_910_1_23 ec75964_910_1_314 ec75964_910_1_367)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_910_1_369 ec75964_910_1_261 ec75964_910_1_293 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_910_1_369 ec75964_910_1_249 Bool.false (nat_lit 593) (ec75964_910_1_370 ec75964_910_1_52 ec75964_910_1_251 ec75964_910_1_116 ec75964_910_1_169 (ec75964_910_1_364 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec75964_910_1_470) (ec75964_910_1_368 ec75964_910_1_22 ec75964_910_1_251 ec75964_910_1_144 ec75964_910_1_458) ec75964_910_1_385)) (ec75964_910_1_370 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec75964_910_1_251) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec75964_910_1_23) ec75964_910_1_200 ec75964_910_1_214 (ec75964_910_1_371 ec75964_910_1_251 ec75964_910_1_163 (nat_lit 594) (ec75964_910_1_364 ec75964_910_1_22 ec75964_910_1_251 ec75964_910_1_144 ec75964_910_1_458)) (ec75964_910_1_372 ec75964_910_1_23 ec75964_910_1_189 (nat_lit 256) (ec75964_910_1_368 ec75964_910_1_41 ec75964_910_1_23 ec75964_910_1_314 ec75964_910_1_367)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1))))) (ec75964_910_1_324 ec75964_910_1_278 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_910_1_320 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec75964_910_1_23) ec75964_910_1_26 ec75964_910_1_222 ec75964_910_1_161 (ec75964_910_1_323 ec75964_910_1_23 ec75964_910_1_202 (nat_lit 4) (ec75964_910_1_321 ec75964_910_1_39 ec75964_910_1_23 ec75964_910_1_247 ec75964_910_1_319)) (ec75964_910_1_317 ec75964_910_1_5 ec75964_910_1_26 ec75964_910_1_150 ec75964_910_1_444) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))))) (ec75964_910_1_361 ec75964_910_1_339 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_910_1_353 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec75964_910_1_47 ec75964_910_1_26) ec75964_910_1_27 ec75964_910_1_310 ec75964_910_1_201 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec75964_910_1_353 ec75964_910_1_47 ec75964_910_1_26 ec75964_910_1_236 ec75964_910_1_235 (ec75964_910_1_358 ec75964_910_1_24 ec75964_910_1_210 (nat_lit 4) (ec75964_910_1_355 ec75964_910_1_42 ec75964_910_1_24 ec75964_910_1_248 ec75964_910_1_457)) (ec75964_910_1_355 ec75964_910_1_64 ec75964_910_1_26 ec75964_910_1_302 ec75964_910_1_357)) (ec75964_910_1_356 ec75964_910_1_2 ec75964_910_1_27 ec75964_910_1_154 ec75964_910_1_467) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_910_1_403 ec75964_910_1_272 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_910_1_403 ec75964_910_1_27 ec75964_910_1_316 ec75964_910_1_180 ec75964_910_1_147 (ec75964_910_1_404 ec75964_910_1_30 ec75964_910_1_27 ec75964_910_1_352 ec75964_910_1_402) (ec75964_910_1_406 ec75964_910_1_3 ec75964_910_1_316 ec75964_910_1_143 ec75964_910_1_463) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec75964_910_1_313 Bool.false (nat_lit 10000) (nat_lit 1) ec75964_910_1_292)))

theorem ec75964_910_1_489 :
    @LE.le Real Real.instLE ec75964_910_1_75 ec75964_910_1_322 :=
  ec75964_910_1_121 ec75964_910_1_397 ec75964_910_1_359 ec75964_910_1_75 ec75964_910_1_322 ec75964_910_1_164 ec75964_910_1_197 (ec75964_910_1_410 ec75964_910_1_52 ec75964_910_1_119 (nat_lit 425) (ec75964_910_1_406 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec75964_910_1_475)) (ec75964_910_1_409 ec75964_910_1_316 ec75964_910_1_155 (nat_lit 32) (ec75964_910_1_404 ec75964_910_1_3 ec75964_910_1_316 ec75964_910_1_143 ec75964_910_1_463)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec75964_910_1_488

theorem ec75964_910_1_490 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_407 q p) (Nat.add ec75964_910_1_136 ec75964_910_1_215) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_416 q p ec75964_910_1_75 ec75964_910_1_322 ec75964_910_1_136 ec75964_910_1_215 (ec75964_910_1_415 q p ec75964_910_1_52 ec75964_910_1_123 (nat_lit 425) (ec75964_910_1_413 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec75964_910_1_473 q p))) (ec75964_910_1_414 q p ec75964_910_1_316 ec75964_910_1_193 (nat_lit 32) (ec75964_910_1_411 q p ec75964_910_1_30 ec75964_910_1_316 (ec75964_910_1_252 q p) (ec75964_910_1_412 q p))) ec75964_910_1_489

theorem ec75964_910_1_491 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_407 q p) ec75964_910_1_291 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_407 q p) (Nat.add ec75964_910_1_283 ec75964_910_1_291) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_910_1_407 q p) ec75964_910_1_283 ec75964_910_1_291 Bool.false Bool.false (ec75964_910_1_490 q p)

theorem ec75964_910_1_492 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_407 q p) (Nat.add ec75964_910_1_283 ec75964_910_1_291) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_491 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_910_1_407 q p) ec75964_910_1_272 Bool.false (nat_lit 31) (ec75964_910_1_416 q p ec75964_910_1_316 (ec75964_910_1_38 q p) ec75964_910_1_180 ec75964_910_1_147 (ec75964_910_1_413 q p ec75964_910_1_30 ec75964_910_1_316 (ec75964_910_1_252 q p) (ec75964_910_1_412 q p)) (ec75964_910_1_411 q p ec75964_910_1_3 (ec75964_910_1_38 q p) ec75964_910_1_143 (ec75964_910_1_464 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec75964_910_1_313 (ec75964_910_1_18 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec75964_910_1_43 ec75964_910_1_348 (Nat.add ec75964_910_1_177 ec75964_910_1_240) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_910_1_313 (nat_lit 0) (ec75964_910_1_46 ec75964_910_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec75964_910_1_373) (ec75964_910_1_379 ec75964_910_1_13 ec75964_910_1_313 ec75964_910_1_140 ec75964_910_1_376) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_910_1_373 ec75964_910_1_177 ec75964_910_1_240 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_910_1_373 ec75964_910_1_104 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec75964_910_1_373 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_910_1_52 (nat_lit 0) ec75964_910_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec75964_910_1_373) (ec75964_910_1_381 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec75964_910_1_461) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_910_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec75964_910_1_52) ec75964_910_1_313 ec75964_910_1_109 ec75964_910_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec75964_910_1_373 ec75964_910_1_52 ec75964_910_1_61 (nat_lit 10000) (ec75964_910_1_379 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec75964_910_1_461)) (ec75964_910_1_381 ec75964_910_1_13 ec75964_910_1_313 ec75964_910_1_140 ec75964_910_1_376) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec75964_910_1_313 ec75964_910_1_52 Bool.false (nat_lit 10000) (nat_lit 0) ec75964_910_1_292)))))))

theorem ec75964_910_1_493 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec75964_910_1_75 (ec75964_910_1_67 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_121 (ec75964_910_1_398 q p) ec75964_910_1_359 ec75964_910_1_75 (ec75964_910_1_67 q p) ec75964_910_1_164 ec75964_910_1_197 (ec75964_910_1_414 q p ec75964_910_1_52 ec75964_910_1_119 (nat_lit 425) (ec75964_910_1_411 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec75964_910_1_473 q p))) (ec75964_910_1_415 q p (ec75964_910_1_38 q p) ec75964_910_1_155 (nat_lit 32) (ec75964_910_1_413 q p ec75964_910_1_3 (ec75964_910_1_38 q p) ec75964_910_1_143 (ec75964_910_1_464 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec75964_910_1_492 q p)

theorem ec75964_910_1_494 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_380 q p) (Nat.add ec75964_910_1_135 ec75964_910_1_208) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_910_1_380 q p) ec75964_910_1_75 (ec75964_910_1_67 q p) ec75964_910_1_135 ec75964_910_1_208 (ec75964_910_1_386 q p ec75964_910_1_52 ec75964_910_1_95 (nat_lit 425) (ec75964_910_1_374 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec75964_910_1_469 q p))) (ec75964_910_1_382 q p (ec75964_910_1_38 q p) ec75964_910_1_148 (nat_lit 32) (ec75964_910_1_378 q p ec75964_910_1_11 (ec75964_910_1_38 q p) ec75964_910_1_162 (ec75964_910_1_459 q p))) (ec75964_910_1_493 q p)

theorem ec75964_910_1_495 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_380 q p) (Nat.mul (Nat.succ (nat_lit 3)) ec75964_910_1_264) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_383 q p ec75964_910_1_264 Bool.false (nat_lit 3) (ec75964_910_1_494 q p)

theorem ec75964_910_1_496 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_380 q p) ec75964_910_1_297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_380 q p) (Nat.add ec75964_910_1_286 ec75964_910_1_297) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_910_1_380 q p) ec75964_910_1_286 ec75964_910_1_297 Bool.false Bool.false (ec75964_910_1_495 q p)

theorem ec75964_910_1_497 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_380 q p) (Nat.add ec75964_910_1_286 ec75964_910_1_297) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_496 q p (ec75964_910_1_383 q p ec75964_910_1_275 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec75964_910_1_380 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec75964_910_1_38 q p)) (ec75964_910_1_254 q p) ec75964_910_1_199 ec75964_910_1_185 (ec75964_910_1_386 q p (ec75964_910_1_38 q p) ec75964_910_1_168 (nat_lit 4) (ec75964_910_1_374 q p ec75964_910_1_11 (ec75964_910_1_38 q p) ec75964_910_1_162 (ec75964_910_1_459 q p))) (ec75964_910_1_378 q p ec75964_910_1_35 (ec75964_910_1_254 q p) (ec75964_910_1_250 q p) (ec75964_910_1_375 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec75964_910_1_18 q p) ec75964_910_1_40 (@Eq.refl Bool Bool.true)).2.2.1))

theorem ec75964_910_1_498 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec75964_910_1_75 (ec75964_910_1_262 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7440) ec75964_910_1_55 (ec75964_910_1_340 q p) (Nat.add ec75964_910_1_286 ec75964_910_1_297) ec75964_910_1_75 (ec75964_910_1_262 q p) (Nat.mul (nat_lit 425) ec75964_910_1_99) (Nat.mul (nat_lit 8) ec75964_910_1_204) (ec75964_910_1_382 q p ec75964_910_1_52 ec75964_910_1_99 (nat_lit 425) (ec75964_910_1_378 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7440)) (ec75964_910_1_469 q p))) (ec75964_910_1_386 q p (ec75964_910_1_254 q p) ec75964_910_1_204 (nat_lit 8) (ec75964_910_1_374 q p ec75964_910_1_35 (ec75964_910_1_254 q p) (ec75964_910_1_250 q p) (ec75964_910_1_375 q p))) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (ec75964_910_1_497 q p)

theorem ec75964_910_1_499 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_421 q p) (Nat.add ec75964_910_1_134 ec75964_910_1_218) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_910_1_421 q p) ec75964_910_1_75 (ec75964_910_1_262 q p) ec75964_910_1_134 ec75964_910_1_218 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec75964_910_1_421 q p) ec75964_910_1_52 ec75964_910_1_112 (nat_lit 425) (ec75964_910_1_418 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec75964_910_1_476 q p))) (ec75964_910_1_422 q p (ec75964_910_1_254 q p) ec75964_910_1_205 (nat_lit 8) (ec75964_910_1_419 q p ec75964_910_1_32 (ec75964_910_1_254 q p) (ec75964_910_1_326 q p) (ec75964_910_1_420 q p))) (ec75964_910_1_498 q p)

theorem ec75964_910_1_500 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_421 q p) ec75964_910_1_287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_421 q p) (Nat.add ec75964_910_1_279 ec75964_910_1_287) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_910_1_421 q p) ec75964_910_1_279 ec75964_910_1_287 Bool.false Bool.false (ec75964_910_1_499 q p)

theorem ec75964_910_1_501 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_421 q p) (Nat.add ec75964_910_1_279 ec75964_910_1_287) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_500 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec75964_910_1_421 q p) ec75964_910_1_269 Bool.false (nat_lit 7) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_910_1_421 q p) (ec75964_910_1_267 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_910_1_254 q p)) ec75964_910_1_174 ec75964_910_1_194 (ec75964_910_1_418 q p ec75964_910_1_7 (ec75964_910_1_267 q p) ec75964_910_1_152 (ec75964_910_1_466 q p)) (ec75964_910_1_418 q p ec75964_910_1_32 (ec75964_910_1_254 q p) (ec75964_910_1_326 q p) (ec75964_910_1_420 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec75964_910_1_246 q p)).1))

theorem ec75964_910_1_502 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec75964_910_1_281 q p) ec75964_910_1_122 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1764) ec75964_910_1_71 (ec75964_910_1_400 q p) (Nat.add ec75964_910_1_279 ec75964_910_1_287) (ec75964_910_1_281 q p) ec75964_910_1_122 (Nat.mul (nat_lit 8) ec75964_910_1_156) ec75964_910_1_145 (ec75964_910_1_422 q p (ec75964_910_1_267 q p) ec75964_910_1_156 (nat_lit 8) (ec75964_910_1_419 q p ec75964_910_1_7 (ec75964_910_1_267 q p) ec75964_910_1_152 (ec75964_910_1_466 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_910_1_421 q p) ec75964_910_1_75 ec75964_910_1_145 (ec75964_910_1_422 q p ec75964_910_1_52 ec75964_910_1_101 (nat_lit 425) (ec75964_910_1_419 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec75964_910_1_476 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec75964_910_1_501 q p)

theorem ec75964_910_1_503 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_438 q p) (Nat.add ec75964_910_1_238 ec75964_910_1_179) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_443 q p (ec75964_910_1_281 q p) ec75964_910_1_122 ec75964_910_1_238 ec75964_910_1_179 (ec75964_910_1_442 q p (ec75964_910_1_267 q p) ec75964_910_1_229 (nat_lit 8) (ec75964_910_1_435 q p ec75964_910_1_59 (ec75964_910_1_267 q p) ec75964_910_1_350 (ec75964_910_1_436 q p))) (ec75964_910_1_442 q p ec75964_910_1_52 ec75964_910_1_133 (nat_lit 425) (ec75964_910_1_435 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3460)) (ec75964_910_1_483 q p))) (ec75964_910_1_502 q p)

theorem ec75964_910_1_504 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_438 q p) ec75964_910_1_294 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_438 q p) (Nat.add ec75964_910_1_309 ec75964_910_1_294) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_440 q p ec75964_910_1_309 ec75964_910_1_294 Bool.false Bool.false (ec75964_910_1_503 q p)

theorem ec75964_910_1_505 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_438 q p) (Nat.add ec75964_910_1_309 ec75964_910_1_294) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_504 q p (ec75964_910_1_439 q p ec75964_910_1_276 Bool.false (nat_lit 423) (ec75964_910_1_443 q p ec75964_910_1_251 ec75964_910_1_52 ec75964_910_1_219 ec75964_910_1_146 (ec75964_910_1_435 q p ec75964_910_1_29 ec75964_910_1_251 ec75964_910_1_260 (ec75964_910_1_472 q p)) (ec75964_910_1_485 q p) ec75964_910_1_384))

theorem ec75964_910_1_506 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_438 q p) ec75964_910_1_306 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_438 q p) (Nat.add ec75964_910_1_394 ec75964_910_1_306) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_440 q p ec75964_910_1_394 ec75964_910_1_306 Bool.false Bool.true (ec75964_910_1_505 q p)

theorem ec75964_910_1_507 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_438 q p) (Nat.add ec75964_910_1_394 ec75964_910_1_306) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_506 q p (ec75964_910_1_440 q p ec75964_910_1_237 ec75964_910_1_188 Bool.false Bool.true (ec75964_910_1_439 q p ec75964_910_1_212 Bool.false (nat_lit 7) (ec75964_910_1_443 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_910_1_92 (nat_lit 0) ec75964_910_1_181 (ec75964_910_1_441 q p) (ec75964_910_1_434 q p ec75964_910_1_4 ec75964_910_1_92 ec75964_910_1_171 (ec75964_910_1_481 q p)) ec75964_910_1_176)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec75964_910_1_438 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_910_1_52 (nat_lit 0) ec75964_910_1_146 (ec75964_910_1_441 q p) (ec75964_910_1_485 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

theorem ec75964_910_1_508 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec75964_910_1_337 q p) ec75964_910_1_92 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 3460) ec75964_910_1_96 (ec75964_910_1_431 q p) (Nat.add ec75964_910_1_394 ec75964_910_1_306) (ec75964_910_1_337 q p) ec75964_910_1_92 (Nat.add ec75964_910_1_226 ec75964_910_1_227) (ec75964_910_1_128 ec75964_910_1_4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_910_1_438 q p) (ec75964_910_1_267 q p) ec75964_910_1_259 ec75964_910_1_226 ec75964_910_1_227 (ec75964_910_1_434 q p ec75964_910_1_59 (ec75964_910_1_267 q p) ec75964_910_1_350 (ec75964_910_1_436 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_910_1_438 q p) ec75964_910_1_251 ec75964_910_1_217 (nat_lit 53) (ec75964_910_1_434 q p ec75964_910_1_29 ec75964_910_1_251 ec75964_910_1_260 (ec75964_910_1_472 q p)))) (ec75964_910_1_435 q p ec75964_910_1_4 ec75964_910_1_92 ec75964_910_1_171 (ec75964_910_1_481 q p)) (nat_lit 7) (@Eq.refl Bool Bool.true) (ec75964_910_1_507 q p)

theorem ec75964_910_1_509 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec75964_910_1_52 (ec75964_910_1_265 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec75964_910_1_52 (ec75964_910_1_265 q p)) ec75964_910_1_92 (ec75964_910_1_337 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 53) ec75964_910_1_52 (ec75964_910_1_257 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec75964_910_1_508 q p)

theorem ec75964_910_1_510 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec75964_910_1_265 q p) ec75964_910_1_52 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec75964_910_1_52 (ec75964_910_1_265 q p) (ec75964_910_1_509 q p)

theorem ec75964_910_1_511 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_450 q p) (Nat.add ec75964_910_1_242 ec75964_910_1_170) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_453 q p (ec75964_910_1_265 q p) ec75964_910_1_52 ec75964_910_1_242 ec75964_910_1_170 (ec75964_910_1_454 q p (ec75964_910_1_257 q p) ec75964_910_1_231 (nat_lit 9007199254740992) (ec75964_910_1_447 q p ec75964_910_1_56 (ec75964_910_1_257 q p) (ec75964_910_1_433 q p) (ec75964_910_1_451 q p))) (ec75964_910_1_487 q p) (ec75964_910_1_510 q p)

theorem ec75964_910_1_512 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_450 q p) ec75964_910_1_423 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec75964_910_1_450 q p) (Nat.add ec75964_910_1_300 ec75964_910_1_423) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec75964_910_1_452 q p ec75964_910_1_300 ec75964_910_1_423 Bool.true Bool.true (ec75964_910_1_511 q p)

theorem ec75964_910_1_562 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec75964_910_1_345 q p) (ec75964_910_1_25 q)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec75964_910_1_345 q p) (ec75964_910_1_25 q))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 288230376151711736) ec75964_910_1_69 (ec75964_910_1_351 q p) (Nat.add ec75964_910_1_365 ec75964_910_1_333) (ec75964_910_1_553 q p ec75964_910_1_365 ec75964_910_1_333 Bool.true Bool.true (ec75964_910_1_553 q p ec75964_910_1_289 ec75964_910_1_290 Bool.false Bool.true (ec75964_910_1_514 q p ec75964_910_1_268 Bool.false (nat_lit 9007199254740991) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_910_1_525 q p) (ec75964_910_1_541 q p) ec75964_910_1_52 ec75964_910_1_213 ec75964_910_1_97 (ec75964_910_1_529 q p (ec75964_910_1_520 q p) ec75964_910_1_196 (nat_lit 2) (ec75964_910_1_516 q p ec75964_910_1_28 (ec75964_910_1_520 q p) (ec75964_910_1_519 q p) (ec75964_910_1_535 q p))) (ec75964_910_1_531 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLt ec75964_910_1_52 (ec75964_910_1_541 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.revLt (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec75964_910_1_52 (ec75964_910_1_541 q p)) ec75964_910_1_92 (ec75964_910_1_561 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) ec75964_910_1_52 (ec75964_910_1_520 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 16) ec75964_910_1_114 (ec75964_910_1_401 q p) (Nat.add ec75964_910_1_271 ec75964_910_1_338) (ec75964_910_1_561 q p) ec75964_910_1_92 (Nat.add ec75964_910_1_132 ec75964_910_1_239) (ec75964_910_1_130 ec75964_910_1_36) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_910_1_543 q p) (ec75964_910_1_548 q p) ec75964_910_1_258 ec75964_910_1_132 ec75964_910_1_239 (ec75964_910_1_539 q p (nat_lit 1) (ec75964_910_1_548 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec75964_910_1_557 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_910_1_543 q p) ec75964_910_1_251 ec75964_910_1_230 (nat_lit 1) (ec75964_910_1_539 q p ec75964_910_1_65 ec75964_910_1_251 (ec75964_910_1_551 q p) (ec75964_910_1_545 q p)))) (ec75964_910_1_555 q p ec75964_910_1_36 ec75964_910_1_92 (ec75964_910_1_528 q p) (ec75964_910_1_559 q p)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec75964_910_1_526 q p ec75964_910_1_271 ec75964_910_1_338 Bool.false Bool.false (ec75964_910_1_515 q p (ec75964_910_1_548 q p) ec75964_910_1_63 ec75964_910_1_153 ec75964_910_1_187 (ec75964_910_1_555 q p (nat_lit 1) (ec75964_910_1_548 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec75964_910_1_557 q p)) (ec75964_910_1_555 q p ec75964_910_1_10 ec75964_910_1_52 (ec75964_910_1_558 q p) (ec75964_910_1_517 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec75964_910_1_62 (ec75964_910_1_329 q p) (Nat.add ec75964_910_1_273 ec75964_910_1_256) (ec75964_910_1_548 q p) ec75964_910_1_63 (ec75964_910_1_76 (nat_lit 1)) ec75964_910_1_157 (ec75964_910_1_536 q p (nat_lit 1) (ec75964_910_1_548 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec75964_910_1_522 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec75964_910_1_560 q p) ec75964_910_1_52 ec75964_910_1_157 (ec75964_910_1_536 q p ec75964_910_1_16 ec75964_910_1_52 (ec75964_910_1_542 q p) (ec75964_910_1_550 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec75964_910_1_560 q p) ec75964_910_1_273 ec75964_910_1_256 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec75964_910_1_560 q p) ec75964_910_1_52 (ec75964_910_1_527 q p) ec75964_910_1_172 ec75964_910_1_182 (ec75964_910_1_538 q p ec75964_910_1_16 ec75964_910_1_52 (ec75964_910_1_542 q p) (ec75964_910_1_550 q p)) (ec75964_910_1_536 q p ec75964_910_1_31 (ec75964_910_1_527 q p) (ec75964_910_1_523 q p) (ec75964_910_1_549 q p)) (ec75964_910_1_288 (ec75964_910_1_527 q p) ec75964_910_1_385 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec75964_910_1_244 (ec75964_910_1_552 q p) (ec75964_910_1_53 (ec75964_910_1_8 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec75964_910_1_31 ec75964_910_1_311 (Nat.add ec75964_910_1_175 ec75964_910_1_243) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_910_1_244 (nat_lit 0) (ec75964_910_1_44 ec75964_910_1_16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec75964_910_1_328) (ec75964_910_1_330 ec75964_910_1_16 ec75964_910_1_244 ec75964_910_1_142 ec75964_910_1_331) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec75964_910_1_328 ec75964_910_1_175 ec75964_910_1_243 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec75964_910_1_328 ec75964_910_1_108 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec75964_910_1_328 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_910_1_52 (nat_lit 0) ec75964_910_1_57 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec75964_910_1_328) (ec75964_910_1_332 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_910_1_445) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec75964_910_1_328 ec75964_910_1_78 ec75964_910_1_244 ec75964_910_1_106 ec75964_910_1_102 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec75964_910_1_328 ec75964_910_1_52 ec75964_910_1_66 (nat_lit 2) (ec75964_910_1_330 (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec75964_910_1_445)) (ec75964_910_1_332 ec75964_910_1_16 ec75964_910_1_244 ec75964_910_1_142 ec75964_910_1_331) ec75964_910_1_304)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_910_1_560 q p) (ec75964_910_1_548 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec75964_910_1_527 q p)) ec75964_910_1_93 ec75964_910_1_191 (ec75964_910_1_538 q p (nat_lit 1) (ec75964_910_1_548 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec75964_910_1_522 q p)) (ec75964_910_1_538 q p ec75964_910_1_31 (ec75964_910_1_527 q p) (ec75964_910_1_523 q p) (ec75964_910_1_549 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec75964_910_1_552 q p)).1)))) (ec75964_910_1_526 q p ec75964_910_1_303 ec75964_910_1_233 Bool.false Bool.false (ec75964_910_1_515 q p ec75964_910_1_251 ec75964_910_1_52 ec75964_910_1_234 ec75964_910_1_206 (ec75964_910_1_555 q p ec75964_910_1_65 ec75964_910_1_251 (ec75964_910_1_551 q p) (ec75964_910_1_545 q p)) (ec75964_910_1_539 q p ec75964_910_1_10 ec75964_910_1_52 (ec75964_910_1_558 q p) (ec75964_910_1_517 q p)) ec75964_910_1_384) (ec75964_910_1_515 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_910_1_92 (nat_lit 0) ec75964_910_1_223 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_910_1_543 q p)) (ec75964_910_1_539 q p ec75964_910_1_36 ec75964_910_1_92 (ec75964_910_1_528 q p) (ec75964_910_1_559 q p)) ec75964_910_1_176)))))))) (ec75964_910_1_514 q p ec75964_910_1_266 Bool.true (nat_lit 1) (ec75964_910_1_544 q p ec75964_910_1_74 (ec75964_910_1_556 q p) ec75964_910_1_160 ec75964_910_1_195 (ec75964_910_1_529 q p ec75964_910_1_52 ec75964_910_1_94 (nat_lit 18014398509481983) (ec75964_910_1_516 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 288230376151711736)) (ec75964_910_1_471 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_910_1_525 q p) (ec75964_910_1_532 q p) ec75964_910_1_139 (nat_lit 9007199254740992) (ec75964_910_1_547 q p ec75964_910_1_20 (ec75964_910_1_532 q p) ec75964_910_1_166 (ec75964_910_1_554 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 180143985094819840) ec75964_910_1_120 (ec75964_910_1_446 q p) (Nat.add ec75964_910_1_300 ec75964_910_1_423) ec75964_910_1_74 (ec75964_910_1_556 q p) (Nat.mul (nat_lit 18014398509481983) ec75964_910_1_170) (Nat.mul (nat_lit 9007199254740992) ec75964_910_1_216) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec75964_910_1_537 q p) ec75964_910_1_52 ec75964_910_1_170 (nat_lit 18014398509481983) (ec75964_910_1_487 q p)) (ec75964_910_1_546 q p (ec75964_910_1_532 q p) ec75964_910_1_216 (nat_lit 9007199254740992) (ec75964_910_1_513 q p ec75964_910_1_37 (ec75964_910_1_532 q p) (ec75964_910_1_530 q p) (ec75964_910_1_518 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec75964_910_1_512 q p (ec75964_910_1_452 q p ec75964_910_1_299 ec75964_910_1_341 Bool.true Bool.false (ec75964_910_1_521 q p ec75964_910_1_280 Bool.true (nat_lit 9007199254740991) (ec75964_910_1_453 q p ec75964_910_1_78 (ec75964_910_1_540 q p) ec75964_910_1_186 ec75964_910_1_183 (ec75964_910_1_546 q p ec75964_910_1_52 ec75964_910_1_138 (nat_lit 2) (ec75964_910_1_513 q p (nat_lit 1) ec75964_910_1_52 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 180143985094819840)) (ec75964_910_1_486 q p))) (ec75964_910_1_533 q p ec75964_910_1_19 (ec75964_910_1_540 q p) ec75964_910_1_149 (ec75964_910_1_534 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec75964_910_1_78 (ec75964_910_1_25 q) (ec75964_910_1_540 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec75964_910_1_78 ec75964_910_1_244 (ec75964_910_1_25 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec75964_910_1_244 ec75964_910_1_78 ec75964_910_1_304) (ec75964_910_1_53 q (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_ge q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec75964_910_1_540 q p) (ec75964_910_1_25 q) h)))) (ec75964_910_1_521 q p ec75964_910_1_335 Bool.false (nat_lit 9007199254740991) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_910_1_537 q p) (ec75964_910_1_540 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec75964_910_1_532 q p) (ec75964_910_1_524 q p)) ec75964_910_1_207 ec75964_910_1_307 (ec75964_910_1_513 q p ec75964_910_1_19 (ec75964_910_1_540 q p) ec75964_910_1_149 (ec75964_910_1_534 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec75964_910_1_537 q p) (ec75964_910_1_532 q p) (ec75964_910_1_524 q p) ec75964_910_1_220 ec75964_910_1_232 (ec75964_910_1_533 q p ec75964_910_1_37 (ec75964_910_1_532 q p) (ec75964_910_1_530 q p) (ec75964_910_1_518 q p)) (ec75964_910_1_533 q p ec75964_910_1_56 (ec75964_910_1_524 q p) (ec75964_910_1_433 q p) (ec75964_910_1_451 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.add_rule (ec75964_910_1_253 q p) (ec75964_910_1_524 q p)))))))))) (ec75964_910_1_553 q p ec75964_910_1_209 ec75964_910_1_285 Bool.true Bool.false (ec75964_910_1_514 q p ec75964_910_1_141 Bool.true (nat_lit 27021597764222973) (ec75964_910_1_544 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec75964_910_1_52 (nat_lit 0) ec75964_910_1_97 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec75964_910_1_525 q p)) (ec75964_910_1_531 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec75964_910_1_514 q p ec75964_910_1_270 Bool.false (nat_lit 18014398509481983) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec75964_910_1_525 q p) (ec75964_910_1_532 q p) (ec75964_910_1_520 q p) ec75964_910_1_165 ec75964_910_1_190 (ec75964_910_1_516 q p ec75964_910_1_20 (ec75964_910_1_532 q p) ec75964_910_1_166 (ec75964_910_1_554 q p)) (ec75964_910_1_547 q p ec75964_910_1_28 (ec75964_910_1_520 q p) (ec75964_910_1_519 q p) (ec75964_910_1_535 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec75964_910_1_532 q p) (ec75964_910_1_520 q p) Bool.false (nat_lit 1) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec75964_910_1_52 (ec75964_910_1_520 q p) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one)))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Use this window for both Tag and Peel. -/
def lowWindow (p : Params q) : Window p where
  left := 1 / p.k - (p.B ^ 4)⁻¹
  right := 1 / p.k + (p.B ^ 4)⁻¹
  left_bound := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec75964_876_1_693 q p) (ec75964_876_1_952 q p)) (ec75964_876_1_1787 q p))
  right_bound := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec75964_910_1_345 q p) (ec75964_910_1_25 q)) (ec75964_910_1_562 q p))

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Propagate_Potential
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
attribute [-simp] _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Line.pair_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Activation.Tent.mask_headProfile _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.coe_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.mem_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_toPL _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Graded.degreeView_rel _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.cell_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Low.dest_comap _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_none _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.clause_some _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.profile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.scale_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.shift_headProfile_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Mask.sideProfile_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.coord_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_s _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.of_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.zero_coord _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_neg _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_of _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_smul _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.eval_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finInf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.PL.finSup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.dual_site _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.add_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.finset_inf'_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.inf_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.sup_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_add _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_inf _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_sup _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.toPL_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.zero_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page1 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.fold_page2 _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.norm_tip _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_one _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_reflY _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_symm _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Reflection.Mirror.reflY_zero _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psiPL_apply _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_C _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.SeriesBlocks.renameEquiv_X _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_read _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.rel_withLows _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_append _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_cons _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.hinges_nil _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.scaleSites_one _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.fee_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_eq_zero _root_.OAI.NumberTheory.Transcendence.PeriodRelations.Score.rate_zero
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

theorem ec62705_1028_1_602 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec62705_1028_1_434 (Nat.add ec62705_1028_1_339 ec62705_1028_1_317) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec62705_1028_1_434 ec62705_1028_1_339 ec62705_1028_1_317 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec62705_1028_1_434 ec62705_1028_1_80 ec62705_1028_1_53 ec62705_1028_1_236 ec62705_1028_1_265 (ec62705_1028_1_443 ec62705_1028_1_55 ec62705_1028_1_168 (nat_lit 425) (ec62705_1028_1_435 ec62705_1028_1_1 ec62705_1028_1_55 ec62705_1028_1_375 ec62705_1028_1_562)) (ec62705_1028_1_440 ec62705_1028_1_23 ec62705_1028_1_247 (nat_lit 32) (ec62705_1028_1_433 ec62705_1028_1_28 ec62705_1028_1_23 ec62705_1028_1_387 ec62705_1028_1_436)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec62705_1028_1_111 ec62705_1028_1_376 (Nat.add ec62705_1028_1_343 ec62705_1028_1_461) ec62705_1028_1_80 ec62705_1028_1_53 (Nat.mul (nat_lit 425) ec62705_1028_1_196) (Nat.mul (nat_lit 32) ec62705_1028_1_230) (ec62705_1028_1_398 ec62705_1028_1_55 ec62705_1028_1_196 (nat_lit 425) (ec62705_1028_1_391 (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec62705_1028_1_571)) (ec62705_1028_1_397 ec62705_1028_1_23 ec62705_1028_1_230 (nat_lit 32) (ec62705_1028_1_393 ec62705_1028_1_11 ec62705_1028_1_23 ec62705_1028_1_207 ec62705_1028_1_565)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec62705_1028_1_400 ec62705_1028_1_343 ec62705_1028_1_461 Bool.false Bool.false (ec62705_1028_1_399 ec62705_1028_1_320 Bool.false (nat_lit 127) (ec62705_1028_1_396 ec62705_1028_1_55 ec62705_1028_1_22 ec62705_1028_1_185 ec62705_1028_1_261 ec62705_1028_1_581 (ec62705_1028_1_391 ec62705_1028_1_35 ec62705_1028_1_22 ec62705_1028_1_285 ec62705_1028_1_556) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec62705_1028_1_55 ec62705_1028_1_288 ec62705_1028_1_22 ec62705_1028_1_421 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec62705_1028_1_22 ec62705_1028_1_288 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec62705_1028_1_400 ec62705_1028_1_349 ec62705_1028_1_384 Bool.false Bool.false (ec62705_1028_1_396 ec62705_1028_1_104 ec62705_1028_1_54 ec62705_1028_1_229 ec62705_1028_1_281 (ec62705_1028_1_397 ec62705_1028_1_55 ec62705_1028_1_185 (nat_lit 297) ec62705_1028_1_581) (ec62705_1028_1_398 ec62705_1028_1_24 ec62705_1028_1_279 (nat_lit 32) (ec62705_1028_1_391 ec62705_1028_1_75 ec62705_1028_1_24 ec62705_1028_1_347 ec62705_1028_1_395)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec62705_1028_1_78 ec62705_1028_1_348 (Nat.add ec62705_1028_1_341 ec62705_1028_1_344) ec62705_1028_1_104 ec62705_1028_1_54 (Nat.mul (nat_lit 297) ec62705_1028_1_131) (Nat.mul (nat_lit 32) ec62705_1028_1_180) (ec62705_1028_1_372 ec62705_1028_1_55 ec62705_1028_1_131 (nat_lit 297) (ec62705_1028_1_364 (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec62705_1028_1_560)) (ec62705_1028_1_373 ec62705_1028_1_24 ec62705_1028_1_180 (nat_lit 32) (ec62705_1028_1_369 ec62705_1028_1_2 ec62705_1028_1_24 ec62705_1028_1_195 ec62705_1028_1_498)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec62705_1028_1_365 ec62705_1028_1_341 ec62705_1028_1_344 Bool.false Bool.false (ec62705_1028_1_371 ec62705_1028_1_327 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec62705_1028_1_365 ec62705_1028_1_104 ec62705_1028_1_56 ec62705_1028_1_212 ec62705_1028_1_271 (ec62705_1028_1_373 ec62705_1028_1_55 ec62705_1028_1_144 (nat_lit 297) (ec62705_1028_1_369 (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec62705_1028_1_560)) (ec62705_1028_1_372 ec62705_1028_1_25 ec62705_1028_1_243 (nat_lit 128) (ec62705_1028_1_364 ec62705_1028_1_30 ec62705_1028_1_25 ec62705_1028_1_287 ec62705_1028_1_366)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec62705_1028_1_57 ec62705_1028_1_378 (Nat.add ec62705_1028_1_300 ec62705_1028_1_338) ec62705_1028_1_104 ec62705_1028_1_56 (Nat.mul (nat_lit 297) ec62705_1028_1_110) (Nat.mul (nat_lit 128) ec62705_1028_1_232) (ec62705_1028_1_407 ec62705_1028_1_55 ec62705_1028_1_110 (nat_lit 297) (ec62705_1028_1_405 (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec62705_1028_1_566)) (ec62705_1028_1_408 ec62705_1028_1_25 ec62705_1028_1_232 (nat_lit 128) (ec62705_1028_1_401 ec62705_1028_1_43 ec62705_1028_1_25 ec62705_1028_1_356 ec62705_1028_1_403)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec62705_1028_1_404 ec62705_1028_1_300 ec62705_1028_1_338 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec62705_1028_1_404 ec62705_1028_1_289 Bool.false (nat_lit 593) (ec62705_1028_1_406 ec62705_1028_1_55 ec62705_1028_1_288 ec62705_1028_1_157 ec62705_1028_1_187 (ec62705_1028_1_401 (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec62705_1028_1_566) (ec62705_1028_1_405 ec62705_1028_1_9 ec62705_1028_1_288 ec62705_1028_1_206 ec62705_1028_1_558) ec62705_1028_1_421)) (ec62705_1028_1_406 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec62705_1028_1_288) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec62705_1028_1_25) ec62705_1028_1_246 ec62705_1028_1_272 (ec62705_1028_1_408 ec62705_1028_1_288 ec62705_1028_1_205 (nat_lit 594) (ec62705_1028_1_401 ec62705_1028_1_9 ec62705_1028_1_288 ec62705_1028_1_206 ec62705_1028_1_558)) (ec62705_1028_1_407 ec62705_1028_1_25 ec62705_1028_1_249 (nat_lit 256) (ec62705_1028_1_405 ec62705_1028_1_43 ec62705_1028_1_25 ec62705_1028_1_356 ec62705_1028_1_403)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1))))) (ec62705_1028_1_371 ec62705_1028_1_325 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec62705_1028_1_365 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec62705_1028_1_25) ec62705_1028_1_24 ec62705_1028_1_273 ec62705_1028_1_169 (ec62705_1028_1_373 ec62705_1028_1_25 ec62705_1028_1_225 (nat_lit 4) (ec62705_1028_1_369 ec62705_1028_1_30 ec62705_1028_1_25 ec62705_1028_1_287 ec62705_1028_1_366)) (ec62705_1028_1_364 ec62705_1028_1_2 ec62705_1028_1_24 ec62705_1028_1_195 ec62705_1028_1_498) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))))) (ec62705_1028_1_399 ec62705_1028_1_379 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec62705_1028_1_394 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_1028_1_50 ec62705_1028_1_24) ec62705_1028_1_23 ec62705_1028_1_353 ec62705_1028_1_237 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec62705_1028_1_394 ec62705_1028_1_50 ec62705_1028_1_24 ec62705_1028_1_277 ec62705_1028_1_278 (ec62705_1028_1_397 ec62705_1028_1_22 ec62705_1028_1_275 (nat_lit 4) (ec62705_1028_1_393 ec62705_1028_1_35 ec62705_1028_1_22 ec62705_1028_1_285 ec62705_1028_1_556)) (ec62705_1028_1_393 ec62705_1028_1_75 ec62705_1028_1_24 ec62705_1028_1_347 ec62705_1028_1_395)) (ec62705_1028_1_391 ec62705_1028_1_11 ec62705_1028_1_23 ec62705_1028_1_207 ec62705_1028_1_565) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec62705_1028_1_434 ec62705_1028_1_298 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec62705_1028_1_434 ec62705_1028_1_23 ec62705_1028_1_361 ec62705_1028_1_235 ec62705_1028_1_159 (ec62705_1028_1_435 ec62705_1028_1_28 ec62705_1028_1_23 ec62705_1028_1_387 ec62705_1028_1_436) (ec62705_1028_1_433 (nat_lit 1) ec62705_1028_1_361 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec62705_1028_1_574) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec62705_1028_1_355 Bool.false (nat_lit 10000) (nat_lit 1) ec62705_1028_1_337)))

theorem ec62705_1028_1_603 :
    @LE.le Real Real.instLE ec62705_1028_1_80 ec62705_1028_1_368 :=
  ec62705_1028_1_152 ec62705_1028_1_425 (Nat.add ec62705_1028_1_339 ec62705_1028_1_317) ec62705_1028_1_80 ec62705_1028_1_368 (Nat.mul (nat_lit 425) ec62705_1028_1_202) (Nat.mul (nat_lit 32) ec62705_1028_1_139) (ec62705_1028_1_440 ec62705_1028_1_55 ec62705_1028_1_202 (nat_lit 425) (ec62705_1028_1_433 ec62705_1028_1_1 ec62705_1028_1_55 ec62705_1028_1_375 ec62705_1028_1_562)) (ec62705_1028_1_443 ec62705_1028_1_361 ec62705_1028_1_139 (nat_lit 32) (ec62705_1028_1_435 (nat_lit 1) ec62705_1028_1_361 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec62705_1028_1_574)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec62705_1028_1_602

theorem ec62705_1028_1_604 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_441 q p) (Nat.add ec62705_1028_1_178 ec62705_1028_1_248) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_446 q p ec62705_1028_1_80 ec62705_1028_1_368 ec62705_1028_1_178 ec62705_1028_1_248 (ec62705_1028_1_447 q p ec62705_1028_1_55 ec62705_1028_1_139 (nat_lit 425) (ec62705_1028_1_442 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec62705_1028_1_575 q p))) (ec62705_1028_1_445 q p ec62705_1028_1_361 ec62705_1028_1_202 (nat_lit 32) (ec62705_1028_1_444 q p ec62705_1028_1_1 ec62705_1028_1_361 ec62705_1028_1_200 (ec62705_1028_1_563 q p))) ec62705_1028_1_603

theorem ec62705_1028_1_605 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_441 q p) ec62705_1028_1_333 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_441 q p) (Nat.add ec62705_1028_1_309 ec62705_1028_1_333) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_441 q p) ec62705_1028_1_309 ec62705_1028_1_333 Bool.false Bool.false (ec62705_1028_1_604 q p)

theorem ec62705_1028_1_606 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_441 q p) (Nat.add ec62705_1028_1_309 ec62705_1028_1_333) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_605 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_441 q p) ec62705_1028_1_316 Bool.false (nat_lit 31) (ec62705_1028_1_446 q p ec62705_1028_1_361 (ec62705_1028_1_45 q p) ec62705_1028_1_168 ec62705_1028_1_247 (ec62705_1028_1_442 q p ec62705_1028_1_1 ec62705_1028_1_361 ec62705_1028_1_200 (ec62705_1028_1_563 q p)) (ec62705_1028_1_444 q p ec62705_1028_1_28 (ec62705_1028_1_45 q p) ec62705_1028_1_388 (ec62705_1028_1_439 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec62705_1028_1_355 (ec62705_1028_1_19 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec62705_1028_1_44 ec62705_1028_1_385 (Nat.add ec62705_1028_1_224 ec62705_1028_1_282) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_1028_1_355 (nat_lit 0) (ec62705_1028_1_48 ec62705_1028_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec62705_1028_1_414) (ec62705_1028_1_413 ec62705_1028_1_13 ec62705_1028_1_355 ec62705_1028_1_170 ec62705_1028_1_417) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec62705_1028_1_414 ec62705_1028_1_224 ec62705_1028_1_282 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec62705_1028_1_414 ec62705_1028_1_142 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec62705_1028_1_414 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_1028_1_55 (nat_lit 0) ec62705_1028_1_76 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec62705_1028_1_414) (ec62705_1028_1_410 (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec62705_1028_1_561) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec62705_1028_1_414 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec62705_1028_1_55) ec62705_1028_1_355 ec62705_1028_1_151 ec62705_1028_1_154 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec62705_1028_1_414 ec62705_1028_1_55 ec62705_1028_1_60 (nat_lit 10000) (ec62705_1028_1_413 (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec62705_1028_1_561)) (ec62705_1028_1_410 ec62705_1028_1_13 ec62705_1028_1_355 ec62705_1028_1_170 ec62705_1028_1_417) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec62705_1028_1_355 ec62705_1028_1_55 Bool.false (nat_lit 10000) (nat_lit 0) ec62705_1028_1_337)))))))

theorem ec62705_1028_1_607 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec62705_1028_1_80 (ec62705_1028_1_77 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_152 (ec62705_1028_1_430 q p) (Nat.add ec62705_1028_1_309 ec62705_1028_1_333) ec62705_1028_1_80 (ec62705_1028_1_77 q p) (Nat.mul (nat_lit 425) ec62705_1028_1_159) (Nat.mul (nat_lit 32) ec62705_1028_1_235) (ec62705_1028_1_445 q p ec62705_1028_1_55 ec62705_1028_1_159 (nat_lit 425) (ec62705_1028_1_444 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec62705_1028_1_575 q p))) (ec62705_1028_1_447 q p (ec62705_1028_1_45 q p) ec62705_1028_1_235 (nat_lit 32) (ec62705_1028_1_442 q p ec62705_1028_1_28 (ec62705_1028_1_45 q p) ec62705_1028_1_388 (ec62705_1028_1_439 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec62705_1028_1_606 q p)

theorem ec62705_1028_1_608 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_416 q p) (Nat.add ec62705_1028_1_193 ec62705_1028_1_262) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec62705_1028_1_416 q p) ec62705_1028_1_80 (ec62705_1028_1_77 q p) ec62705_1028_1_193 ec62705_1028_1_262 (ec62705_1028_1_422 q p ec62705_1028_1_55 ec62705_1028_1_133 (nat_lit 425) (ec62705_1028_1_411 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec62705_1028_1_568 q p))) (ec62705_1028_1_423 q p (ec62705_1028_1_45 q p) ec62705_1028_1_242 (nat_lit 32) (ec62705_1028_1_418 q p ec62705_1028_1_37 (ec62705_1028_1_45 q p) (ec62705_1028_1_357 q p) (ec62705_1028_1_419 q p))) (ec62705_1028_1_607 q p)

theorem ec62705_1028_1_609 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_416 q p) (Nat.mul (Nat.succ (nat_lit 1)) ec62705_1028_1_324) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_420 q p ec62705_1028_1_324 Bool.false (nat_lit 1) (ec62705_1028_1_608 q p)

theorem ec62705_1028_1_610 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_416 q p) ec62705_1028_1_340 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_416 q p) (Nat.add ec62705_1028_1_342 ec62705_1028_1_340) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_416 q p) ec62705_1028_1_342 ec62705_1028_1_340 Bool.false Bool.false (ec62705_1028_1_609 q p)

theorem ec62705_1028_1_611 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_416 q p) (Nat.add ec62705_1028_1_342 ec62705_1028_1_340) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_610 q p (ec62705_1028_1_420 q p ec62705_1028_1_326 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_1028_1_416 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec62705_1028_1_45 q p)) (ec62705_1028_1_293 q p) ec62705_1028_1_274 ec62705_1028_1_182 (ec62705_1028_1_422 q p (ec62705_1028_1_45 q p) ec62705_1028_1_241 (nat_lit 2) (ec62705_1028_1_411 q p ec62705_1028_1_37 (ec62705_1028_1_45 q p) (ec62705_1028_1_357 q p) (ec62705_1028_1_419 q p))) (ec62705_1028_1_418 q p ec62705_1028_1_17 (ec62705_1028_1_293 q p) ec62705_1028_1_214 (ec62705_1028_1_559 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec62705_1028_1_19 q p) ec62705_1028_1_40 (@Eq.refl Bool Bool.true)).2.2.1))

theorem ec62705_1028_1_612 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec62705_1028_1_80 (ec62705_1028_1_302 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 3784) ec62705_1028_1_69 (ec62705_1028_1_380 q p) (Nat.add ec62705_1028_1_342 ec62705_1028_1_340) ec62705_1028_1_80 (ec62705_1028_1_302 q p) (Nat.mul (nat_lit 425) ec62705_1028_1_121) (Nat.mul (nat_lit 16) ec62705_1028_1_197) (ec62705_1028_1_423 q p ec62705_1028_1_55 ec62705_1028_1_121 (nat_lit 425) (ec62705_1028_1_418 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3784)) (ec62705_1028_1_568 q p))) (ec62705_1028_1_422 q p (ec62705_1028_1_293 q p) ec62705_1028_1_197 (nat_lit 16) (ec62705_1028_1_411 q p ec62705_1028_1_17 (ec62705_1028_1_293 q p) ec62705_1028_1_214 (ec62705_1028_1_559 q p))) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (ec62705_1028_1_611 q p)

theorem ec62705_1028_1_613 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_451 q p) (Nat.add ec62705_1028_1_215 ec62705_1028_1_263) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec62705_1028_1_451 q p) ec62705_1028_1_80 (ec62705_1028_1_302 q p) ec62705_1028_1_215 ec62705_1028_1_263 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_451 q p) ec62705_1028_1_55 ec62705_1028_1_140 (nat_lit 425) (ec62705_1028_1_452 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) (ec62705_1028_1_576 q p))) (ec62705_1028_1_453 q p (ec62705_1028_1_293 q p) ec62705_1028_1_255 (nat_lit 16) (ec62705_1028_1_450 q p ec62705_1028_1_29 (ec62705_1028_1_293 q p) (ec62705_1028_1_370 q p) (ec62705_1028_1_448 q p))) (ec62705_1028_1_612 q p)

theorem ec62705_1028_1_614 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_451 q p) ec62705_1028_1_334 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_451 q p) (Nat.add ec62705_1028_1_323 ec62705_1028_1_334) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_451 q p) ec62705_1028_1_323 ec62705_1028_1_334 Bool.false Bool.false (ec62705_1028_1_613 q p)

theorem ec62705_1028_1_615 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_451 q p) (Nat.add ec62705_1028_1_323 ec62705_1028_1_334) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_1028_1_614 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_451 q p) ec62705_1028_1_304 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec62705_1028_1_451 q p) (ec62705_1028_1_308 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_1028_1_293 q p)) ec62705_1028_1_209 ec62705_1028_1_231 (ec62705_1028_1_452 q p ec62705_1028_1_10 (ec62705_1028_1_308 q p) ec62705_1028_1_179 (ec62705_1028_1_564 q p)) (ec62705_1028_1_452 q p ec62705_1028_1_29 (ec62705_1028_1_293 q p) (ec62705_1028_1_370 q p) (ec62705_1028_1_448 q p)) (ec62705_1028_1_291 q p).1))

theorem ec62705_1028_1_616 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec62705_1028_1_329 q p) ec62705_1028_1_113 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_432 q p) (Nat.add ec62705_1028_1_323 ec62705_1028_1_334) (ec62705_1028_1_329 q p) ec62705_1028_1_113 ec62705_1028_1_251 ec62705_1028_1_192 (ec62705_1028_1_453 q p (ec62705_1028_1_308 q p) ec62705_1028_1_183 (nat_lit 16) (ec62705_1028_1_450 q p ec62705_1028_1_10 (ec62705_1028_1_308 q p) ec62705_1028_1_179 (ec62705_1028_1_564 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec62705_1028_1_451 q p) ec62705_1028_1_80 ec62705_1028_1_192 (ec62705_1028_1_453 q p ec62705_1028_1_55 ec62705_1028_1_149 (nat_lit 425) (ec62705_1028_1_450 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) (ec62705_1028_1_576 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec62705_1028_1_615 q p)

theorem ec62705_1028_1_617 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_520 q p) (Nat.add ec62705_1028_1_267 ec62705_1028_1_215) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec62705_1028_1_520 q p) (ec62705_1028_1_329 q p) ec62705_1028_1_113 ec62705_1028_1_267 ec62705_1028_1_215 (ec62705_1028_1_523 q p (ec62705_1028_1_308 q p) ec62705_1028_1_231 (nat_lit 16) (ec62705_1028_1_521 q p ec62705_1028_1_29 (ec62705_1028_1_308 q p) (ec62705_1028_1_459 q p) (ec62705_1028_1_522 q p))) (ec62705_1028_1_523 q p ec62705_1028_1_55 ec62705_1028_1_140 (nat_lit 425) (ec62705_1028_1_521 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) (ec62705_1028_1_591 q p))) (ec62705_1028_1_616 q p)

theorem ec62705_1028_1_618 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_520 q p) ec62705_1028_1_331 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_1028_1_520 q p) (Nat.add ec62705_1028_1_322 ec62705_1028_1_331) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_520 q p) ec62705_1028_1_322 ec62705_1028_1_331 Bool.false Bool.true (ec62705_1028_1_617 q p)

theorem ec62705_1028_1_723 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real Real.instLE (ec62705_1028_1_297 q p) (ec62705_1028_1_424 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real Real.instLE (ec62705_1028_1_297 q p) (ec62705_1028_1_424 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_471 q p) (Nat.add ec62705_1028_1_377 ec62705_1028_1_374) (ec62705_1028_1_666 q p ec62705_1028_1_377 ec62705_1028_1_374 Bool.true Bool.true (ec62705_1028_1_666 q p ec62705_1028_1_322 ec62705_1028_1_276 Bool.true Bool.false (ec62705_1028_1_713 q p (ec62705_1028_1_624 q p) ec62705_1028_1_113 ec62705_1028_1_267 ec62705_1028_1_215 (ec62705_1028_1_664 q p (ec62705_1028_1_635 q p) ec62705_1028_1_231 (nat_lit 16) (ec62705_1028_1_644 q p ec62705_1028_1_29 (ec62705_1028_1_635 q p) ec62705_1028_1_301 (ec62705_1028_1_648 q p))) (ec62705_1028_1_664 q p ec62705_1028_1_55 ec62705_1028_1_140 (nat_lit 425) (ec62705_1028_1_644 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) (ec62705_1028_1_683 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1828) ec62705_1028_1_67 (ec62705_1028_1_501 q p) (ec62705_1028_1_330 ec62705_1028_1_331) (ec62705_1028_1_624 q p) ec62705_1028_1_113 ec62705_1028_1_251 ec62705_1028_1_192 (ec62705_1028_1_646 q p (ec62705_1028_1_635 q p) ec62705_1028_1_183 (nat_lit 16) (ec62705_1028_1_714 q p ec62705_1028_1_10 (ec62705_1028_1_635 q p) ec62705_1028_1_179 (ec62705_1028_1_662 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM
    (ec62705_1028_1_663 q p) ec62705_1028_1_80 ec62705_1028_1_192 (ec62705_1028_1_646 q p ec62705_1028_1_55 ec62705_1028_1_149 (nat_lit 425) (ec62705_1028_1_714 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) (ec62705_1028_1_591 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec62705_1028_1_618 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_663 q p) ec62705_1028_1_306 Bool.true (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_663 q p) (ec62705_1028_1_635 q p) (ec62705_1028_1_711 q p) ec62705_1028_1_209 ec62705_1028_1_255 (ec62705_1028_1_521 q p ec62705_1028_1_10 (ec62705_1028_1_635 q p) ec62705_1028_1_179 (ec62705_1028_1_662 q p)) (ec62705_1028_1_714 q p ec62705_1028_1_29 (ec62705_1028_1_711 q p) (ec62705_1028_1_459 q p) (ec62705_1028_1_522 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec62705_1028_1_631 q p) (ec62705_1028_1_715 q p) (ec62705_1028_1_722 q p h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_689 q p) (Nat.add ec62705_1028_1_184 ec62705_1028_1_382) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_1028_1_631 q p) (nat_lit 0) ec62705_1028_1_174 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec62705_1028_1_619 q p)) (ec62705_1028_1_712 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec62705_1028_1_553 q p ec62705_1028_1_184 ec62705_1028_1_382 Bool.true Bool.false
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_619 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_1028_1_55 (nat_lit 0) ec62705_1028_1_150 (ec62705_1028_1_555 q p) (ec62705_1028_1_625 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec62705_1028_1_675 q p))))))))) (ec62705_1028_1_682 q p ec62705_1028_1_228 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec62705_1028_1_478 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_1028_1_107 (nat_lit 0) ec62705_1028_1_183 (ec62705_1028_1_641 q p) (ec62705_1028_1_681 q p ec62705_1028_1_10 ec62705_1028_1_107 ec62705_1028_1_179 (ec62705_1028_1_698 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec62705_1028_1_107 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true))))) (ec62705_1028_1_666 q p ec62705_1028_1_259 ec62705_1028_1_331 Bool.true Bool.true (ec62705_1028_1_682 q p ec62705_1028_1_186 Bool.true (nat_lit 424) (ec62705_1028_1_713 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_1028_1_55 (nat_lit 0) ec62705_1028_1_149 (ec62705_1028_1_641 q p) (ec62705_1028_1_681 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1828)) (ec62705_1028_1_683 q p)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec62705_1028_1_682 q p ec62705_1028_1_306 Bool.true (nat_lit 15) (ec62705_1028_1_713 q p ec62705_1028_1_107
    (ec62705_1028_1_635 q p) ec62705_1028_1_209 ec62705_1028_1_255 (ec62705_1028_1_644 q p ec62705_1028_1_10 ec62705_1028_1_107 ec62705_1028_1_179 (ec62705_1028_1_698 q p)) (ec62705_1028_1_681 q p ec62705_1028_1_29 (ec62705_1028_1_635 q p) ec62705_1028_1_301 (ec62705_1028_1_648 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLt Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 0) ec62705_1028_1_55 (ec62705_1028_1_631 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 596) ec62705_1028_1_34 (ec62705_1028_1_457 q p) (Nat.add ec62705_1028_1_290 ec62705_1028_1_222) ec62705_1028_1_55 (ec62705_1028_1_631 q p) ec62705_1028_1_73 (ec62705_1028_1_47 ec62705_1028_1_12) (ec62705_1028_1_621 q p) (ec62705_1028_1_685 q p ec62705_1028_1_12 (ec62705_1028_1_631 q p) ec62705_1028_1_210 (ec62705_1028_1_626 q p)) (nat_lit 63) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_701 q p) ec62705_1028_1_290 ec62705_1028_1_222 Bool.true Bool.true (ec62705_1028_1_678 q p ec62705_1028_1_82 (ec62705_1028_1_642 q p) ec62705_1028_1_162 ec62705_1028_1_191 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_701 q p) ec62705_1028_1_55 ec62705_1028_1_65 (nat_lit 85) (ec62705_1028_1_685 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 596)) (ec62705_1028_1_567 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP
    (ec62705_1028_1_701 q p) (ec62705_1028_1_631 q p) ec62705_1028_1_143 (nat_lit 64) (ec62705_1028_1_464 q p ec62705_1028_1_12 (ec62705_1028_1_631 q p) ec62705_1028_1_210 (ec62705_1028_1_626 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 852) ec62705_1028_1_74 (ec62705_1028_1_528 q p) (Nat.add ec62705_1028_1_319 ec62705_1028_1_358) ec62705_1028_1_82 (ec62705_1028_1_642 q p) (Nat.mul (nat_lit 85) ec62705_1028_1_114) (Nat.mul (nat_lit 64) ec62705_1028_1_219) (ec62705_1028_1_691 q p ec62705_1028_1_55 ec62705_1028_1_114 (nat_lit 85) (ec62705_1028_1_704 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 852)) (ec62705_1028_1_595 q p))) (ec62705_1028_1_623 q p (ec62705_1028_1_631 q p) ec62705_1028_1_219 (nat_lit 64) (ec62705_1028_1_660 q p ec62705_1028_1_8 (ec62705_1028_1_631 q p) ec62705_1028_1_189 (ec62705_1028_1_687 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_630 q p) ec62705_1028_1_319 ec62705_1028_1_358 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_630 q p) ec62705_1028_1_95 (ec62705_1028_1_673 q p) ec62705_1028_1_181 ec62705_1028_1_268 (ec62705_1028_1_623 q p ec62705_1028_1_55 ec62705_1028_1_137 (nat_lit 21) (ec62705_1028_1_643 q p)) (ec62705_1028_1_691 q p (ec62705_1028_1_717 q p) ec62705_1028_1_245 (nat_lit 64) (ec62705_1028_1_704 q p ec62705_1028_1_26 (ec62705_1028_1_717 q p) (ec62705_1028_1_670 q p)
    (ec62705_1028_1_655 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec62705_1028_1_79 (ec62705_1028_1_472 q p) (Nat.add ec62705_1028_1_307 ec62705_1028_1_345) ec62705_1028_1_95 (ec62705_1028_1_673 q p) (Nat.mul (nat_lit 21) ec62705_1028_1_116) (Nat.mul (nat_lit 64) ec62705_1028_1_244) (ec62705_1028_1_668 q p ec62705_1028_1_55 ec62705_1028_1_116 (nat_lit 21) (ec62705_1028_1_633 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec62705_1028_1_707 q p))) (ec62705_1028_1_703 q p (ec62705_1028_1_717 q p) ec62705_1028_1_244 (nat_lit 64) (ec62705_1028_1_694 q p ec62705_1028_1_31 (ec62705_1028_1_717 q p) (ec62705_1028_1_639 q p) (ec62705_1028_1_709 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_720 q p) ec62705_1028_1_307 ec62705_1028_1_345 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_720 q p) ec62705_1028_1_95 (ec62705_1028_1_632 q p) ec62705_1028_1_167 ec62705_1028_1_226 (ec62705_1028_1_703 q p ec62705_1028_1_55 ec62705_1028_1_125 (nat_lit 21) (ec62705_1028_1_694 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec62705_1028_1_707 q p))) (ec62705_1028_1_668 q p (ec62705_1028_1_715 q p) ec62705_1028_1_173 (nat_lit 16) (ec62705_1028_1_633 q p ec62705_1028_1_6 (ec62705_1028_1_715 q p) ec62705_1028_1_201 (ec62705_1028_1_620 q p))) (ec62705_1028_1_123
    (ec62705_1028_1_499 q p) (Nat.add ec62705_1028_1_311 ec62705_1028_1_336) ec62705_1028_1_95 (ec62705_1028_1_632 q p) ec62705_1028_1_190 (Nat.mul (nat_lit 16) ec62705_1028_1_250) (ec62705_1028_1_699 q p ec62705_1028_1_55 ec62705_1028_1_115 (nat_lit 21) (ec62705_1028_1_708 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212)) (ec62705_1028_1_634 q p))) (ec62705_1028_1_706 q p (ec62705_1028_1_715 q p) ec62705_1028_1_250 (nat_lit 16) (ec62705_1028_1_700 q p ec62705_1028_1_42 (ec62705_1028_1_715 q p) (ec62705_1028_1_637 q p) (ec62705_1028_1_710 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_697 q p) ec62705_1028_1_311 ec62705_1028_1_336 Bool.true Bool.true (ec62705_1028_1_702 q p ec62705_1028_1_95 (ec62705_1028_1_690 q p) ec62705_1028_1_188 ec62705_1028_1_257 (ec62705_1028_1_706 q p ec62705_1028_1_55 ec62705_1028_1_120 (nat_lit 21) (ec62705_1028_1_700 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212)) (ec62705_1028_1_634 q p))) (ec62705_1028_1_699 q p (ec62705_1028_1_631 q p) ec62705_1028_1_194 (nat_lit 16) (ec62705_1028_1_708 q p ec62705_1028_1_4 (ec62705_1028_1_631 q p) ec62705_1028_1_177 (ec62705_1028_1_649 q p))) (ec62705_1028_1_123 (ec62705_1028_1_526 q p) (Nat.add ec62705_1028_1_318 ec62705_1028_1_360) ec62705_1028_1_95 (ec62705_1028_1_690 q p) ec62705_1028_1_190 (Nat.mul (nat_lit 16) ec62705_1028_1_198) (ec62705_1028_1_692 q p ec62705_1028_1_55 ec62705_1028_1_115
    (nat_lit 21) (ec62705_1028_1_652 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 212)) (ec62705_1028_1_594 q p))) (ec62705_1028_1_654 q p (ec62705_1028_1_631 q p) ec62705_1028_1_198 (nat_lit 16) (ec62705_1028_1_677 q p ec62705_1028_1_4 (ec62705_1028_1_631 q p) ec62705_1028_1_177 (ec62705_1028_1_676 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_656 q p) ec62705_1028_1_318 ec62705_1028_1_360 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_656 q p) ec62705_1028_1_93 (ec62705_1028_1_638 q p) ec62705_1028_1_171 ec62705_1028_1_266 (ec62705_1028_1_654 q p ec62705_1028_1_55 ec62705_1028_1_120 (nat_lit 5) (ec62705_1028_1_716 q p)) (ec62705_1028_1_692 q p (ec62705_1028_1_717 q p) ec62705_1028_1_240 (nat_lit 16) (ec62705_1028_1_652 q p ec62705_1028_1_42 (ec62705_1028_1_717 q p) (ec62705_1028_1_637 q p) (ec62705_1028_1_684 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 100) ec62705_1028_1_63 (ec62705_1028_1_473 q p) (Nat.add ec62705_1028_1_313 ec62705_1028_1_346) ec62705_1028_1_93 (ec62705_1028_1_638 q p) (Nat.mul (nat_lit 5) ec62705_1028_1_148) (Nat.mul (nat_lit 16) ec62705_1028_1_256) (ec62705_1028_1_688 q p ec62705_1028_1_55 ec62705_1028_1_148 (nat_lit 5) (ec62705_1028_1_719 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 100)) (ec62705_1028_1_627 q p)))
    (ec62705_1028_1_696 q p (ec62705_1028_1_717 q p) ec62705_1028_1_256 (nat_lit 16) (ec62705_1028_1_650 q p ec62705_1028_1_38 (ec62705_1028_1_717 q p) (ec62705_1028_1_680 q p) (ec62705_1028_1_628 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_640 q p) ec62705_1028_1_313 ec62705_1028_1_346 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_640 q p) ec62705_1028_1_93 (ec62705_1028_1_647 q p) ec62705_1028_1_213 ec62705_1028_1_239 (ec62705_1028_1_696 q p ec62705_1028_1_55 ec62705_1028_1_132 (nat_lit 5) (ec62705_1028_1_650 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 100)) (ec62705_1028_1_627 q p))) (ec62705_1028_1_688 q p (ec62705_1028_1_715 q p) ec62705_1028_1_203 (nat_lit 4) (ec62705_1028_1_719 q p ec62705_1028_1_5 (ec62705_1028_1_715 q p) ec62705_1028_1_208 (ec62705_1028_1_645 q p))) (ec62705_1028_1_124 (ec62705_1028_1_500 q p) (Nat.add ec62705_1028_1_310 ec62705_1028_1_332) ec62705_1028_1_93 (ec62705_1028_1_647 q p) ec62705_1028_1_217 (Nat.mul (nat_lit 4) ec62705_1028_1_227) (ec62705_1028_1_657 q p ec62705_1028_1_55 ec62705_1028_1_127 (nat_lit 5) (ec62705_1028_1_651 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec62705_1028_1_659 q p))) (ec62705_1028_1_721 q p (ec62705_1028_1_715 q p) ec62705_1028_1_227 (nat_lit 4) (ec62705_1028_1_658 q p ec62705_1028_1_36 (ec62705_1028_1_715 q p)
    (ec62705_1028_1_669 q p) (ec62705_1028_1_674 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_1028_1_629 q p) ec62705_1028_1_310 ec62705_1028_1_332 Bool.true Bool.true (ec62705_1028_1_661 q p ec62705_1028_1_93 (ec62705_1028_1_665 q p) ec62705_1028_1_204 ec62705_1028_1_254 (ec62705_1028_1_721 q p ec62705_1028_1_55 ec62705_1028_1_160 (nat_lit 5) (ec62705_1028_1_658 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec62705_1028_1_659 q p))) (ec62705_1028_1_657 q p (ec62705_1028_1_631 q p) ec62705_1028_1_172 (nat_lit 4) (ec62705_1028_1_651 q p ec62705_1028_1_18 (ec62705_1028_1_631 q p) ec62705_1028_1_175 (ec62705_1028_1_718 q p))) (ec62705_1028_1_124 (ec62705_1028_1_527 q p) (Nat.add ec62705_1028_1_314 ec62705_1028_1_359) ec62705_1028_1_93 (ec62705_1028_1_665 q p) ec62705_1028_1_217 (Nat.mul (nat_lit 4) ec62705_1028_1_216) (ec62705_1028_1_667 q p ec62705_1028_1_55 ec62705_1028_1_127 (nat_lit 5) (ec62705_1028_1_705 q p (nat_lit 1) ec62705_1028_1_55 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec62705_1028_1_592 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_1028_1_693 q p) (ec62705_1028_1_631 q p) ec62705_1028_1_216 (nat_lit 4) (ec62705_1028_1_679 q p ec62705_1028_1_18 (ec62705_1028_1_631 q p) ec62705_1028_1_175 (ec62705_1028_1_622 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum
    (ec62705_1028_1_693 q p) ec62705_1028_1_314 ec62705_1028_1_359 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_1028_1_693 q p) ec62705_1028_1_55 (ec62705_1028_1_636 q p) ec62705_1028_1_160 ec62705_1028_1_260 (ec62705_1028_1_672 q p) (ec62705_1028_1_667 q p (ec62705_1028_1_717 q p) ec62705_1028_1_252 (nat_lit 4) (ec62705_1028_1_705 q p ec62705_1028_1_36 (ec62705_1028_1_717 q p) (ec62705_1028_1_669 q p) (ec62705_1028_1_671 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec62705_1028_1_55 (ec62705_1028_1_715 q p) (ec62705_1028_1_636 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS ec62705_1028_1_55 (ec62705_1028_1_631 q p) (ec62705_1028_1_715 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec62705_1028_1_72 (ec62705_1028_1_689 q p) ec62705_1028_1_382 ec62705_1028_1_55 (ec62705_1028_1_631 q p) ec62705_1028_1_150 ec62705_1028_1_174 (ec62705_1028_1_625 q p) (ec62705_1028_1_712 q p) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec62705_1028_1_675 q p)) (ec62705_1028_1_722 q p h)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec62705_1028_1_636 q p) (ec62705_1028_1_715 q p) (ec62705_1028_1_686 q p)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_693 q p) ec62705_1028_1_351 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_1028_1_693 q p) (ec62705_1028_1_695 q p) (ec62705_1028_1_631 q p) ec62705_1028_1_295 ec62705_1028_1_172 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM
    (ec62705_1028_1_693 q p) ec62705_1028_1_55 (ec62705_1028_1_717 q p) ec62705_1028_1_160 ec62705_1028_1_227 (ec62705_1028_1_672 q p) (ec62705_1028_1_679 q p ec62705_1028_1_36 (ec62705_1028_1_717 q p) (ec62705_1028_1_669 q p) (ec62705_1028_1_671 q p))) (ec62705_1028_1_705 q p ec62705_1028_1_18 (ec62705_1028_1_631 q p) ec62705_1028_1_175 (ec62705_1028_1_622 q p)) (ec62705_1028_1_653 q p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_629 q p) ec62705_1028_1_305 Bool.true (nat_lit 3) (ec62705_1028_1_661 q p (ec62705_1028_1_631 q p) (ec62705_1028_1_715 q p) ec62705_1028_1_216 ec62705_1028_1_252 (ec62705_1028_1_658 q p ec62705_1028_1_18 (ec62705_1028_1_631 q p) ec62705_1028_1_175 (ec62705_1028_1_718 q p)) (ec62705_1028_1_651 q p ec62705_1028_1_36 (ec62705_1028_1_715 q p) (ec62705_1028_1_669 q p) (ec62705_1028_1_674 q p)) (ec62705_1028_1_722 q p h)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_640 q p) ec62705_1028_1_321 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_1028_1_640 q p) (ec62705_1028_1_715 q p) (ec62705_1028_1_636 q p) ec62705_1028_1_220 ec62705_1028_1_270 (ec62705_1028_1_650 q p ec62705_1028_1_5 (ec62705_1028_1_715 q p) ec62705_1028_1_208 (ec62705_1028_1_645 q p)) (ec62705_1028_1_688 q p (ec62705_1028_1_717 q p) ec62705_1028_1_238 (nat_lit 4) (ec62705_1028_1_719 q p ec62705_1028_1_38 (ec62705_1028_1_717 q p) (ec62705_1028_1_680 q p) (ec62705_1028_1_628 q p))) (ec62705_1028_1_686 q p))))))
    (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_656 q p) ec62705_1028_1_350 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_1028_1_656 q p) (ec62705_1028_1_695 q p) (ec62705_1028_1_631 q p) ec62705_1028_1_299 ec62705_1028_1_194 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec62705_1028_1_656 q p) ec62705_1028_1_55 (ec62705_1028_1_717 q p) ec62705_1028_1_120 ec62705_1028_1_250 (ec62705_1028_1_716 q p) (ec62705_1028_1_677 q p ec62705_1028_1_42 (ec62705_1028_1_717 q p) (ec62705_1028_1_637 q p) (ec62705_1028_1_684 q p))) (ec62705_1028_1_652 q p ec62705_1028_1_4 (ec62705_1028_1_631 q p) ec62705_1028_1_177 (ec62705_1028_1_676 q p)) (ec62705_1028_1_653 q p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_697 q p) ec62705_1028_1_312 Bool.true (nat_lit 15) (ec62705_1028_1_702 q p (ec62705_1028_1_631 q p) (ec62705_1028_1_715 q p) ec62705_1028_1_198 ec62705_1028_1_240 (ec62705_1028_1_700 q p ec62705_1028_1_4 (ec62705_1028_1_631 q p) ec62705_1028_1_177 (ec62705_1028_1_649 q p)) (ec62705_1028_1_708 q p ec62705_1028_1_42 (ec62705_1028_1_715 q p) (ec62705_1028_1_637 q p) (ec62705_1028_1_710 q p)) (ec62705_1028_1_722 q p h)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_720 q p) ec62705_1028_1_328 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_1028_1_720 q p) (ec62705_1028_1_715 q p) (ec62705_1028_1_636 q p) ec62705_1028_1_211 ec62705_1028_1_269
    (ec62705_1028_1_694 q p ec62705_1028_1_6 (ec62705_1028_1_715 q p) ec62705_1028_1_201 (ec62705_1028_1_620 q p)) (ec62705_1028_1_668 q p (ec62705_1028_1_717 q p) ec62705_1028_1_233 (nat_lit 4) (ec62705_1028_1_633 q p ec62705_1028_1_31 (ec62705_1028_1_717 q p) (ec62705_1028_1_639 q p) (ec62705_1028_1_709 q p))) (ec62705_1028_1_686 q p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_630 q p) ec62705_1028_1_354 Bool.false (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_1028_1_630 q p) (ec62705_1028_1_695 q p) (ec62705_1028_1_631 q p) ec62705_1028_1_294 ec62705_1028_1_176 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec62705_1028_1_630 q p) ec62705_1028_1_55 (ec62705_1028_1_717 q p) ec62705_1028_1_137 ec62705_1028_1_253 (ec62705_1028_1_643 q p) (ec62705_1028_1_660 q p ec62705_1028_1_26 (ec62705_1028_1_717 q p) (ec62705_1028_1_670 q p) (ec62705_1028_1_655 q p))) (ec62705_1028_1_704 q p ec62705_1028_1_8 (ec62705_1028_1_631 q p) ec62705_1028_1_189 (ec62705_1028_1_687 q p)) (ec62705_1028_1_653 q p)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_1028_1_701 q p) ec62705_1028_1_146 Bool.true (nat_lit 20) (ec62705_1028_1_678 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_1028_1_55 (nat_lit 0) ec62705_1028_1_73 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec62705_1028_1_701 q p)) (ec62705_1028_1_621 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- Use this window for depth propagation. -/
def depthWindow : Window p where
  left := 1 + p.eta / 4
  right := q - p.eta / 4
  left_bound := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec62705_1028_1_297 q p) (ec62705_1028_1_424 q p)) (ec62705_1028_1_723 q p))
  right_bound := sub_le_self _ (by have := p.eta_pos; positivity)

theorem ec62705_2045_1_0 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OfNat.ofNat Real (nat_lit 10) (@instOfNatAtLeastTwo Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat Nat (nat_lit 4) (instOfNatNat (nat_lit 4)))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B_ge q p

theorem ec62705_2045_1_16 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) n)) (@LT.lt Real Real.instLT (ec62705_2045_1_9 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec62705_2045_1_9 q p)

theorem ec62705_2045_1_20 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_9 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_9 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_9 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_9 q p) → @LE.le Real Real.instLE (ec62705_2045_1_9 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec62705_2045_1_9 q p)

@[reducible] noncomputable def ec62705_2045_1_28 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_27

@[reducible] noncomputable def ec62705_2045_1_29 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_23

@[reducible] noncomputable def ec62705_2045_1_32 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_23

@[reducible] noncomputable def ec62705_2045_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_26

@[reducible] noncomputable def ec62705_2045_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_27

@[reducible] noncomputable def ec62705_2045_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_26

@[reducible] noncomputable def ec62705_2045_1_41 :
    Nat :=
  ec62705_2045_1_32 (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_42 :
    Nat :=
  ec62705_2045_1_28 (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_44 :
    Nat :=
  ec62705_2045_1_39 (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_45 :
    Nat :=
  ec62705_2045_1_36 (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_46 :
    Nat :=
  ec62705_2045_1_29 (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_47 :
    Nat :=
  ec62705_2045_1_37 (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_50 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_2045_1_46

@[reducible] noncomputable def ec62705_2045_1_51 :
    Nat :=
  ec62705_2045_1_29 ec62705_2045_1_6

@[reducible] noncomputable def ec62705_2045_1_52 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_2045_1_45

@[reducible] noncomputable def ec62705_2045_1_53 :
    Nat :=
  Nat.mul (nat_lit 2) ec62705_2045_1_41

@[reducible] noncomputable def ec62705_2045_1_55 :
    Nat :=
  ec62705_2045_1_36 ec62705_2045_1_2

@[reducible] noncomputable def ec62705_2045_1_57 :
    Nat :=
  Nat.mul (nat_lit 100) ec62705_2045_1_44

@[reducible] noncomputable def ec62705_2045_1_58 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_2045_1_42

@[reducible] noncomputable def ec62705_2045_1_59 :
    Nat :=
  Nat.mul (nat_lit 10000) ec62705_2045_1_47

@[reducible] noncomputable def ec62705_2045_1_60 :
    Nat :=
  ec62705_2045_1_28 ec62705_2045_1_3

@[reducible] noncomputable def ec62705_2045_1_65 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 99)) ec62705_2045_1_52

@[reducible] noncomputable def ec62705_2045_1_67 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 9999)) ec62705_2045_1_58

@[reducible] noncomputable def ec62705_2045_1_68 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec62705_2045_1_50

theorem ec62705_2045_1_70 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_9 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) ec62705_2045_1_22)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) ec62705_2045_1_22)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec62705_2045_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_9 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_9 q p) → @LE.le Real Real.instLE (ec62705_2045_1_9 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) ec62705_2045_1_22) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec62705_2045_1_20 q p ec62705_2045_1_22 (@Eq.refl Bool Bool.true)).2

@[reducible] noncomputable def ec62705_2045_1_74 :
    Nat :=
  Nat.add ec62705_2045_1_59 ec62705_2045_1_60

@[reducible] noncomputable def ec62705_2045_1_78 :
    Nat :=
  Nat.add ec62705_2045_1_53 ec62705_2045_1_51

@[reducible] noncomputable def ec62705_2045_1_80 :
    Nat :=
  Nat.add ec62705_2045_1_57 ec62705_2045_1_55

theorem ec62705_2045_1_86 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@Inv.inv Real Real.instInv (ec62705_2045_1_82 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_82 q p)))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_82 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec62705_2045_1_82 q p))) (And (@LT.lt Real Real.instLT (ec62705_2045_1_82 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@Inv.inv Real Real.instInv (ec62705_2045_1_82 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_82 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@Inv.inv Real Real.instInv (ec62705_2045_1_82 q p))) (@LE.le Real Real.instLE (ec62705_2045_1_82 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@Inv.inv Real Real.instInv (ec62705_2045_1_82 q p)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec62705_2045_1_82 q p)

theorem ec62705_2045_1_99 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_89 q p) → @LE.le Real Real.instLE (ec62705_2045_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec62705_2045_1_89 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_11 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec62705_2045_1_89 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec62705_2045_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_89 q p) → @LE.le Real Real.instLE (ec62705_2045_1_89 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_11 i) → @LE.le Real Real.instLE (ec62705_2045_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_89 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_11 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_89 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_11 i))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)).2.2.2.2.2

@[reducible] noncomputable def ec62705_2045_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110

@[reducible] noncomputable def ec62705_2045_1_113 :
    Nat :=
  ec62705_2045_1_112 (nat_lit 1)

@[reducible] noncomputable def ec62705_2045_1_114 :
    Nat :=
  ec62705_2045_1_111 (nat_lit 1)

theorem ec62705_2045_1_115 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104 ec62705_2045_1_23 ec62705_2045_1_104 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104

theorem ec62705_2045_1_116 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104

theorem ec62705_2045_1_118 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_23 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104

@[reducible] noncomputable def ec62705_2045_1_119 :
    Nat :=
  Nat.add (nat_lit 0) ec62705_2045_1_114

@[reducible] noncomputable def ec62705_2045_1_120 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_10

theorem ec62705_2045_1_121 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), And (@LE.le Real Real.instLE (ec62705_2045_1_102 q p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_17 q) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec62705_2045_1_102 q p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec62705_2045_1_17 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_102 q p i) → @LE.le Real Real.instLE (ec62705_2045_1_102 q p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_17 q) → @LE.le Real Real.instLE (ec62705_2045_1_17 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_102 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_17 q)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_102 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_17 q)))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)).2.2.2.2.2.2

@[reducible] noncomputable def ec62705_2045_1_122 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_10

@[reducible] noncomputable def ec62705_2045_1_124 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_21

@[reducible] noncomputable def ec62705_2045_1_125 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_21

@[reducible] noncomputable def ec62705_2045_1_126 :
    Nat :=
  Nat.mul (nat_lit 594) ec62705_2045_1_120

@[reducible] noncomputable def ec62705_2045_1_128 :
    Nat :=
  ec62705_2045_1_1 ec62705_2045_1_119

@[reducible] noncomputable def ec62705_2045_1_129 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_48

@[reducible] noncomputable def ec62705_2045_1_130 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_48

@[reducible] noncomputable def ec62705_2045_1_132 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_54

@[reducible] noncomputable def ec62705_2045_1_133 :
    Nat :=
  Nat.mul (nat_lit 60) ec62705_2045_1_130

@[reducible] noncomputable def ec62705_2045_1_134 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_2045_1_130

@[reducible] noncomputable def ec62705_2045_1_135 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_54

theorem ec62705_2045_1_136 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q) ec62705_2045_1_26 (ec62705_2045_1_123 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q)

theorem ec62705_2045_1_137 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_26 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q)

@[reducible] noncomputable def ec62705_2045_1_138 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_64

@[reducible] noncomputable def ec62705_2045_1_139 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_64

theorem ec62705_2045_1_140 :
    ∀ (q d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_26 d) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q)

@[reducible] noncomputable def ec62705_2045_1_143 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_69

@[reducible] noncomputable def ec62705_2045_1_144 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_69

@[reducible] noncomputable def ec62705_2045_1_145 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_72

@[reducible] noncomputable def ec62705_2045_1_146 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_72

@[reducible] noncomputable def ec62705_2045_1_147 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_73

@[reducible] noncomputable def ec62705_2045_1_148 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_73

theorem ec62705_2045_1_149 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_27 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142

@[reducible] noncomputable def ec62705_2045_1_150 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_79

theorem ec62705_2045_1_152 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142 ec62705_2045_1_27 ec62705_2045_1_142 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142

@[reducible] noncomputable def ec62705_2045_1_153 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_79

theorem ec62705_2045_1_154 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40004) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40004) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40004) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_27 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142

@[reducible] noncomputable def ec62705_2045_1_155 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_83

@[reducible] noncomputable def ec62705_2045_1_156 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_83

@[reducible] noncomputable def ec62705_2045_1_157 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_90

@[reducible] noncomputable def ec62705_2045_1_158 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_90

@[reducible] noncomputable def ec62705_2045_1_159 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_91

@[reducible] noncomputable def ec62705_2045_1_160 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_91

@[reducible] noncomputable def ec62705_2045_1_162 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_93

@[reducible] noncomputable def ec62705_2045_1_163 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_93

@[reducible] noncomputable def ec62705_2045_1_164 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_95

@[reducible] noncomputable def ec62705_2045_1_165 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_95

@[reducible] noncomputable def ec62705_2045_1_166 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_98

@[reducible] noncomputable def ec62705_2045_1_167 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_98

@[reducible] noncomputable def ec62705_2045_1_168 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_101

@[reducible] noncomputable def ec62705_2045_1_169 :
    Nat :=
  Nat.mul (nat_lit 2) ec62705_2045_1_166

@[reducible] noncomputable def ec62705_2045_1_170 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_101

@[reducible] noncomputable def ec62705_2045_1_171 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_2045_1_166

@[reducible] noncomputable def ec62705_2045_1_172 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_103

@[reducible] noncomputable def ec62705_2045_1_173 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_103

@[reducible] noncomputable def ec62705_2045_1_174 :
    Nat :=
  ec62705_2045_1_111 ec62705_2045_1_108

@[reducible] noncomputable def ec62705_2045_1_175 :
    Nat :=
  ec62705_2045_1_112 ec62705_2045_1_108

@[reducible] noncomputable def ec62705_2045_1_176 :
    Nat :=
  Nat.mul (nat_lit 2) ec62705_2045_1_175

@[reducible] noncomputable def ec62705_2045_1_177 :
    Nat :=
  Nat.mul (nat_lit 256) ec62705_2045_1_174

@[reducible] noncomputable def ec62705_2045_1_178 :
    Nat :=
  Nat.mul (nat_lit 4) ec62705_2045_1_175

@[reducible] noncomputable def ec62705_2045_1_180 :
    Nat :=
  Nat.add ec62705_2045_1_113 ec62705_2045_1_122

@[reducible] noncomputable def ec62705_2045_1_181 :
    Nat :=
  ec62705_2045_1_1 ec62705_2045_1_180

@[reducible] noncomputable def ec62705_2045_1_182 :
    Nat :=
  Nat.add ec62705_2045_1_134 ec62705_2045_1_125

@[reducible] noncomputable def ec62705_2045_1_183 :
    Nat :=
  Nat.add ec62705_2045_1_124 ec62705_2045_1_132

@[reducible] noncomputable def ec62705_2045_1_184 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_183

@[reducible] noncomputable def ec62705_2045_1_185 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_182

@[reducible] noncomputable def ec62705_2045_1_186 :
    Nat :=
  Nat.add ec62705_2045_1_139 ec62705_2045_1_144

@[reducible] noncomputable def ec62705_2045_1_187 :
    Nat :=
  Nat.add ec62705_2045_1_155 ec62705_2045_1_129

@[reducible] noncomputable def ec62705_2045_1_188 :
    Nat :=
  Nat.add ec62705_2045_1_133 ec62705_2045_1_153

@[reducible] noncomputable def ec62705_2045_1_189 :
    Nat :=
  Nat.add ec62705_2045_1_158 ec62705_2045_1_129

@[reducible] noncomputable def ec62705_2045_1_190 :
    Nat :=
  ec62705_2045_1_8 ec62705_2045_1_187

@[reducible] noncomputable def ec62705_2045_1_191 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_188

@[reducible] noncomputable def ec62705_2045_1_192 :
    Nat :=
  Nat.add ec62705_2045_1_159 ec62705_2045_1_129

@[reducible] noncomputable def ec62705_2045_1_193 :
    Nat :=
  Nat.add ec62705_2045_1_145 ec62705_2045_1_148

@[reducible] noncomputable def ec62705_2045_1_194 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_189

@[reducible] noncomputable def ec62705_2045_1_195 :
    Nat :=
  Nat.add ec62705_2045_1_146 ec62705_2045_1_150

@[reducible] noncomputable def ec62705_2045_1_196 :
    Nat :=
  Nat.add ec62705_2045_1_120 ec62705_2045_1_167

@[reducible] noncomputable def ec62705_2045_1_197 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_192

theorem ec62705_2045_1_198 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104 ec62705_2045_1_6 ec62705_2045_1_61 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104 ec62705_2045_1_6 ec62705_2045_1_76 ec62705_2045_1_61 ec62705_2045_1_115

@[reducible] noncomputable def ec62705_2045_1_199 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 31999)) ec62705_2045_1_196

@[reducible] noncomputable def ec62705_2045_1_200 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_195

@[reducible] noncomputable def ec62705_2045_1_201 :
    Nat :=
  Nat.add ec62705_2045_1_147 ec62705_2045_1_157

@[reducible] noncomputable def ec62705_2045_1_202 :
    Nat :=
  Nat.add ec62705_2045_1_143 ec62705_2045_1_165

@[reducible] noncomputable def ec62705_2045_1_203 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_201

@[reducible] noncomputable def ec62705_2045_1_204 :
    Nat :=
  Nat.add ec62705_2045_1_126 ec62705_2045_1_177

@[reducible] noncomputable def ec62705_2045_1_205 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 124)) ec62705_2045_1_204

@[reducible] noncomputable def ec62705_2045_1_206 :
    Nat :=
  Nat.add ec62705_2045_1_162 ec62705_2045_1_156

@[reducible] noncomputable def ec62705_2045_1_207 :
    Nat :=
  ec62705_2045_1_8 ec62705_2045_1_206

theorem ec62705_2045_1_209 :
    ∀ (q : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q) ec62705_2045_1_2 (ec62705_2045_1_56 q) :=
  fun (q : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q) ec62705_2045_1_2 (ec62705_2045_1_97 q) (ec62705_2045_1_56 q) (ec62705_2045_1_136 q)

@[reducible] noncomputable def ec62705_2045_1_210 :
    Nat :=
  Nat.add ec62705_2045_1_171 ec62705_2045_1_168

@[reducible] noncomputable def ec62705_2045_1_211 :
    Nat :=
  Nat.add ec62705_2045_1_169 ec62705_2045_1_173

@[reducible] noncomputable def ec62705_2045_1_212 :
    Nat :=
  Nat.add ec62705_2045_1_178 ec62705_2045_1_170

@[reducible] noncomputable def ec62705_2045_1_213 :
    Nat :=
  Nat.add ec62705_2045_1_135 ec62705_2045_1_186

@[reducible] noncomputable def ec62705_2045_1_214 :
    Nat :=
  Nat.add ec62705_2045_1_176 ec62705_2045_1_172

@[reducible] noncomputable def ec62705_2045_1_215 :
    Nat :=
  ec62705_2045_1_8 ec62705_2045_1_212

@[reducible] noncomputable def ec62705_2045_1_216 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_213

@[reducible] noncomputable def ec62705_2045_1_217 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_214

@[reducible] noncomputable def ec62705_2045_1_218 :
    Nat :=
  Nat.add ec62705_2045_1_190 ec62705_2045_1_128

@[reducible] noncomputable def ec62705_2045_1_219 :
    Nat :=
  Nat.add ec62705_2045_1_138 ec62705_2045_1_193

theorem ec62705_2045_1_220 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142 ec62705_2045_1_3 ec62705_2045_1_62 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142 ec62705_2045_1_3 ec62705_2045_1_105 ec62705_2045_1_62 ec62705_2045_1_152

@[reducible] noncomputable def ec62705_2045_1_221 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_219

@[reducible] noncomputable def ec62705_2045_1_223 :
    Nat :=
  Nat.add ec62705_2045_1_202 ec62705_2045_1_160

@[reducible] noncomputable def ec62705_2045_1_224 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_223

@[reducible] noncomputable def ec62705_2045_1_226 :
    Nat :=
  Nat.add ec62705_2045_1_210 ec62705_2045_1_163

@[reducible] noncomputable def ec62705_2045_1_227 :
    Nat :=
  Nat.add ec62705_2045_1_185 ec62705_2045_1_200

@[reducible] noncomputable def ec62705_2045_1_228 :
    Nat :=
  ec62705_2045_1_8 ec62705_2045_1_226

@[reducible] noncomputable def ec62705_2045_1_229 :
    Nat :=
  Nat.add ec62705_2045_1_211 ec62705_2045_1_164

@[reducible] noncomputable def ec62705_2045_1_230 :
    Nat :=
  ec62705_2045_1_4 ec62705_2045_1_229

@[reducible] noncomputable def ec62705_2045_1_231 :
    Nat :=
  Nat.add ec62705_2045_1_194 ec62705_2045_1_197

@[reducible] noncomputable def ec62705_2045_1_232 :
    Nat :=
  Nat.add ec62705_2045_1_191 ec62705_2045_1_207

@[reducible] noncomputable def ec62705_2045_1_234 :
    Nat :=
  Nat.add ec62705_2045_1_184 ec62705_2045_1_221

@[reducible] noncomputable def ec62705_2045_1_236 :
    Nat :=
  Nat.add ec62705_2045_1_181 ec62705_2045_1_227

@[reducible] noncomputable def ec62705_2045_1_237 :
    Nat :=
  Nat.add ec62705_2045_1_215 ec62705_2045_1_217

@[reducible] noncomputable def ec62705_2045_1_239 :
    Nat :=
  Nat.add ec62705_2045_1_230 ec62705_2045_1_199

@[reducible] noncomputable def ec62705_2045_1_240 :
    Nat :=
  Nat.add ec62705_2045_1_216 ec62705_2045_1_224

@[reducible] noncomputable def ec62705_2045_1_241 :
    Nat :=
  Nat.add ec62705_2045_1_205 ec62705_2045_1_231

@[reducible] noncomputable def ec62705_2045_1_243 :
    Nat :=
  Nat.add ec62705_2045_1_203 ec62705_2045_1_234

@[reducible] noncomputable def ec62705_2045_1_245 :
    Nat :=
  Nat.add ec62705_2045_1_218 ec62705_2045_1_236

@[reducible] noncomputable def ec62705_2045_1_249 :
    Nat :=
  Nat.add ec62705_2045_1_228 ec62705_2045_1_239

@[reducible] noncomputable def ec62705_2045_1_253 :
    Nat :=
  Nat.add ec62705_2045_1_237 ec62705_2045_1_241

theorem ec62705_2045_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)

theorem ec62705_2045_1_256 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)

theorem ec62705_2045_1_257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 d) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)

theorem ec62705_2045_1_258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1239632) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1239632) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1239632) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) d t :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)

theorem ec62705_2045_1_260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_2045_1_259 q p i)

theorem ec62705_2045_1_261 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec62705_2045_1_259 q p i)

theorem ec62705_2045_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_2045_1_259 q p i)

theorem ec62705_2045_1_263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec62705_2045_1_259 q p i)

theorem ec62705_2045_1_264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_2045_1_259 q p i)

theorem ec62705_2045_1_265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) y l → @LE.le Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec62705_2045_1_259 q p i)

theorem ec62705_2045_1_266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_2045_1_259 q p i)

theorem ec62705_2045_1_267 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_2045_1_259 q p i)

theorem ec62705_2045_1_268 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec62705_2045_1_259 q p i)

@[reducible] noncomputable def ec62705_2045_1_269 :
    Nat :=
  Nat.add ec62705_2045_1_240 ec62705_2045_1_243

theorem ec62705_2045_1_270 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_24 q p)) ec62705_2045_1_130 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec62705_2045_1_24 q p))) (Nat.mul n ec62705_2045_1_130) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_262 q p i (ec62705_2045_1_24 q p) ec62705_2045_1_130

@[reducible] noncomputable def ec62705_2045_1_271 :
    Nat :=
  Nat.add ec62705_2045_1_232 ec62705_2045_1_249

theorem ec62705_2045_1_272 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_2045_1_12) ec62705_2045_1_166 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec62705_2045_1_12)) (Nat.mul n ec62705_2045_1_166) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_262 q p i ec62705_2045_1_12 ec62705_2045_1_166

theorem ec62705_2045_1_273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_2045_1_13) ec62705_2045_1_175 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec62705_2045_1_13)) (Nat.mul n ec62705_2045_1_175) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_262 q p i ec62705_2045_1_13 ec62705_2045_1_175

theorem ec62705_2045_1_274 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_2045_1_76 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec62705_2045_1_23 ec62705_2045_1_104 (Nat.add ec62705_2045_1_68 ec62705_2045_1_78) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_2045_1_76 (nat_lit 0) (ec62705_2045_1_32 ec62705_2045_1_6) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec62705_2045_1_117) (ec62705_2045_1_118 ec62705_2045_1_6 ec62705_2045_1_76 ec62705_2045_1_61 ec62705_2045_1_115) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec62705_2045_1_117 ec62705_2045_1_68 ec62705_2045_1_78 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec62705_2045_1_117 ec62705_2045_1_50 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec62705_2045_1_117 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_2045_1_35 (nat_lit 0) ec62705_2045_1_46 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec62705_2045_1_117) (ec62705_2045_1_116 (nat_lit 1) ec62705_2045_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec62705_2045_1_198) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec62705_2045_1_117 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec62705_2045_1_35) ec62705_2045_1_76 ec62705_2045_1_53 ec62705_2045_1_51 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec62705_2045_1_117 ec62705_2045_1_35 ec62705_2045_1_41 (nat_lit 2) (ec62705_2045_1_118 (nat_lit 1) ec62705_2045_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) ec62705_2045_1_198)) (ec62705_2045_1_116 ec62705_2045_1_6 ec62705_2045_1_76 ec62705_2045_1_61 ec62705_2045_1_115) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec62705_2045_1_76 ec62705_2045_1_35 Bool.false (nat_lit 2) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2)))))

theorem ec62705_2045_1_275 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_2045_1_17 q) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_2045_1_84 (ec62705_2045_1_17 q) ec62705_2045_1_274 (ec62705_2045_1_38 q (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_ge q p))

@[reducible] noncomputable def ec62705_2045_1_276 :
    Nat :=
  Nat.add ec62705_2045_1_245 ec62705_2045_1_271

@[reducible] noncomputable def ec62705_2045_1_277 :
    Nat :=
  Nat.add ec62705_2045_1_253 ec62705_2045_1_269

theorem ec62705_2045_1_278 :
    @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_2045_1_105 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 40004) ec62705_2045_1_27 ec62705_2045_1_142 (Nat.add ec62705_2045_1_67 ec62705_2045_1_74) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_2045_1_105 (nat_lit 0) (ec62705_2045_1_37 ec62705_2045_1_3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec62705_2045_1_151) (ec62705_2045_1_149 ec62705_2045_1_3 ec62705_2045_1_105 ec62705_2045_1_62 ec62705_2045_1_152) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec62705_2045_1_151 ec62705_2045_1_67 ec62705_2045_1_74 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec62705_2045_1_151 ec62705_2045_1_58 Bool.true (nat_lit 9999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec62705_2045_1_151 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_2045_1_35 (nat_lit 0) ec62705_2045_1_42 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec62705_2045_1_151) (ec62705_2045_1_154 (nat_lit 1) ec62705_2045_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec62705_2045_1_220) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec62705_2045_1_151 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000) ec62705_2045_1_35) ec62705_2045_1_105 ec62705_2045_1_59 ec62705_2045_1_60 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec62705_2045_1_151 ec62705_2045_1_35 ec62705_2045_1_47 (nat_lit 10000) (ec62705_2045_1_149 (nat_lit 1) ec62705_2045_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40004)) ec62705_2045_1_220)) (ec62705_2045_1_154 ec62705_2045_1_3 ec62705_2045_1_105 ec62705_2045_1_62 ec62705_2045_1_152) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec62705_2045_1_105 ec62705_2045_1_35 Bool.false (nat_lit 10000) (nat_lit 0) ec62705_2045_1_96)))

theorem ec62705_2045_1_279 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_2045_1_13) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_108) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_108 ec62705_2045_1_13 (ec62705_2045_1_252 q p i) (ec62705_2045_1_256 q p i)

theorem ec62705_2045_1_280 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_108 (ec62705_2045_1_252 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_108 ec62705_2045_1_13 (ec62705_2045_1_252 q p i) (ec62705_2045_1_256 q p i)

theorem ec62705_2045_1_281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_103 (ec62705_2045_1_251 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_103 ec62705_2045_1_15 (ec62705_2045_1_251 q p i) (ec62705_2045_1_280 q p i)

theorem ec62705_2045_1_282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_101 (ec62705_2045_1_250 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_101 ec62705_2045_1_14 (ec62705_2045_1_250 q p i) (ec62705_2045_1_281 q p i)

theorem ec62705_2045_1_283 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_98 (ec62705_2045_1_248 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_98 ec62705_2045_1_12 (ec62705_2045_1_248 q p i) (ec62705_2045_1_282 q p i)

theorem ec62705_2045_1_284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_2045_1_12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_98) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_98 ec62705_2045_1_12 (ec62705_2045_1_248 q p i) (ec62705_2045_1_282 q p i)

theorem ec62705_2045_1_285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_95 (ec62705_2045_1_247 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_95 ec62705_2045_1_19 (ec62705_2045_1_247 q p i) (ec62705_2045_1_283 q p i)

theorem ec62705_2045_1_286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_93 (ec62705_2045_1_246 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_93 ec62705_2045_1_18 (ec62705_2045_1_246 q p i) (ec62705_2045_1_285 q p i)

theorem ec62705_2045_1_287 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_91 (ec62705_2045_1_244 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_91 (ec62705_2045_1_100 q) (ec62705_2045_1_244 q p i) (ec62705_2045_1_286 q p i)

theorem ec62705_2045_1_288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_217 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_215 ec62705_2045_1_217) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_215 ec62705_2045_1_217 Bool.false Bool.false (ec62705_2045_1_266 q p i ec62705_2045_1_212 Bool.false (nat_lit 7935) (ec62705_2045_1_260 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec62705_2045_1_13) ec62705_2045_1_14 ec62705_2045_1_178 ec62705_2045_1_170 (ec62705_2045_1_273 q p i (nat_lit 4) (ec62705_2045_1_279 q p i)) (ec62705_2045_1_257 q p i ec62705_2045_1_101 ec62705_2045_1_14 (ec62705_2045_1_250 q p i) (ec62705_2045_1_281 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true))))

theorem ec62705_2045_1_289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_24 q p) ec62705_2045_1_129 → @LE.le Real Real.instLE (ec62705_2045_1_100 q) (ec62705_2045_1_24 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_159 ec62705_2045_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_265 q p i (ec62705_2045_1_100 q) (ec62705_2045_1_24 q p) ec62705_2045_1_159 ec62705_2045_1_129 (ec62705_2045_1_255 q p i ec62705_2045_1_91 (ec62705_2045_1_100 q) (ec62705_2045_1_244 q p i) (ec62705_2045_1_286 q p i))

theorem ec62705_2045_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_90 (ec62705_2045_1_242 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_90 (ec62705_2045_1_49 q p) (ec62705_2045_1_242 q p i) (ec62705_2045_1_287 q p i)

theorem ec62705_2045_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_49 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_90) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_90 (ec62705_2045_1_49 q p) (ec62705_2045_1_242 q p i) (ec62705_2045_1_287 q p i)

theorem ec62705_2045_1_292 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (ec62705_2045_1_49 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_90) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_90 (ec62705_2045_1_49 q p) (ec62705_2045_1_242 q p i) (ec62705_2045_1_287 q p i)

theorem ec62705_2045_1_293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_2045_1_30 ec62705_2045_1_15)) (Nat.add ec62705_2045_1_169 ec62705_2045_1_173) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_268 q p i ec62705_2045_1_30 ec62705_2045_1_15 ec62705_2045_1_169 ec62705_2045_1_173 (ec62705_2045_1_272 q p i (nat_lit 2) (ec62705_2045_1_284 q p i)) (ec62705_2045_1_255 q p i ec62705_2045_1_103 ec62705_2045_1_15 (ec62705_2045_1_251 q p i) (ec62705_2045_1_280 q p i))

theorem ec62705_2045_1_294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_24 q p) ec62705_2045_1_129 → @LE.le Real Real.instLE (ec62705_2045_1_49 q p) (ec62705_2045_1_24 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_158 ec62705_2045_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_265 q p i (ec62705_2045_1_49 q p) (ec62705_2045_1_24 q p) ec62705_2045_1_158 ec62705_2045_1_129 (ec62705_2045_1_291 q p i)

theorem ec62705_2045_1_295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) ec62705_2045_1_109 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_83) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_83 ec62705_2045_1_109 (ec62705_2045_1_238 q p i) (ec62705_2045_1_290 q p i)

theorem ec62705_2045_1_296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_2045_1_109) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_83) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_83 ec62705_2045_1_109 (ec62705_2045_1_238 q p i) (ec62705_2045_1_290 q p i)

theorem ec62705_2045_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_83 (ec62705_2045_1_238 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_83 ec62705_2045_1_109 (ec62705_2045_1_238 q p i) (ec62705_2045_1_290 q p i)

theorem ec62705_2045_1_298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) ec62705_2045_1_19 ec62705_2045_1_164 → @Eq Real ec62705_2045_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_2045_1_30 ec62705_2045_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_211 ec62705_2045_1_164) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_260 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_2045_1_30 ec62705_2045_1_15) ec62705_2045_1_19 ec62705_2045_1_211 ec62705_2045_1_164 (ec62705_2045_1_293 q p i)

theorem ec62705_2045_1_299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_2045_1_33 ec62705_2045_1_14)) (Nat.add ec62705_2045_1_171 ec62705_2045_1_168) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_268 q p i ec62705_2045_1_33 ec62705_2045_1_14 ec62705_2045_1_171 ec62705_2045_1_168 (ec62705_2045_1_272 q p i (nat_lit 4) (ec62705_2045_1_284 q p i)) (ec62705_2045_1_255 q p i ec62705_2045_1_101 ec62705_2045_1_14 (ec62705_2045_1_250 q p i) (ec62705_2045_1_281 q p i))

theorem ec62705_2045_1_300 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_24 q p) ec62705_2045_1_129 → @LE.le Real Real.instLE ec62705_2045_1_109 (ec62705_2045_1_24 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_155 ec62705_2045_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_265 q p i ec62705_2045_1_109 (ec62705_2045_1_24 q p) ec62705_2045_1_155 ec62705_2045_1_129 (ec62705_2045_1_296 q p i)

theorem ec62705_2045_1_301 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_88 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_79 (ec62705_2045_1_88 q p) (ec62705_2045_1_235 q p i) (ec62705_2045_1_297 q p i)

theorem ec62705_2045_1_302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (ec62705_2045_1_88 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_79) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_79 (ec62705_2045_1_88 q p) (ec62705_2045_1_235 q p i) (ec62705_2045_1_297 q p i)

theorem ec62705_2045_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_79 (ec62705_2045_1_235 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_79 (ec62705_2045_1_88 q p) (ec62705_2045_1_235 q p i) (ec62705_2045_1_297 q p i)

theorem ec62705_2045_1_304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) ec62705_2045_1_18 ec62705_2045_1_163 → @Eq Real ec62705_2045_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_2045_1_33 ec62705_2045_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_210 ec62705_2045_1_163) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_260 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_2045_1_33 ec62705_2045_1_14) ec62705_2045_1_18 ec62705_2045_1_210 ec62705_2045_1_163 (ec62705_2045_1_299 q p i)

theorem ec62705_2045_1_305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_31 i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_73 (ec62705_2045_1_31 i) (ec62705_2045_1_233 q p i) (ec62705_2045_1_303 q p i)

theorem ec62705_2045_1_306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (ec62705_2045_1_31 i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_73) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_73 (ec62705_2045_1_31 i) (ec62705_2045_1_233 q p i) (ec62705_2045_1_303 q p i)

theorem ec62705_2045_1_307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_73 (ec62705_2045_1_233 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_73 (ec62705_2045_1_31 i) (ec62705_2045_1_233 q p i) (ec62705_2045_1_303 q p i)

theorem ec62705_2045_1_308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_49 q p) ec62705_2045_1_157 → @LE.le Real Real.instLE (ec62705_2045_1_31 i) (ec62705_2045_1_49 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_147 ec62705_2045_1_157) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_265 q p i (ec62705_2045_1_31 i) (ec62705_2045_1_49 q p) ec62705_2045_1_147 ec62705_2045_1_157 (ec62705_2045_1_305 q p i)

theorem ec62705_2045_1_309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_92 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_72) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_72 (ec62705_2045_1_92 q p) (ec62705_2045_1_225 q p i) (ec62705_2045_1_307 q p i)

theorem ec62705_2045_1_310 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (ec62705_2045_1_92 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_72) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_72 (ec62705_2045_1_92 q p) (ec62705_2045_1_225 q p i) (ec62705_2045_1_307 q p i)

theorem ec62705_2045_1_311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_72 (ec62705_2045_1_225 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_72 (ec62705_2045_1_92 q p) (ec62705_2045_1_225 q p i) (ec62705_2045_1_307 q p i)

theorem ec62705_2045_1_312 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_31 i) ec62705_2045_1_148 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_92 q p) (ec62705_2045_1_31 i)) (Nat.add ec62705_2045_1_145 ec62705_2045_1_148) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_261 q p i (ec62705_2045_1_92 q p) (ec62705_2045_1_31 i) ec62705_2045_1_145 ec62705_2045_1_148 (ec62705_2045_1_310 q p i)

theorem ec62705_2045_1_313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_88 q p)) ec62705_2045_1_150 → @Eq Real (ec62705_2045_1_92 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_88 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_146 ec62705_2045_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_263 q p i (ec62705_2045_1_92 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_88 q p)) ec62705_2045_1_146 ec62705_2045_1_150 (ec62705_2045_1_309 q p i)

theorem ec62705_2045_1_314 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_69 (ec62705_2045_1_222 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_69 (ec62705_2045_1_34 q) (ec62705_2045_1_222 q p i) (ec62705_2045_1_311 q p i)

theorem ec62705_2045_1_315 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_34 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_69) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_69 (ec62705_2045_1_34 q) (ec62705_2045_1_222 q p i) (ec62705_2045_1_311 q p i)

theorem ec62705_2045_1_316 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (ec62705_2045_1_34 q) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_69) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_69 (ec62705_2045_1_34 q) (ec62705_2045_1_222 q p i) (ec62705_2045_1_311 q p i)

theorem ec62705_2045_1_317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_2045_1_19) ec62705_2045_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_34 q) ec62705_2045_1_19)) (Nat.add ec62705_2045_1_143 ec62705_2045_1_165) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_268 q p i (ec62705_2045_1_34 q) ec62705_2045_1_19 ec62705_2045_1_143 ec62705_2045_1_165 (ec62705_2045_1_315 q p i)

theorem ec62705_2045_1_318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_64 (ec62705_2045_1_208 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_64 (ec62705_2045_1_106 q p i) (ec62705_2045_1_208 q p i) (ec62705_2045_1_314 q p i)

theorem ec62705_2045_1_319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (ec62705_2045_1_106 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_64 (ec62705_2045_1_106 q p i) (ec62705_2045_1_208 q p i) (ec62705_2045_1_314 q p i)

theorem ec62705_2045_1_320 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_106 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_64) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_64 (ec62705_2045_1_106 q p i) (ec62705_2045_1_208 q p i) (ec62705_2045_1_314 q p i)

theorem ec62705_2045_1_321 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_131 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_54 (ec62705_2045_1_131 q p i) (ec62705_2045_1_179 q p) (ec62705_2045_1_318 q p i)

theorem ec62705_2045_1_322 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (ec62705_2045_1_131 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_54) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_54 (ec62705_2045_1_131 q p i) (ec62705_2045_1_179 q p) (ec62705_2045_1_318 q p i)

theorem ec62705_2045_1_323 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_54 (ec62705_2045_1_179 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_54 (ec62705_2045_1_131 q p i) (ec62705_2045_1_179 q p) (ec62705_2045_1_318 q p i)

theorem ec62705_2045_1_324 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_34 q) ec62705_2045_1_144 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_106 q p i) (ec62705_2045_1_34 q)) (Nat.add ec62705_2045_1_139 ec62705_2045_1_144) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_261 q p i (ec62705_2045_1_106 q p i) (ec62705_2045_1_34 q) ec62705_2045_1_139 ec62705_2045_1_144 (ec62705_2045_1_319 q p i)

theorem ec62705_2045_1_325 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_92 q p) (ec62705_2045_1_31 i)) ec62705_2045_1_193 → @Eq Real (ec62705_2045_1_106 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_92 q p) (ec62705_2045_1_31 i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_138 ec62705_2045_1_193) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_263 q p i (ec62705_2045_1_106 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_92 q p) (ec62705_2045_1_31 i)) ec62705_2045_1_138 ec62705_2045_1_193 (ec62705_2045_1_320 q p i)

theorem ec62705_2045_1_326 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (ec62705_2045_1_24 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_48 (ec62705_2045_1_24 q p) (ec62705_2045_1_161 q p) (ec62705_2045_1_323 q p i)

theorem ec62705_2045_1_327 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_48 (ec62705_2045_1_161 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_48 (ec62705_2045_1_24 q p) (ec62705_2045_1_161 q p) (ec62705_2045_1_323 q p i)

theorem ec62705_2045_1_328 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_24 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_48) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_48 (ec62705_2045_1_24 q p) (ec62705_2045_1_161 q p) (ec62705_2045_1_323 q p i)

theorem ec62705_2045_1_329 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_106 q p i) (ec62705_2045_1_34 q)) ec62705_2045_1_186 → @Eq Real (ec62705_2045_1_131 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_106 q p i) (ec62705_2045_1_34 q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_135 ec62705_2045_1_186) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_263 q p i (ec62705_2045_1_131 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_106 q p i) (ec62705_2045_1_34 q)) ec62705_2045_1_135 ec62705_2045_1_186 (ec62705_2045_1_321 q p i)

theorem ec62705_2045_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_215 ec62705_2045_1_217) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_288 q p i (ec62705_2045_1_266 q p i ec62705_2045_1_214 Bool.false (nat_lit 127) (ec62705_2045_1_260 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec62705_2045_1_13) ec62705_2045_1_15 ec62705_2045_1_176 ec62705_2045_1_172 (ec62705_2045_1_273 q p i (nat_lit 2) (ec62705_2045_1_279 q p i)) (ec62705_2045_1_257 q p i ec62705_2045_1_103 ec62705_2045_1_15 (ec62705_2045_1_251 q p i) (ec62705_2045_1_280 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 25) (nat_lit 2) (nat_lit 5) (@Eq.refl Bool Bool.true))))

theorem ec62705_2045_1_331 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec62705_2045_1_24 q p))) (Nat.mul (nat_lit 4) ec62705_2045_1_130) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_270 q p i (nat_lit 4) (ec62705_2045_1_328 q p i)

theorem ec62705_2045_1_332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec62705_2045_1_24 q p))) (Nat.mul (nat_lit 60) ec62705_2045_1_130) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_270 q p i (nat_lit 60) (ec62705_2045_1_328 q p i)

theorem ec62705_2045_1_333 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_21 ec62705_2045_1_107 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_21 (ec62705_2045_1_87 q p) ec62705_2045_1_107 (ec62705_2045_1_327 q p i)

theorem ec62705_2045_1_334 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (ec62705_2045_1_87 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_21 (ec62705_2045_1_87 q p) ec62705_2045_1_107 (ec62705_2045_1_327 q p i)

theorem ec62705_2045_1_335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_87 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_21) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_21 (ec62705_2045_1_87 q p) ec62705_2045_1_107 (ec62705_2045_1_327 q p i)

theorem ec62705_2045_1_336 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real ec62705_2045_1_19 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_2045_1_30 ec62705_2045_1_15) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_211 ec62705_2045_1_164) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_298 q p i (ec62705_2045_1_257 q p i ec62705_2045_1_95 ec62705_2045_1_19 (ec62705_2045_1_247 q p i) (ec62705_2045_1_283 q p i))

theorem ec62705_2045_1_337 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_211 ec62705_2045_1_164) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_336 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 100) (nat_lit 2) (nat_lit 2) (nat_lit 25) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

theorem ec62705_2045_1_338 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_2045_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 ec62705_2045_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i ec62705_2045_1_10 ec62705_2045_1_85 ec62705_2045_1_63 (ec62705_2045_1_333 q p i)

theorem ec62705_2045_1_339 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) ec62705_2045_1_10 ec62705_2045_1_63 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_258 q p i ec62705_2045_1_10 ec62705_2045_1_85 ec62705_2045_1_63 (ec62705_2045_1_333 q p i)

theorem ec62705_2045_1_340 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) ec62705_2045_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 ec62705_2045_1_10) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i ec62705_2045_1_10 ec62705_2045_1_85 ec62705_2045_1_63 (ec62705_2045_1_333 q p i)

theorem ec62705_2045_1_341 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_87 q p) ec62705_2045_1_125 → @Eq Real (ec62705_2045_1_87 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec62705_2045_1_24 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_134 ec62705_2045_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_260 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec62705_2045_1_24 q p)) (ec62705_2045_1_87 q p) ec62705_2045_1_134 ec62705_2045_1_125 (ec62705_2045_1_331 q p i)

theorem ec62705_2045_1_342 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_88 q p) ec62705_2045_1_153 → @Eq Real (ec62705_2045_1_88 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec62705_2045_1_24 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_133 ec62705_2045_1_153) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_260 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec62705_2045_1_24 q p)) (ec62705_2045_1_88 q p) ec62705_2045_1_133 ec62705_2045_1_153 (ec62705_2045_1_332 q p i)

theorem ec62705_2045_1_343 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_131 q p i) ec62705_2045_1_132 → @LT.lt Real Real.instLT (ec62705_2045_1_87 q p) (ec62705_2045_1_131 q p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_124 ec62705_2045_1_132) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_267 q p i (ec62705_2045_1_87 q p) (ec62705_2045_1_131 q p i) ec62705_2045_1_124 ec62705_2045_1_132 (ec62705_2045_1_335 q p i)

theorem ec62705_2045_1_344 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_241 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_237 ec62705_2045_1_241) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_237 ec62705_2045_1_241 Bool.false Bool.false (ec62705_2045_1_330 q p i)

theorem ec62705_2045_1_345 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec62705_2045_1_229) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_229 Bool.false (nat_lit 127) (ec62705_2045_1_337 q p i)

theorem ec62705_2045_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_2045_1_35) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_2045_1_110 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_255 q p i (nat_lit 1) ec62705_2045_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1239632)) (ec62705_2045_1_339 q p i)

theorem ec62705_2045_1_347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i)) ec62705_2045_1_35 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec62705_2045_1_110 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_257 q p i (nat_lit 1) ec62705_2045_1_35 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1239632)) (ec62705_2045_1_339 q p i)

theorem ec62705_2045_1_348 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec62705_2045_1_85)) (Nat.mul (nat_lit 594) ec62705_2045_1_120) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_262 q p i ec62705_2045_1_85 ec62705_2045_1_120 (nat_lit 594) (ec62705_2045_1_338 q p i)

theorem ec62705_2045_1_349 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) ec62705_2045_1_12 ec62705_2045_1_167 → @Eq Real ec62705_2045_1_12 ec62705_2045_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_120 ec62705_2045_1_167) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_260 q p i ec62705_2045_1_85 ec62705_2045_1_12 ec62705_2045_1_120 ec62705_2045_1_167 (ec62705_2045_1_338 q p i)

theorem ec62705_2045_1_350 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real ec62705_2045_1_109 ec62705_2045_1_18 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_162 ec62705_2045_1_156) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_260 q p i ec62705_2045_1_18 ec62705_2045_1_109 ec62705_2045_1_162 ec62705_2045_1_156 (ec62705_2045_1_255 q p i ec62705_2045_1_93 ec62705_2045_1_18 (ec62705_2045_1_246 q p i) (ec62705_2045_1_285 q p i)) (ec62705_2045_1_295 q p i)

theorem ec62705_2045_1_351 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_162 ec62705_2045_1_156) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_350 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec62705_2045_1_105 Bool.false (nat_lit 10000) (nat_lit 1) ec62705_2045_1_96)

theorem ec62705_2045_1_352 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) ec62705_2045_1_85 ec62705_2045_1_122 → @Eq Real ec62705_2045_1_85 ec62705_2045_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_113 ec62705_2045_1_122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_260 q p i ec62705_2045_1_35 ec62705_2045_1_85 ec62705_2045_1_113 ec62705_2045_1_122 (ec62705_2045_1_346 q p i)

theorem ec62705_2045_1_353 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_199 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_230 ec62705_2045_1_199) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_230 ec62705_2045_1_199 Bool.false Bool.false (ec62705_2045_1_345 q p i)

theorem ec62705_2045_1_354 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec62705_2045_1_13) ec62705_2045_1_177 → @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec62705_2045_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec62705_2045_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_126 ec62705_2045_1_177) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_265 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec62705_2045_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec62705_2045_1_13) ec62705_2045_1_126 ec62705_2045_1_177 (ec62705_2045_1_348 q p i)

theorem ec62705_2045_1_355 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real ec62705_2045_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_2045_1_33 ec62705_2045_1_14) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_210 ec62705_2045_1_163) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_304 q p i (ec62705_2045_1_257 q p i ec62705_2045_1_93 ec62705_2045_1_18 (ec62705_2045_1_246 q p i) (ec62705_2045_1_285 q p i))

theorem ec62705_2045_1_356 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_210 ec62705_2045_1_163) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_355 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

theorem ec62705_2045_1_357 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_2045_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add (nat_lit 0) ec62705_2045_1_114) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_267 q p i OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_2045_1_35 (nat_lit 0) ec62705_2045_1_114 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec62705_2045_1_259 q p i)) (ec62705_2045_1_347 q p i)

theorem ec62705_2045_1_358 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add (nat_lit 0) ec62705_2045_1_114) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_357 q p i OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec62705_2045_1_359 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 7935)) ec62705_2045_1_206) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_206 Bool.false (nat_lit 7935) (ec62705_2045_1_351 q p i)

theorem ec62705_2045_1_360 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 106249)) ec62705_2045_1_119) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_119 Bool.true (nat_lit 106249) (ec62705_2045_1_358 q p i)

theorem ec62705_2045_1_361 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 7935)) ec62705_2045_1_226) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_226 Bool.false (nat_lit 7935) (ec62705_2045_1_356 q p i)

theorem ec62705_2045_1_362 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_34 q) ec62705_2045_1_19)) (Nat.add ec62705_2045_1_143 ec62705_2045_1_165) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_317 q p i (ec62705_2045_1_255 q p i ec62705_2045_1_95 ec62705_2045_1_19 (ec62705_2045_1_247 q p i) (ec62705_2045_1_283 q p i))

theorem ec62705_2045_1_363 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_239 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_228 ec62705_2045_1_239) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_228 ec62705_2045_1_239 Bool.false Bool.false (ec62705_2045_1_361 q p i)

theorem ec62705_2045_1_364 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec62705_2045_1_85) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec62705_2045_1_13) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_126 ec62705_2045_1_177) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_354 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_2045_1_259 q p i) ec62705_2045_1_13 ec62705_2045_1_174 (nat_lit 256) (ec62705_2045_1_257 q p i ec62705_2045_1_108 ec62705_2045_1_13 (ec62705_2045_1_252 q p i) (ec62705_2045_1_256 q p i)))

theorem ec62705_2045_1_365 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_126 ec62705_2045_1_177) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_364 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

theorem ec62705_2045_1_366 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (ec62705_2045_1_100 q) ec62705_2045_1_160 → @Eq Real (ec62705_2045_1_100 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_34 q) ec62705_2045_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_202 ec62705_2045_1_160) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_260 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_34 q) ec62705_2045_1_19) (ec62705_2045_1_100 q) ec62705_2045_1_202 ec62705_2045_1_160 (ec62705_2045_1_362 q p i)

theorem ec62705_2045_1_367 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 124)) ec62705_2045_1_204) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_204 Bool.false (nat_lit 124) (ec62705_2045_1_365 q p i)

theorem ec62705_2045_1_368 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LE.le Real Real.instLE (ec62705_2045_1_31 i) (ec62705_2045_1_49 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_147 ec62705_2045_1_157) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_308 q p i (ec62705_2045_1_292 q p i)

theorem ec62705_2045_1_369 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_231 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_205 ec62705_2045_1_231) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_205 ec62705_2045_1_231 Bool.false Bool.false (ec62705_2045_1_367 q p i)

theorem ec62705_2045_1_370 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real ec62705_2045_1_12 ec62705_2045_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_120 ec62705_2045_1_167) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_349 q p i (ec62705_2045_1_257 q p i ec62705_2045_1_98 ec62705_2045_1_12 (ec62705_2045_1_248 q p i) (ec62705_2045_1_282 q p i))

theorem ec62705_2045_1_371 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_120 ec62705_2045_1_167) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_370 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec62705_2045_1_372 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 31999)) ec62705_2045_1_196) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_196 Bool.false (nat_lit 31999) (ec62705_2045_1_371 q p i)

theorem ec62705_2045_1_373 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real (ec62705_2045_1_92 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_2045_1_88 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_146 ec62705_2045_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_313 q p i (ec62705_2045_1_301 q p i)

theorem ec62705_2045_1_374 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_146 ec62705_2045_1_150) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_373 q p i (ec62705_2045_1_86 q p).1

theorem ec62705_2045_1_375 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LE.le Real Real.instLE (ec62705_2045_1_100 q) (ec62705_2045_1_24 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_159 ec62705_2045_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_289 q p i (ec62705_2045_1_326 q p i)

theorem ec62705_2045_1_376 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec62705_2045_1_195) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_195 Bool.false (nat_lit 127) (ec62705_2045_1_374 q p i)

theorem ec62705_2045_1_377 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_92 q p) (ec62705_2045_1_31 i)) (Nat.add ec62705_2045_1_145 ec62705_2045_1_148) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_312 q p i (ec62705_2045_1_306 q p i)

theorem ec62705_2045_1_378 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LE.le Real Real.instLE (ec62705_2045_1_49 q p) (ec62705_2045_1_24 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_158 ec62705_2045_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_294 q p i (ec62705_2045_1_326 q p i)

theorem ec62705_2045_1_379 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LE.le Real Real.instLE ec62705_2045_1_109 (ec62705_2045_1_24 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_155 ec62705_2045_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_300 q p i (ec62705_2045_1_326 q p i)

theorem ec62705_2045_1_380 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_158 ec62705_2045_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_378 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec62705_2045_1_40 q p) (ec62705_2045_1_9 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_le q p) (ec62705_2045_1_84 (ec62705_2045_1_40 q p) ec62705_2045_1_274 (ec62705_2045_1_38 (ec62705_2045_1_7 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k_ge q p))))

theorem ec62705_2045_1_381 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_159 ec62705_2045_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_375 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec62705_2045_1_97 q) (ec62705_2045_1_9 q p) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.q_bound q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 404) ec62705_2045_1_26 (ec62705_2045_1_123 q) (Nat.add ec62705_2045_1_65 ec62705_2045_1_80) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_2045_1_97 q) (nat_lit 0) (ec62705_2045_1_39 ec62705_2045_1_2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec62705_2045_1_141 q)) (ec62705_2045_1_137 q ec62705_2045_1_2 (ec62705_2045_1_97 q) (ec62705_2045_1_56 q) (ec62705_2045_1_136 q)) (nat_lit 0) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec62705_2045_1_141 q) ec62705_2045_1_65 ec62705_2045_1_80 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec62705_2045_1_141 q) ec62705_2045_1_52 Bool.true (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_2045_1_141 q) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_2045_1_17 q) (nat_lit 0) ec62705_2045_1_45 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec62705_2045_1_141 q)) (ec62705_2045_1_140 q (nat_lit 1) (ec62705_2045_1_17 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec62705_2045_1_209 q)) (ec62705_2045_1_275 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_2045_1_141 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec62705_2045_1_17 q)) (ec62705_2045_1_97 q) ec62705_2045_1_57 ec62705_2045_1_55 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_2045_1_141 q) (ec62705_2045_1_17 q) ec62705_2045_1_44 (nat_lit 100) (ec62705_2045_1_137 q (nat_lit 1) (ec62705_2045_1_17 q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404)) (ec62705_2045_1_209 q))) (ec62705_2045_1_140 q ec62705_2045_1_2 (ec62705_2045_1_97 q) (ec62705_2045_1_56 q) (ec62705_2045_1_136 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec62705_2045_1_97 q) (ec62705_2045_1_17 q) Bool.false (nat_lit 100) (nat_lit 0) (ec62705_2045_1_94 q))))))

theorem ec62705_2045_1_382 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec62705_2045_1_189) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_189 Bool.false (nat_lit 127) (ec62705_2045_1_380 q p i)

theorem ec62705_2045_1_383 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec62705_2045_1_192) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_192 Bool.false (nat_lit 127) (ec62705_2045_1_381 q p i)

theorem ec62705_2045_1_384 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_155 ec62705_2045_1_129) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_379 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec62705_2045_1_105 (ec62705_2045_1_9 q p) (ec62705_2045_1_0 q p) ec62705_2045_1_278)

theorem ec62705_2045_1_385 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real (ec62705_2045_1_88 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec62705_2045_1_24 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_133 ec62705_2045_1_153) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_342 q p i (ec62705_2045_1_302 q p i)

theorem ec62705_2045_1_386 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_133 ec62705_2045_1_153) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_385 q p i (ec62705_2045_1_20 q p ec62705_2045_1_25 (@Eq.refl Bool Bool.true)).2.2.1

theorem ec62705_2045_1_387 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_197 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_194 ec62705_2045_1_197) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_194 ec62705_2045_1_197 Bool.false Bool.false (ec62705_2045_1_382 q p i)

theorem ec62705_2045_1_388 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_2045_1_259 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_106 q p i) (ec62705_2045_1_34 q)) (Nat.add ec62705_2045_1_139 ec62705_2045_1_144) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_324 q p i (ec62705_2045_1_316 q p i)

theorem ec62705_2045_1_389 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 7935)) ec62705_2045_1_187) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_187 Bool.false (nat_lit 7935) (ec62705_2045_1_384 q p i)

theorem ec62705_2045_1_390 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec62705_2045_1_188) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_188 Bool.false (nat_lit 127) (ec62705_2045_1_386 q p i)

theorem ec62705_2045_1_391 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_128 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_190 ec62705_2045_1_128) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_190 ec62705_2045_1_128 Bool.false Bool.true (ec62705_2045_1_389 q p i)

theorem ec62705_2045_1_392 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real (ec62705_2045_1_100 q) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_34 q) ec62705_2045_1_19) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_202 ec62705_2045_1_160) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_366 q p i (ec62705_2045_1_257 q p i ec62705_2045_1_91 (ec62705_2045_1_100 q) (ec62705_2045_1_244 q p i) (ec62705_2045_1_286 q p i))

theorem ec62705_2045_1_393 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_207 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_191 ec62705_2045_1_207) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_191 ec62705_2045_1_207 Bool.false Bool.false (ec62705_2045_1_390 q p i)

theorem ec62705_2045_1_394 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_202 ec62705_2045_1_160) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_392 q p i ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec62705_2045_1_97 q) (ec62705_2045_1_17 q) Bool.false (nat_lit 100) (nat_lit 1) (ec62705_2045_1_94 q) (@Eq.refl Bool Bool.true)).1 (ec62705_2045_1_275 q p))

theorem ec62705_2045_1_395 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec62705_2045_1_223) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_223 Bool.false (nat_lit 127) (ec62705_2045_1_394 q p i)

theorem ec62705_2045_1_396 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LT.lt Real Real.instLT (ec62705_2045_1_87 q p) (ec62705_2045_1_131 q p i) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_124 ec62705_2045_1_132) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_343 q p i (ec62705_2045_1_322 q p i)

theorem ec62705_2045_1_397 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real (ec62705_2045_1_87 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec62705_2045_1_24 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_134 ec62705_2045_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_341 q p i (ec62705_2045_1_334 q p i)

theorem ec62705_2045_1_398 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_134 ec62705_2045_1_125) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_397 q p i (ec62705_2045_1_70 q p).2.1

theorem ec62705_2045_1_399 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 127)) ec62705_2045_1_182) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_182 Bool.false (nat_lit 127) (ec62705_2045_1_398 q p i)

theorem ec62705_2045_1_400 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_200 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_185 ec62705_2045_1_200) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_185 ec62705_2045_1_200 Bool.false Bool.false (ec62705_2045_1_399 q p i)

theorem ec62705_2045_1_401 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real ec62705_2045_1_85 ec62705_2045_1_35 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_113 ec62705_2045_1_122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_352 q p i (ec62705_2045_1_340 q p i)

theorem ec62705_2045_1_402 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_113 ec62705_2045_1_122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_401 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec62705_2045_1_85 ec62705_2045_1_35 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec62705_2045_1_403 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ (nat_lit 106249)) ec62705_2045_1_180) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i ec62705_2045_1_180 Bool.false (nat_lit 106249) (ec62705_2045_1_402 q p i)

theorem ec62705_2045_1_404 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_181 ec62705_2045_1_227) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_181 ec62705_2045_1_227 Bool.false Bool.false (ec62705_2045_1_403 q p i)

theorem ec62705_2045_1_405 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real (ec62705_2045_1_106 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_92 q p) (ec62705_2045_1_31 i)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_138 ec62705_2045_1_193) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_325 q p i (ec62705_2045_1_377 q p i)

theorem ec62705_2045_1_406 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_230 ec62705_2045_1_199) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_353 q p i (ec62705_2045_1_372 q p i)

theorem ec62705_2045_1_407 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @Eq Real (ec62705_2045_1_131 q p i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_2045_1_106 q p i) (ec62705_2045_1_34 q)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_135 ec62705_2045_1_186) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_329 q p i (ec62705_2045_1_388 q p i)

theorem ec62705_2045_1_408 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_191 ec62705_2045_1_207) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_393 q p i (ec62705_2045_1_359 q p i)

theorem ec62705_2045_1_409 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_190 ec62705_2045_1_128) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_391 q p i (ec62705_2045_1_360 q p i)

theorem ec62705_2045_1_410 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_249 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_232 ec62705_2045_1_249) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_232 ec62705_2045_1_249 Bool.false Bool.false (ec62705_2045_1_408 q p i)

theorem ec62705_2045_1_411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_236 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_218 ec62705_2045_1_236) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_218 ec62705_2045_1_236 Bool.true Bool.false (ec62705_2045_1_409 q p i)

theorem ec62705_2045_1_412 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_194 ec62705_2045_1_197) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_387 q p i (ec62705_2045_1_383 q p i)

theorem ec62705_2045_1_413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_185 ec62705_2045_1_200) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_400 q p i (ec62705_2045_1_376 q p i)

theorem ec62705_2045_1_414 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_228 ec62705_2045_1_239) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_363 q p i (ec62705_2045_1_406 q p i)

theorem ec62705_2045_1_415 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_205 ec62705_2045_1_231) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_369 q p i (ec62705_2045_1_412 q p i)

theorem ec62705_2045_1_416 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_237 ec62705_2045_1_241) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_344 q p i (ec62705_2045_1_415 q p i)

theorem ec62705_2045_1_417 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_181 ec62705_2045_1_227) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_404 q p i (ec62705_2045_1_413 q p i)

theorem ec62705_2045_1_418 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_269 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_253 ec62705_2045_1_269) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_253 ec62705_2045_1_269 Bool.false Bool.true (ec62705_2045_1_416 q p i)

theorem ec62705_2045_1_419 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_232 ec62705_2045_1_249) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_410 q p i (ec62705_2045_1_414 q p i)

theorem ec62705_2045_1_420 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_218 ec62705_2045_1_236) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_411 q p i (ec62705_2045_1_417 q p i)

theorem ec62705_2045_1_421 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_271 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_245 ec62705_2045_1_271) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_245 ec62705_2045_1_271 Bool.true Bool.false (ec62705_2045_1_420 q p i)

theorem ec62705_2045_1_422 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_245 ec62705_2045_1_271) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_421 q p i (ec62705_2045_1_419 q p i)

theorem ec62705_2045_1_423 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) ec62705_2045_1_277 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add ec62705_2045_1_276 ec62705_2045_1_277) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i ec62705_2045_1_276 ec62705_2045_1_277 Bool.true Bool.true (ec62705_2045_1_422 q p i)

theorem ec62705_2045_1_424 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Even Nat instAddNat n → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) n)) (@LT.lt Real Real.instLT (ec62705_2045_1_9 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_2045_1_9 q p) n)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_2045_1_16 q p

theorem ec62705_2045_1_427 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), And (@LE.le Real Real.instLE (ec62705_2045_1_102 q p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_17 q) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec62705_2045_1_102 q p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec62705_2045_1_17 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_102 q p i) → @LE.le Real Real.instLE (ec62705_2045_1_102 q p i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_17 q) → @LE.le Real Real.instLE (ec62705_2045_1_17 q) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_102 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_17 q)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_102 q p i) (ec62705_2045_1_17 q))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_102 q p i)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_17 q)))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_121 q p i

theorem ec62705_2045_1_428 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_89 q p) → @LE.le Real Real.instLE (ec62705_2045_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec62705_2045_1_89 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_11 i) → @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (ec62705_2045_1_89 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (ec62705_2045_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_89 q p) → @LE.le Real Real.instLE (ec62705_2045_1_89 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_2045_1_11 i) → @LE.le Real Real.instLE (ec62705_2045_1_11 i) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_89 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_11 i)))) (@LT.lt Real Real.instLT (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i)) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec62705_2045_1_89 q p) (ec62705_2045_1_11 i))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_89 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_2045_1_11 i))))))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_99 q p i

theorem ec62705_2045_1_430 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_266 q p i

theorem ec62705_2045_1_431 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_2045_1_259 q p i) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) ↦ ec62705_2045_1_264 q p i

theorem ec62705_2045_1_432 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), Not (@LE.le Real Real.instLE (ec62705_2045_1_127 q p i) (ec62705_2045_1_81 q p)) → @LT.lt Real Real.instLT (ec62705_2045_1_425 q p) (ec62705_2045_1_426 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (h : Not (@LE.le Real Real.instLE (ec62705_2045_1_127 q p i) (ec62705_2045_1_81 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec62705_2045_1_426 q p i) (ec62705_2045_1_425 q p) h

theorem ec62705_2045_1_433 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), Not (@LE.le Real Real.instLE (ec62705_2045_1_127 q p i) (ec62705_2045_1_81 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_2045_1_426 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (h : Not (@LE.le Real Real.instLE (ec62705_2045_1_127 q p i) (ec62705_2045_1_81 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_2045_1_425 q p) (ec62705_2045_1_426 q p i) (ec62705_2045_1_424 q p ec62705_2045_1_22 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 2))).1 (ec62705_2045_1_432 q p i h)

theorem ec62705_2045_1_434 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), Not (@LE.le Real Real.instLE (ec62705_2045_1_127 q p i) (ec62705_2045_1_81 q p)) → @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_2045_1_429 q p i) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (h : Not (@LE.le Real Real.instLE (ec62705_2045_1_127 q p i) (ec62705_2045_1_81 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec62705_2045_1_429 q p i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec62705_2045_1_429 q p i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec62705_2045_1_426 q p i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec62705_2045_1_429 q p i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_2045_1_17 q)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec62705_2045_1_426 q p i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec62705_2045_1_427 q p i).1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules q).1) (ec62705_2045_1_433 q p i h))

theorem ec62705_2045_1_435 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat), @LE.le Nat instLENat i (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) → Not (@LE.le Real Real.instLE (ec62705_2045_1_127 q p i) (ec62705_2045_1_81 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (i : Nat) (hi : @LE.le Nat instLENat i (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) (h : Not (@LE.le Real Real.instLE (ec62705_2045_1_127 q p i) (ec62705_2045_1_81 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1239632) ec62705_2045_1_110 (ec62705_2045_1_254 q p i) (Nat.add ec62705_2045_1_276 ec62705_2045_1_277) (ec62705_2045_1_423 q p i (ec62705_2045_1_418 q p i (ec62705_2045_1_431 q p i ec62705_2045_1_240 ec62705_2045_1_243 Bool.false Bool.true (ec62705_2045_1_431 q p i ec62705_2045_1_216 ec62705_2045_1_224 Bool.false Bool.false (ec62705_2045_1_430 q p i ec62705_2045_1_213 Bool.false (nat_lit 127) (ec62705_2045_1_407 q p i ((ec62705_2045_1_427 q p i).2.2.2.2.1 (ec62705_2045_1_433 q p i h)))) (ec62705_2045_1_395 q p i)) (ec62705_2045_1_431 q p i ec62705_2045_1_203 ec62705_2045_1_234 Bool.false Bool.true (ec62705_2045_1_430 q p i ec62705_2045_1_201 Bool.false (nat_lit 127) (ec62705_2045_1_368 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec62705_2045_1_11 i) (ec62705_2045_1_40 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natLe i (ec62705_2045_1_7 q p) hi) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec62705_2045_1_11 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec62705_2045_1_11 i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec62705_2045_1_429 q p i) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec62705_2045_1_428 q p i).1 ((ec62705_2045_1_86 q p).2.2.2.1 (ec62705_2045_1_424 q p ec62705_2045_1_25 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 30))).1)) (ec62705_2045_1_434 q p i h)))))) (ec62705_2045_1_431 q p i ec62705_2045_1_184 ec62705_2045_1_221 Bool.true Bool.false (ec62705_2045_1_430 q p i ec62705_2045_1_183 Bool.true (nat_lit 127) (ec62705_2045_1_396 q p i (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec62705_2045_1_425 q p) (ec62705_2045_1_426 q p i) (ec62705_2045_1_432 q p i h) ((ec62705_2045_1_70 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_2045_1_105 (ec62705_2045_1_9 q p) ec62705_2045_1_278 (ec62705_2045_1_0 q p)))))) (ec62705_2045_1_430 q p i ec62705_2045_1_219 Bool.false (nat_lit 127) (ec62705_2045_1_405 q p i ((ec62705_2045_1_428 q p i).2.2.2.2.2.1 (ec62705_2045_1_434 q p i h))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
lemma potential_le {i h : ℕ} (hi : i ≤ p.k)
    {P : Plane} (hP : P ∈ (depthWindow p).band i h) :
    potential p i P ≤ p.B ^ 4 := by
  have hc := p.c_pos
  calc
    _ ≤ p.c * i * q := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (p.psi_upper ?_).trans ((depthWindow p).div_le hP)
      apply le_trans _ ((depthWindow p).band_bounds hP).1
      exact p.eta_pos.le.trans (depthWindow p).left_bound
    _ ≤ _ := by exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec62705_2045_1_127 q p i) (ec62705_2045_1_81 q p)) (ec62705_2045_1_435 q p i hi))

/-- Jensen with degree weights `1,i`. -/
lemma potential_succ (X Y : Plane) {i : ℕ} (hi : 0 < i) :
    potential p (i + 1) (X + Y) ≤ potential p 1 X + potential p i Y := by
  have hi' : 0 < (i : ℝ) := by positivity
  have h := p.psi_convex.2 (Set.mem_univ (X 0)) (Set.mem_univ (Y 0 / i))
    (show 0 ≤ 1 / ((i : ℝ) + 1) by positivity)
    (show 0 ≤ i / ((i : ℝ) + 1) by positivity) (by field_simp <;> ring)
  simp only [smul_eq_mul] at h
  rw [show 1 / (i + 1) * X 0 + i / (i + 1) * (Y 0 / i) = (X 0 + Y 0) / (i + 1) by
    field_simp] at h
  simp only [potential, Nat.cast_add, Nat.cast_one, mul_one, div_one]
  refine (mul_le_mul_of_nonneg_left h
    (show 0 ≤ p.c * (i + 1) from mul_nonneg p.c_pos.le (by positivity))).trans ?_
  exact le_of_eq (by field_simp)

theorem ec62705_3523_1_11 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), @Eq Bool (Nat.ble (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) n) Bool.true → And (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_3523_1_6 q p) → @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_3523_1_6 q p) n)) (And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_3523_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_3523_1_6 q p) n)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_3523_1_6 q p) n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_3523_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_3523_1_6 q p) → @LE.le Real Real.instLE (ec62705_3523_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_3523_1_6 q p) n) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero))))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.true (ec62705_3523_1_6 q p)

theorem ec62705_3523_1_35 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), And (@LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_3523_1_6 q p) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_3523_1_6 q p) ec62705_3523_1_12)) (And (@Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_3523_1_6 q p) ec62705_3523_1_12)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec62705_3523_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec62705_3523_1_6 q p)))) (@LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (ec62705_3523_1_6 q p) → @LE.le Real Real.instLE (ec62705_3523_1_6 q p) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) → @Eq Real (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec62705_3523_1_6 q p) ec62705_3523_1_12) (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)))) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ (ec62705_3523_1_11 q p ec62705_3523_1_12 (@Eq.refl Bool Bool.true)).2

theorem ec62705_3523_1_158 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) y l → @Eq Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec62705_3523_1_153 q p)

theorem ec62705_3523_1_161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec62705_3523_1_153 q p)

theorem ec62705_3523_1_163 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) y l → @LT.lt Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add k l) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec62705_3523_1_153 q p)

theorem ec62705_3523_1_164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec62705_3523_1_153 q p)

theorem ec62705_3523_1_165 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) y l → @Eq Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add k l) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec62705_3523_1_153 q p)

theorem ec62705_3523_1_166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_3523_1_13 q p)) ec62705_3523_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n (ec62705_3523_1_13 q p))) (Nat.mul n ec62705_3523_1_68) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_164 q p (ec62705_3523_1_13 q p) ec62705_3523_1_68

theorem ec62705_3523_1_179 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_3523_1_13 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_3523_1_54 ec62705_3523_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_154 q p ec62705_3523_1_23 (ec62705_3523_1_13 q p) (ec62705_3523_1_105 q p) (ec62705_3523_1_178 q p)

theorem ec62705_3523_1_181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_23 (ec62705_3523_1_105 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_23 (ec62705_3523_1_13 q p) (ec62705_3523_1_105 q p) (ec62705_3523_1_178 q p)

theorem ec62705_3523_1_182 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_17 ec62705_3523_1_75 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_17 (ec62705_3523_1_47 q p) ec62705_3523_1_75 (ec62705_3523_1_181 q p)

theorem ec62705_3523_1_183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec62705_3523_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec62705_3523_1_54 ec62705_3523_1_0) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_154 q p ec62705_3523_1_0 ec62705_3523_1_46 ec62705_3523_1_31 (ec62705_3523_1_182 q p)

theorem ec62705_3523_1_184 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) ec62705_3523_1_0 ec62705_3523_1_31 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_155 q p ec62705_3523_1_0 ec62705_3523_1_46 ec62705_3523_1_31 (ec62705_3523_1_182 q p)

theorem ec62705_3523_1_185 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_3523_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add (nat_lit 0) ec62705_3523_1_59) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_163 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_3523_1_21 (nat_lit 0) ec62705_3523_1_59 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec62705_3523_1_153 q p)) (ec62705_3523_1_156 q p (nat_lit 1) ec62705_3523_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7473392)) (ec62705_3523_1_184 q p))

theorem ec62705_3523_1_186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add (nat_lit 0) ec62705_3523_1_59) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_185 q p OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec62705_3523_1_187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) ec62705_3523_1_143 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_125 ec62705_3523_1_143) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_125 ec62705_3523_1_143 Bool.false Bool.false (ec62705_3523_1_160 q p ec62705_3523_1_124 Bool.false (nat_lit 48447) (ec62705_3523_1_158 q p ec62705_3523_1_8 ec62705_3523_1_76 ec62705_3523_1_86 ec62705_3523_1_83 (ec62705_3523_1_154 q p ec62705_3523_1_39 ec62705_3523_1_8 (ec62705_3523_1_145 q p) (ec62705_3523_1_172 q p)) (ec62705_3523_1_156 q p ec62705_3523_1_38 ec62705_3523_1_76 (ec62705_3523_1_144 q p) (ec62705_3523_1_173 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec62705_3523_1_69 Bool.false (nat_lit 10000) (nat_lit 1) ec62705_3523_1_57)))

theorem ec62705_3523_1_188 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 643449)) ec62705_3523_1_62) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_62 Bool.true (nat_lit 643449) (ec62705_3523_1_186 q p)

theorem ec62705_3523_1_189 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec62705_3523_1_8 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_3523_1_18 ec62705_3523_1_7) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_127 ec62705_3523_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_158 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec62705_3523_1_18 ec62705_3523_1_7) ec62705_3523_1_8 ec62705_3523_1_127 ec62705_3523_1_85 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec62705_3523_1_153 q p) ec62705_3523_1_18 ec62705_3523_1_7 ec62705_3523_1_91 ec62705_3523_1_90 (ec62705_3523_1_164 q p ec62705_3523_1_9 ec62705_3523_1_88 (nat_lit 4) (ec62705_3523_1_154 q p ec62705_3523_1_45 ec62705_3523_1_9 (ec62705_3523_1_148 q p) (ec62705_3523_1_171 q p))) (ec62705_3523_1_154 q p ec62705_3523_1_50 ec62705_3523_1_7 (ec62705_3523_1_149 q p) (ec62705_3523_1_169 q p))) (ec62705_3523_1_156 q p ec62705_3523_1_39 ec62705_3523_1_8 (ec62705_3523_1_145 q p) (ec62705_3523_1_172 q p))

theorem ec62705_3523_1_190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_127 ec62705_3523_1_85) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_189 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10000) (nat_lit 4) (nat_lit 2) (nat_lit 625) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true))

theorem ec62705_3523_1_191 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) ec62705_3523_1_104 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_66 ec62705_3523_1_104) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_66 ec62705_3523_1_104 Bool.true Bool.false (ec62705_3523_1_188 q p)

theorem ec62705_3523_1_192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 48447)) ec62705_3523_1_133) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_133 Bool.false (nat_lit 48447) (ec62705_3523_1_190 q p)

theorem ec62705_3523_1_193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec62705_3523_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec62705_3523_1_10) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_64 ec62705_3523_1_98) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_162 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec62705_3523_1_46) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec62705_3523_1_10) ec62705_3523_1_64 ec62705_3523_1_98 (ec62705_3523_1_164 q p ec62705_3523_1_46 ec62705_3523_1_60 (nat_lit 594) (ec62705_3523_1_183 q p)) (ec62705_3523_1_161 q p ec62705_3523_1_10 ec62705_3523_1_95 (nat_lit 256) (ec62705_3523_1_156 q p ec62705_3523_1_52 ec62705_3523_1_10 (ec62705_3523_1_150 q p) (ec62705_3523_1_157 q p)))

theorem ec62705_3523_1_194 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_64 ec62705_3523_1_98) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_193 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl Bool Bool.true) (@Eq.refl Bool Bool.true)).1

theorem ec62705_3523_1_195 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) ec62705_3523_1_119 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_134 ec62705_3523_1_119) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_134 ec62705_3523_1_119 Bool.false Bool.false (ec62705_3523_1_192 q p)

theorem ec62705_3523_1_196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 756)) ec62705_3523_1_122) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_122 Bool.false (nat_lit 756) (ec62705_3523_1_194 q p)

theorem ec62705_3523_1_197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec62705_3523_1_9 ec62705_3523_1_46 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_60 ec62705_3523_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_158 q p ec62705_3523_1_46 ec62705_3523_1_9 ec62705_3523_1_60 ec62705_3523_1_87 (ec62705_3523_1_183 q p) (ec62705_3523_1_156 q p ec62705_3523_1_45 ec62705_3523_1_9 (ec62705_3523_1_148 q p) (ec62705_3523_1_171 q p))

theorem ec62705_3523_1_198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_60 ec62705_3523_1_87) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_197 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec62705_3523_1_199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec62705_3523_1_53 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_3523_1_48 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_77 ec62705_3523_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_165 q p (ec62705_3523_1_53 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec62705_3523_1_48 q p)) ec62705_3523_1_77 ec62705_3523_1_81 (ec62705_3523_1_154 q p ec62705_3523_1_30 (ec62705_3523_1_53 q p) (ec62705_3523_1_132 q p) (ec62705_3523_1_176 q p)) (ec62705_3523_1_154 q p ec62705_3523_1_37 (ec62705_3523_1_48 q p) (ec62705_3523_1_142 q p) (ec62705_3523_1_174 q p))

theorem ec62705_3523_1_200 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_77 ec62705_3523_1_81) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_199 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec62705_3523_1_44 q p)).1

theorem ec62705_3523_1_201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 193791)) ec62705_3523_1_112) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_112 Bool.false (nat_lit 193791) (ec62705_3523_1_198 q p)

theorem ec62705_3523_1_203 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 7)) ec62705_3523_1_117) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_117 Bool.false (nat_lit 7) (ec62705_3523_1_200 q p)

theorem ec62705_3523_1_204 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec62705_3523_1_153 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_3523_1_53 q p) (ec62705_3523_1_49 q p)) (Nat.add ec62705_3523_1_78 ec62705_3523_1_80) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec62705_3523_1_153 q p) (ec62705_3523_1_53 q p) (ec62705_3523_1_49 q p) ec62705_3523_1_78 ec62705_3523_1_80 (ec62705_3523_1_156 q p ec62705_3523_1_30 (ec62705_3523_1_53 q p) (ec62705_3523_1_132 q p) (ec62705_3523_1_176 q p)) (ec62705_3523_1_156 q p ec62705_3523_1_34 (ec62705_3523_1_49 q p) (ec62705_3523_1_139 q p) (ec62705_3523_1_175 q p))

theorem ec62705_3523_1_205 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec62705_3523_1_48 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec62705_3523_1_13 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_74 ec62705_3523_1_82) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_158 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 60) (ec62705_3523_1_13 q p)) (ec62705_3523_1_48 q p) ec62705_3523_1_74 ec62705_3523_1_82 (ec62705_3523_1_166 q p (nat_lit 60) (ec62705_3523_1_179 q p)) (ec62705_3523_1_156 q p ec62705_3523_1_37 (ec62705_3523_1_48 q p) (ec62705_3523_1_142 q p) (ec62705_3523_1_174 q p))

theorem ec62705_3523_1_206 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_74 ec62705_3523_1_82) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_205 q p (ec62705_3523_1_11 q p ec62705_3523_1_16 (@Eq.refl Bool Bool.true)).2.2.1

theorem ec62705_3523_1_208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 7)) ec62705_3523_1_113) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_113 Bool.false (nat_lit 7) (ec62705_3523_1_206 q p)

theorem ec62705_3523_1_209 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec62705_3523_1_49 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec62705_3523_1_13 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_79 ec62705_3523_1_70) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_165 q p (ec62705_3523_1_49 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec62705_3523_1_13 q p)) ec62705_3523_1_79 ec62705_3523_1_70 (ec62705_3523_1_154 q p ec62705_3523_1_34 (ec62705_3523_1_49 q p) (ec62705_3523_1_139 q p) (ec62705_3523_1_175 q p)) (ec62705_3523_1_161 q p (ec62705_3523_1_13 q p) ec62705_3523_1_67 (nat_lit 4) (ec62705_3523_1_180 q p))

theorem ec62705_3523_1_210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_79 ec62705_3523_1_70) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_209 q p (ec62705_3523_1_11 q p ec62705_3523_1_14 (@Eq.refl Bool Bool.true)).2.2.1

theorem ec62705_3523_1_212 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 7)) ec62705_3523_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_110 Bool.false (nat_lit 7) (ec62705_3523_1_210 q p)

theorem ec62705_3523_1_213 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) ec62705_3523_1_131 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_120 ec62705_3523_1_131) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_120 ec62705_3523_1_131 Bool.false Bool.false (ec62705_3523_1_211 q p)

theorem ec62705_3523_1_214 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) ec62705_3523_1_118 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_116 ec62705_3523_1_118) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_116 ec62705_3523_1_118 Bool.false Bool.false (ec62705_3523_1_212 q p)

theorem ec62705_3523_1_215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec62705_3523_1_47 q p) (ec62705_3523_1_94 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_65 ec62705_3523_1_73) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_163 q p (ec62705_3523_1_47 q p) (ec62705_3523_1_94 q p) ec62705_3523_1_65 ec62705_3523_1_73 (ec62705_3523_1_154 q p ec62705_3523_1_17 (ec62705_3523_1_47 q p) ec62705_3523_1_75 (ec62705_3523_1_181 q p)) (ec62705_3523_1_156 q p ec62705_3523_1_26 (ec62705_3523_1_94 q p) (ec62705_3523_1_111 q p) (ec62705_3523_1_177 q p))

theorem ec62705_3523_1_216 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec62705_3523_1_47 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec62705_3523_1_13 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_71 ec62705_3523_1_63) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_158 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6000) (ec62705_3523_1_13 q p)) (ec62705_3523_1_47 q p) ec62705_3523_1_71 ec62705_3523_1_63 (ec62705_3523_1_166 q p (nat_lit 6000) (ec62705_3523_1_179 q p)) (ec62705_3523_1_156 q p ec62705_3523_1_17 (ec62705_3523_1_47 q p) ec62705_3523_1_75 (ec62705_3523_1_181 q p))

theorem ec62705_3523_1_217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_71 ec62705_3523_1_63) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_216 q p (ec62705_3523_1_35 q p).2.1

theorem ec62705_3523_1_218 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 7)) ec62705_3523_1_106) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_106 Bool.false (nat_lit 7) (ec62705_3523_1_217 q p)

theorem ec62705_3523_1_219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_129 ec62705_3523_1_123) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_129 ec62705_3523_1_123 Bool.false Bool.false (ec62705_3523_1_160 q p ec62705_3523_1_128 Bool.false (nat_lit 48447) (ec62705_3523_1_158 q p (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec62705_3523_1_10) ec62705_3523_1_7 ec62705_3523_1_97 ec62705_3523_1_92 (ec62705_3523_1_164 q p ec62705_3523_1_10 ec62705_3523_1_96 (nat_lit 4) (ec62705_3523_1_154 q p ec62705_3523_1_52 ec62705_3523_1_10 (ec62705_3523_1_150 q p) (ec62705_3523_1_157 q p))) (ec62705_3523_1_156 q p ec62705_3523_1_50 ec62705_3523_1_7 (ec62705_3523_1_149 q p) (ec62705_3523_1_169 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kpower Bool.true (nat_lit 625) (nat_lit 4) (nat_lit 5) (@Eq.refl Bool Bool.true)))) (ec62705_3523_1_196 q p)

theorem ec62705_3523_1_220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) ec62705_3523_1_121 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_109 ec62705_3523_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_109 ec62705_3523_1_121 Bool.false Bool.false (ec62705_3523_1_218 q p)

theorem ec62705_3523_1_221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real ec62705_3523_1_46 ec62705_3523_1_21 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_58 ec62705_3523_1_61) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_158 q p ec62705_3523_1_21 ec62705_3523_1_46 ec62705_3523_1_58 ec62705_3523_1_61 (ec62705_3523_1_154 q p (nat_lit 1) ec62705_3523_1_21 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7473392)) (ec62705_3523_1_184 q p)) (ec62705_3523_1_156 q p ec62705_3523_1_0 ec62705_3523_1_46 ec62705_3523_1_31 (ec62705_3523_1_182 q p))

theorem ec62705_3523_1_222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_58 ec62705_3523_1_61) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_221 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec62705_3523_1_46 ec62705_3523_1_21 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

theorem ec62705_3523_1_223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) ec62705_3523_1_141 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_140 ec62705_3523_1_141) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_140 ec62705_3523_1_141 Bool.false Bool.false (ec62705_3523_1_219 q p)

theorem ec62705_3523_1_224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ (nat_lit 643449)) ec62705_3523_1_103) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p ec62705_3523_1_103 Bool.false (nat_lit 643449) (ec62705_3523_1_222 q p)

theorem ec62705_3523_1_225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @Eq Real (ec62705_3523_1_94 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_3523_1_53 q p) (ec62705_3523_1_49 q p)) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_72 ec62705_3523_1_115) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_165 q p (ec62705_3523_1_94 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec62705_3523_1_53 q p) (ec62705_3523_1_49 q p)) ec62705_3523_1_72 ec62705_3523_1_115 (ec62705_3523_1_154 q p ec62705_3523_1_26 (ec62705_3523_1_94 q p) (ec62705_3523_1_111 q p) (ec62705_3523_1_177 q p)) (ec62705_3523_1_204 q p)

theorem ec62705_3523_1_226 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_134 ec62705_3523_1_119) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_195 q p (ec62705_3523_1_201 q p)

theorem ec62705_3523_1_227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_66 ec62705_3523_1_104) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_191 q p (ec62705_3523_1_224 q p)

theorem ec62705_3523_1_228 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_116 ec62705_3523_1_118) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_214 q p (ec62705_3523_1_208 q p)

theorem ec62705_3523_1_229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_109 ec62705_3523_1_121) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_220 q p (ec62705_3523_1_203 q p)

theorem ec62705_3523_1_230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) ec62705_3523_1_136 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_135 ec62705_3523_1_136) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_135 ec62705_3523_1_136 Bool.false Bool.false (ec62705_3523_1_229 q p)

theorem ec62705_3523_1_231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_125 ec62705_3523_1_143) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_187 q p (ec62705_3523_1_226 q p)

theorem ec62705_3523_1_232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) ec62705_3523_1_151 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_147 ec62705_3523_1_151) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p ec62705_3523_1_147 ec62705_3523_1_151 Bool.false Bool.false (ec62705_3523_1_231 q p)

theorem ec62705_3523_1_233 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add ec62705_3523_1_135 ec62705_3523_1_136) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_230 q p (ec62705_3523_1_228 q p)

theorem ec62705_3523_1_234 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.add k l) (Bool.or s t) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_159 q p

theorem ec62705_3523_1_237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec62705_3523_1_153 q p) (Nat.mul (Nat.succ n) k) s :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec62705_3523_1_160 q p

theorem ec62705_3523_1_239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec62705_3523_1_89 q p) (ec62705_3523_1_42 q p)) → @LT.lt Real Real.instLT (ec62705_3523_1_235 q p) (ec62705_3523_1_236 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec62705_3523_1_89 q p) (ec62705_3523_1_42 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec62705_3523_1_236 q p) (ec62705_3523_1_235 q p) h

theorem ec62705_3523_1_240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec62705_3523_1_89 q p) (ec62705_3523_1_42 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec62705_3523_1_89 q p) (ec62705_3523_1_42 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 7473392) ec62705_3523_1_54 (ec62705_3523_1_152 q p) (Nat.add ec62705_3523_1_167 ec62705_3523_1_168) (ec62705_3523_1_234 q p ec62705_3523_1_167 ec62705_3523_1_168 Bool.true Bool.false (ec62705_3523_1_234 q p ec62705_3523_1_138 ec62705_3523_1_146 Bool.true Bool.false (ec62705_3523_1_234 q p ec62705_3523_1_108 ec62705_3523_1_126 Bool.true Bool.true (ec62705_3523_1_237 q p ec62705_3523_1_107 Bool.true (nat_lit 7) (ec62705_3523_1_215 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec62705_3523_1_235 q p) (ec62705_3523_1_236 q p) (ec62705_3523_1_239 q p h) ((ec62705_3523_1_35 q p).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec62705_3523_1_69 (ec62705_3523_1_238 q p) ec62705_3523_1_170 (ec62705_3523_1_1 q p)))))) (ec62705_3523_1_227 q p)) (ec62705_3523_1_233 q p)) (ec62705_3523_1_232 q p (ec62705_3523_1_223 q p (ec62705_3523_1_213 q p (ec62705_3523_1_237 q p ec62705_3523_1_130 Bool.false (nat_lit 7) (ec62705_3523_1_225 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec62705_3523_1_51 q p) (ec62705_3523_1_43 q p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainWS OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec62705_3523_1_235 q p) (ec62705_3523_1_236 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules (ec62705_3523_1_238 q p) ec62705_3523_1_12 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 3000))).1 (ec62705_3523_1_239 q p h))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- The support of the controller can pay for the change of a
Lipschitz target in a momentum decomposition. -/
lemma lipschitz_shift {g : ℝ → ℝ} (hg : ∀ t u, g t - g u ≤ p.B ^ 4 * |t - u|)
    {K : Cell} (hw : Wide p K) (X Y : Plane) {d : ℝ} (hd : 0 < d) :
    p.c * d * g ((X + Y) 0 / d) ≤ K.support X + p.c * d * g (Y 0 / d) := by
  rw [← sub_le_iff_le_add, ← mul_sub]
  refine (mul_le_mul_of_nonneg_left (hg _ _) (mul_nonneg p.c_pos.le hd.le)).trans ?_
  rw [← sub_div, show (X + Y) 0 - Y 0 = X 0 from add_sub_cancel_right _ _,
    abs_div, abs_of_pos hd]
  calc
    _ = p.c * p.B ^ 4 * |X 0| := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_right (by 
                                               exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real (@PartialOrder.toPreorder Real (@SemilatticeInf.toPartialOrder Real (@Lattice.toSemilatticeInf Real Real.lattice)))) (ec62705_3523_1_89 q p) (ec62705_3523_1_42 q p)) (ec62705_3523_1_240 q p))) (abs_nonneg _)).trans (hw X)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Propagate
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

@[reducible] noncomputable def ec95076_7715_1_453 :
    Nat :=
  ec95076_7715_1_421 ec95076_7715_1_44

@[reducible] noncomputable def ec95076_7715_1_680 :
    Nat :=
  Nat.add ec95076_7715_1_465 ec95076_7715_1_533

@[reducible] noncomputable def ec95076_7715_1_681 :
    Nat :=
  Nat.add ec95076_7715_1_453 ec95076_7715_1_546

@[reducible] noncomputable def ec95076_7715_1_683 :
    Nat :=
  ec95076_7715_1_9 ec95076_7715_1_681

theorem ec95076_7715_1_996 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_170 (ec95076_7715_1_780 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_170 (ec95076_7715_1_502 P) (ec95076_7715_1_780 q p P) (ec95076_7715_1_990 q p P)

theorem ec95076_7715_1_1010 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_121 (ec95076_7715_1_752 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_121 (ec95076_7715_1_350 q p) (ec95076_7715_1_752 q p P) (ec95076_7715_1_996 q p P)

theorem ec95076_7715_1_1016 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_92 ec95076_7715_1_671 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_92 (ec95076_7715_1_639 q p P) ec95076_7715_1_671 (ec95076_7715_1_1010 q p P)

theorem ec95076_7715_1_1018 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_7715_1_639 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_7715_1_413 ec95076_7715_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_884 q p P ec95076_7715_1_92 (ec95076_7715_1_639 q p P) ec95076_7715_1_671 (ec95076_7715_1_1010 q p P)

theorem ec95076_7715_1_1034 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_7715_1_471) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_7715_1_413 ec95076_7715_1_44) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_884 q p P ec95076_7715_1_44 ec95076_7715_1_471 ec95076_7715_1_466 (ec95076_7715_1_1016 q p P)

theorem ec95076_7715_1_1036 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) (ec95076_7715_1_731 q p P) ec95076_7715_1_533 → @LE.le Real Real.instLE (ec95076_7715_1_639 q p P) (ec95076_7715_1_731 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_465 ec95076_7715_1_533) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_887 q p P (ec95076_7715_1_639 q p P) (ec95076_7715_1_731 q p P) ec95076_7715_1_465 ec95076_7715_1_533 (ec95076_7715_1_1018 q p P)

theorem ec95076_7715_1_1044 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) (ec95076_7715_1_57 q p) ec95076_7715_1_546 → @LE.le Real Real.instLE ec95076_7715_1_471 (ec95076_7715_1_57 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_453 ec95076_7715_1_546) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_887 q p P ec95076_7715_1_471 (ec95076_7715_1_57 q p) ec95076_7715_1_453 ec95076_7715_1_546 (ec95076_7715_1_1034 q p P)

theorem ec95076_7715_1_1088 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec95076_7715_1_471 (ec95076_7715_1_57 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_453 ec95076_7715_1_546) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1044 q p P (ec95076_7715_1_880 q p P ec95076_7715_1_375 (ec95076_7715_1_57 q p) (ec95076_7715_1_873 q p P) (ec95076_7715_1_944 q p P))

theorem ec95076_7715_1_1103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_453 ec95076_7715_1_546) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1088 q p P (ec95076_7715_1_936 q p)

theorem ec95076_7715_1_1107 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec95076_7715_1_639 q p P) (ec95076_7715_1_731 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_465 ec95076_7715_1_533) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1036 q p P (ec95076_7715_1_880 q p P ec95076_7715_1_345 (ec95076_7715_1_731 q p P) (ec95076_7715_1_861 q p P) (ec95076_7715_1_955 q p P))

/-! ### The degree-zero controller -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end


