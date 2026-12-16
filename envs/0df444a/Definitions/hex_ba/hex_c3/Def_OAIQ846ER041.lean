-- Prove2me | Definitions.hex_ba.hex_c3.Def_OAIQ846ER041
-- name    : OAIQ846ER041
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T15:53:18.169616+00:00
-- url     : https://prove2.me/theorems/bac3d3ae-e943-5b06-889e-8b41e4c296af
-- title:
--   Definitions bundle OAIQ846ER041 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 973 declarations of OpenAI's Lean: 702 definitions, 2 inductive types or structures and 269 theorems. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_493`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_494`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_495`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_497`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_498`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_500`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_501`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_502`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_504`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_519`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_520`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_521`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_522`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_792`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_796`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_797`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_799`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_801`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_803`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_804`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_806`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_807`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_808`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_809`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_810`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_10`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_100`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_101`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_103`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_104`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_105`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_106`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_107`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_108`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_110`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_111`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_112`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_114`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_116`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3394_1_117` and 664 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ExtendedRiemannHypothesis_Clock_Bits_Result`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Result.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Action`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Action.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Locate`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Locate.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Multiply`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Multiply.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Power`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Power.lean), [`ExtendedRiemannHypothesis_Resonance_Tangent_Split`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Resonance/Tangent/Split.lean).
--
--   **Imports.** It imports the bundles `OAIQ846ER035`, `OAIQ846ER036` and `OAIQ846ER037` of this split.
--
--   **Imported by** (directly, in this split): the bundle `OAIQ846ER043`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3454_1_595_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Context.slope_tight_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready.action_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready.sector_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Tight.action_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.multiply_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.product_high_q846`; the proofs of `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_819_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3454_1_595_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.lowOK_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Context.slope_tight_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready.action_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Ready.sector_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.Tight.action_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.multiply_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.product_high_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.zone_band_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.End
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
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finset.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Lattice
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
import Mathlib.MeasureTheory.Integral.Gamma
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
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Interval.Set.Defs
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
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.WithTop
import Definitions.hex_1b.hex_1e.Def_OAIQ846ER035
import Definitions.hex_1d.hex_e8.Def_OAIQ846ER036
import Definitions.hex_7a.hex_04.Def_OAIQ846ER037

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

@[reducible] noncomputable def ec8799_3341_1_493 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_275) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_275 (ec8799_3341_1_61 p) (ec8799_3341_1_490 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_494 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_277) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_277 (ec8799_3341_1_209 Bit ec_h1 p n) (ec8799_3341_1_493 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_495 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_279) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_279 (ec8799_3341_1_151 Bit ec_h1 p) (ec8799_3341_1_494 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_497 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_284) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_284 (ec8799_3341_1_174 Bit ec_h1 p) (ec8799_3341_1_495 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_498 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_286) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_286 (ec8799_3341_1_89 Bit ec_h1) (ec8799_3341_1_497 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_500 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_287) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_287 (ec8799_3341_1_265 p C) (ec8799_3341_1_498 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_501 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_288) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_288 (ec8799_3341_1_216 p C) (ec8799_3341_1_500 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_502 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 363850384) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 363850384) ec8799_3341_1_290) :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 363850384) ec8799_3341_1_290 (ec8799_3341_1_184 p) (ec8799_3341_1_501 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_504 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 363850384) ec8799_3341_1_291 (ec8799_3341_1_502 X Bit ec_h0 ec_h1 p C n)

@[reducible] noncomputable def ec8799_3341_1_519 :
    Nat :=
  Nat.add ec8799_3341_1_481 ec8799_3341_1_491

@[reducible] noncomputable def ec8799_3341_1_520 :
    Nat :=
  Nat.add ec8799_3341_1_479 ec8799_3341_1_492

@[reducible] noncomputable def ec8799_3341_1_521 :
    Nat :=
  Nat.add ec8799_3341_1_496 ec8799_3341_1_519

@[reducible] noncomputable def ec8799_3341_1_522 :
    Nat :=
  Nat.add ec8799_3341_1_499 ec8799_3341_1_520

@[reducible] noncomputable def ec8799_3341_1_792 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_157 Bit ec_h1 p

@[reducible] noncomputable def ec8799_3341_1_796 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_141 Bit ec_h1 p

@[reducible] noncomputable def ec8799_3341_1_797 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) ↦ ec8799_3341_1_281 p C n

@[reducible] noncomputable def ec8799_3341_1_799 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3341_1_211 Bit ec_h1 p

@[reducible] noncomputable def ec8799_3341_1_801 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_206 Bit ec_h1 p n

@[reducible] noncomputable def ec8799_3341_1_803 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_251 Bit ec_h1 p n

@[reducible] noncomputable def ec8799_3341_1_804 :
    (Bit : Type) → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_188 Bit ec_h1 p n

@[reducible] noncomputable def ec8799_3341_1_806 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_256 X Bit ec_h0 ec_h1 p n

@[reducible] noncomputable def ec8799_3341_1_807 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_237 X Bit ec_h0 ec_h1 p n

@[reducible] noncomputable def ec8799_3341_1_808 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_231 X Bit ec_h0 ec_h1 p n

@[reducible] noncomputable def ec8799_3341_1_809 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_247 X Bit ec_h0 ec_h1 p n

@[reducible] noncomputable def ec8799_3341_1_810 :
    (X Bit : Type) → Fintype X → Fintype Bit → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (X Bit : Type) (ec_h0 : Fintype X) (ec_h1 : Fintype Bit) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) ↦ ec8799_3341_1_278 X Bit ec_h0 ec_h1 p n

@[reducible] noncomputable def ec8799_3394_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000004) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_21 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec8799_3394_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000004) ec8799_3394_1_4

@[reducible] noncomputable def ec8799_3394_1_27 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_1 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec8799_3394_1_28 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_1 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec8799_3394_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) ec8799_3394_1_3

@[reducible] noncomputable def ec8799_3394_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec8799_3394_1_10

@[reducible] noncomputable def ec8799_3394_1_32 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_1 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec8799_3394_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_6

@[reducible] noncomputable def ec8799_3394_1_36 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec8799_3394_1_5

@[reducible] noncomputable def ec8799_3394_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3394_1_25

@[reducible] noncomputable def ec8799_3394_1_39 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3394_1_36

@[reducible] noncomputable def ec8799_3394_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3394_1_25

@[reducible] noncomputable def ec8799_3394_1_41 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3394_1_31

@[reducible] noncomputable def ec8799_3394_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3394_1_31

@[reducible] noncomputable def ec8799_3394_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3394_1_36

@[reducible] noncomputable def ec8799_3394_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_33

@[reducible] noncomputable def ec8799_3394_1_49 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_28 p)

@[reducible] noncomputable def ec8799_3394_1_50 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000) (ec8799_3394_1_32 p)

@[reducible] noncomputable def ec8799_3394_1_51 :
    Nat :=
  ec8799_3394_1_39 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_52 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_32 p)

@[reducible] noncomputable def ec8799_3394_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) ec8799_3394_1_29

@[reducible] noncomputable def ec8799_3394_1_55 :
    Nat :=
  ec8799_3394_1_38 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_56 :
    Nat :=
  ec8799_3394_1_46 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_57 :
    Nat :=
  ec8799_3394_1_44 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_58 :
    Nat :=
  ec8799_3394_1_40 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_59 :
    Nat :=
  ec8799_3394_1_41 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_60 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_27 p)

@[reducible] noncomputable def ec8799_3394_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3394_1_53

@[reducible] noncomputable def ec8799_3394_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3394_1_53

@[reducible] noncomputable def ec8799_3394_1_74 :
    Nat :=
  Nat.mul (nat_lit 1000000000) ec8799_3394_1_55

@[reducible] noncomputable def ec8799_3394_1_76 :
    Nat :=
  ec8799_3394_1_40 ec8799_3394_1_4

@[reducible] noncomputable def ec8799_3394_1_77 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3394_1_57

@[reducible] noncomputable def ec8799_3394_1_78 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3394_1_58

@[reducible] noncomputable def ec8799_3394_1_79 :
    Nat :=
  ec8799_3394_1_71 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_80 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3394_1_51

@[reducible] noncomputable def ec8799_3394_1_81 :
    Nat :=
  ec8799_3394_1_44 ec8799_3394_1_10

@[reducible] noncomputable def ec8799_3394_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_48

@[reducible] noncomputable def ec8799_3394_1_83 :
    Nat :=
  ec8799_3394_1_68 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_84 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec8799_3394_1_56

@[reducible] noncomputable def ec8799_3394_1_85 :
    Nat :=
  Nat.mul (nat_lit 1000) ec8799_3394_1_59

@[reducible] noncomputable def ec8799_3394_1_86 :
    Nat :=
  ec8799_3394_1_41 ec8799_3394_1_10

@[reducible] noncomputable def ec8799_3394_1_87 :
    Nat :=
  ec8799_3394_1_39 ec8799_3394_1_5

@[reducible] noncomputable def ec8799_3394_1_89 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) (nat_lit 1) (ec8799_3394_1_32 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4004))

@[reducible] noncomputable def ec8799_3394_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) (nat_lit 1) ec8799_3394_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004004))

@[reducible] noncomputable def ec8799_3394_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_82

@[reducible] noncomputable def ec8799_3394_1_94 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) (nat_lit 1) ec8799_3394_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 438057584))

@[reducible] noncomputable def ec8799_3394_1_96 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec8799_3394_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec8799_3394_1_98 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec8799_3394_1_79

@[reducible] noncomputable def ec8799_3394_1_99 :
    Nat :=
  ec8799_3394_1_68 ec8799_3394_1_3

@[reducible] noncomputable def ec8799_3394_1_100 :
    Nat :=
  ec8799_3394_1_71 ec8799_3394_1_3

@[reducible] noncomputable def ec8799_3394_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000004) (nat_lit 1) ec8799_3394_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000000004))

@[reducible] noncomputable def ec8799_3394_1_103 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec8799_3394_1_80

@[reducible] noncomputable def ec8799_3394_1_104 :
    Nat :=
  ec8799_3394_1_7 ec8799_3394_1_77

@[reducible] noncomputable def ec8799_3394_1_105 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999998)) ec8799_3394_1_78

@[reducible] noncomputable def ec8799_3394_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_93

@[reducible] noncomputable def ec8799_3394_1_107 :
    Nat :=
  ec8799_3394_1_68 ec8799_3394_1_29

@[reducible] noncomputable def ec8799_3394_1_108 :
    Nat :=
  Nat.mul (nat_lit 1000) ec8799_3394_1_100

@[reducible] noncomputable def ec8799_3394_1_110 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_54 (ec8799_3394_1_28 p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.M p)

@[reducible] noncomputable def ec8799_3394_1_111 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_54 (ec8799_3394_1_49 p)

@[reducible] noncomputable def ec8799_3394_1_112 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_106

@[reducible] noncomputable def ec8799_3394_1_114 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_110 p)

@[reducible] noncomputable def ec8799_3394_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_112

@[reducible] noncomputable def ec8799_3394_1_117 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_102 (ec8799_3394_1_28 p)

@[reducible] noncomputable def ec8799_3394_1_119 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_117 p C

@[reducible] noncomputable def ec8799_3394_1_120 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_95 C (ec8799_3394_1_49 p)

@[reducible] noncomputable def ec8799_3394_1_121 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec8799_3394_1_26

@[reducible] noncomputable def ec8799_3394_1_122 :
    Nat :=
  Nat.add ec8799_3394_1_84 ec8799_3394_1_87

@[reducible] noncomputable def ec8799_3394_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_116

@[reducible] noncomputable def ec8799_3394_1_125 :
    Nat :=
  Nat.add ec8799_3394_1_74 ec8799_3394_1_76

@[reducible] noncomputable def ec8799_3394_1_126 :
    Nat :=
  Nat.add ec8799_3394_1_85 ec8799_3394_1_81

@[reducible] noncomputable def ec8799_3394_1_127 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_111 p ec8799_3394_1_42

@[reducible] noncomputable def ec8799_3394_1_128 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_119 p C)

@[reducible] noncomputable def ec8799_3394_1_129 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) ec8799_3394_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) ec8799_3394_1_3 (ec8799_3394_1_32 p) ec8799_3394_1_92

@[reducible] noncomputable def ec8799_3394_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_123

@[reducible] noncomputable def ec8799_3394_1_134 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_1 (ec8799_3394_1_121 p)

@[reducible] noncomputable def ec8799_3394_1_135 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_111 p ec8799_3394_1_62

@[reducible] noncomputable def ec8799_3394_1_136 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_102 (ec8799_3394_1_27 p) ec8799_3394_1_26

@[reducible] noncomputable def ec8799_3394_1_137 :
    Nat :=
  Nat.add ec8799_3394_1_98 ec8799_3394_1_99

@[reducible] noncomputable def ec8799_3394_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_130

@[reducible] noncomputable def ec8799_3394_1_140 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_134 p)

@[reducible] noncomputable def ec8799_3394_1_141 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_136 p)

@[reducible] noncomputable def ec8799_3394_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec8799_3394_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec8799_3394_1_5 ec8799_3394_1_72 ec8799_3394_1_96

@[reducible] noncomputable def ec8799_3394_1_145 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_139

@[reducible] noncomputable def ec8799_3394_1_147 :
    Nat :=
  ec8799_3394_1_7 ec8799_3394_1_137

@[reducible] noncomputable def ec8799_3394_1_148 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_145

@[reducible] noncomputable def ec8799_3394_1_149 :
    Nat :=
  Nat.add ec8799_3394_1_108 ec8799_3394_1_107

@[reducible] noncomputable def ec8799_3394_1_151 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_148

@[reducible] noncomputable def ec8799_3394_1_153 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_111 p (ec8799_3394_1_115 C)

@[reducible] noncomputable def ec8799_3394_1_155 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_3394_1_36 ec8799_3394_1_143

@[reducible] noncomputable def ec8799_3394_1_156 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_95 C (ec8799_3394_1_127 p)

@[reducible] noncomputable def ec8799_3394_1_157 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_151

@[reducible] noncomputable def ec8799_3394_1_159 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_102 (ec8799_3394_1_110 p) ec8799_3394_1_30

@[reducible] noncomputable def ec8799_3394_1_163 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3394_1_54 ec8799_3394_1_124 (ec8799_3394_1_32 p)

@[reducible] noncomputable def ec8799_3394_1_165 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec8799_3394_1_153 p C)

@[reducible] noncomputable def ec8799_3394_1_166 :
    Nat :=
  Nat.add ec8799_3394_1_104 ec8799_3394_1_126

@[reducible] noncomputable def ec8799_3394_1_169 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_163 p)

@[reducible] noncomputable def ec8799_3394_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_157

@[reducible] noncomputable def ec8799_3394_1_171 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_159 p)

@[reducible] noncomputable def ec8799_3394_1_172 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000000004) ec8799_3394_1_4) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000000004) ec8799_3394_1_4 (ec8799_3394_1_119 p C) ec8799_3394_1_101

@[reducible] noncomputable def ec8799_3394_1_174 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_170

@[reducible] noncomputable def ec8799_3394_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_6 ec8799_3394_1_133 ec8799_3394_1_94

@[reducible] noncomputable def ec8799_3394_1_176 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_174

@[reducible] noncomputable def ec8799_3394_1_177 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_176

@[reducible] noncomputable def ec8799_3394_1_178 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000000004) ec8799_3394_1_25 (ec8799_3394_1_172 p C)

@[reducible] noncomputable def ec8799_3394_1_180 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3394_1_120 p C) (ec8799_3394_1_135 p)

@[reducible] noncomputable def ec8799_3394_1_184 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_177

@[reducible] noncomputable def ec8799_3394_1_185 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_173 C (ec8799_3394_1_49 p)

@[reducible] noncomputable def ec8799_3394_1_186 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_117 p (ec8799_3394_1_144 C)

@[reducible] noncomputable def ec8799_3394_1_187 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_184

@[reducible] noncomputable def ec8799_3394_1_188 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3394_1_186 p C)

@[reducible] noncomputable def ec8799_3394_1_189 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_111 p (ec8799_3394_1_160 C)

@[reducible] noncomputable def ec8799_3394_1_190 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_187

@[reducible] noncomputable def ec8799_3394_1_191 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4004) ec8799_3394_1_10) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4004) ec8799_3394_1_10 (ec8799_3394_1_163 p) (ec8799_3394_1_89 p)

@[reducible] noncomputable def ec8799_3394_1_193 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_190

@[reducible] noncomputable def ec8799_3394_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_193

@[reducible] noncomputable def ec8799_3394_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_194

@[reducible] noncomputable def ec8799_3394_1_196 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3394_1_195

@[reducible] noncomputable def ec8799_3394_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3394_1_195

@[reducible] noncomputable def ec8799_3394_1_199 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4004) ec8799_3394_1_31 (ec8799_3394_1_191 p)

@[reducible] noncomputable def ec8799_3394_1_201 :
    Nat :=
  ec8799_3394_1_196 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_202 :
    Nat :=
  ec8799_3394_1_197 (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_206 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_6

@[reducible] noncomputable def ec8799_3394_1_207 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_173 C (ec8799_3394_1_127 p)

@[reducible] noncomputable def ec8799_3394_1_208 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3394_1_202

@[reducible] noncomputable def ec8799_3394_1_209 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_6

@[reducible] noncomputable def ec8799_3394_1_210 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_33

@[reducible] noncomputable def ec8799_3394_1_211 :
    Nat :=
  Nat.mul (nat_lit 594) ec8799_3394_1_209

@[reducible] noncomputable def ec8799_3394_1_212 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_33

@[reducible] noncomputable def ec8799_3394_1_213 :
    Nat :=
  ec8799_3394_1_8 ec8799_3394_1_208

@[reducible] noncomputable def ec8799_3394_1_214 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004004) ec8799_3394_1_29) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004004) ec8799_3394_1_29 (ec8799_3394_1_163 p) (ec8799_3394_1_129 p)

@[reducible] noncomputable def ec8799_3394_1_215 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_48

@[reducible] noncomputable def ec8799_3394_1_216 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_48

@[reducible] noncomputable def ec8799_3394_1_217 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_82

@[reducible] noncomputable def ec8799_3394_1_218 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_82

@[reducible] noncomputable def ec8799_3394_1_220 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_93

@[reducible] noncomputable def ec8799_3394_1_221 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_93

@[reducible] noncomputable def ec8799_3394_1_222 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_33) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_33 (ec8799_3394_1_128 p C) ec8799_3394_1_175

@[reducible] noncomputable def ec8799_3394_1_223 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_106

@[reducible] noncomputable def ec8799_3394_1_224 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_106

@[reducible] noncomputable def ec8799_3394_1_225 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_112

@[reducible] noncomputable def ec8799_3394_1_226 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_112

@[reducible] noncomputable def ec8799_3394_1_230 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004004) ec8799_3394_1_53 (ec8799_3394_1_214 p)

@[reducible] noncomputable def ec8799_3394_1_232 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_116

@[reducible] noncomputable def ec8799_3394_1_234 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_116

@[reducible] noncomputable def ec8799_3394_1_235 :
    Nat :=
  Nat.mul (nat_lit 40) ec8799_3394_1_225

@[reducible] noncomputable def ec8799_3394_1_237 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_123

@[reducible] noncomputable def ec8799_3394_1_238 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_123

@[reducible] noncomputable def ec8799_3394_1_239 :
    Nat :=
  Nat.mul (nat_lit 500) ec8799_3394_1_237

@[reducible] noncomputable def ec8799_3394_1_240 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_130

@[reducible] noncomputable def ec8799_3394_1_241 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_130

@[reducible] noncomputable def ec8799_3394_1_242 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_139

@[reducible] noncomputable def ec8799_3394_1_243 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_139

@[reducible] noncomputable def ec8799_3394_1_244 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_145

@[reducible] noncomputable def ec8799_3394_1_245 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_145

@[reducible] noncomputable def ec8799_3394_1_246 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_148

@[reducible] noncomputable def ec8799_3394_1_247 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_148

@[reducible] noncomputable def ec8799_3394_1_248 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_151

@[reducible] noncomputable def ec8799_3394_1_249 :
    Nat :=
  Nat.mul (nat_lit 100) ec8799_3394_1_247

@[reducible] noncomputable def ec8799_3394_1_250 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_151

@[reducible] noncomputable def ec8799_3394_1_251 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_157

@[reducible] noncomputable def ec8799_3394_1_252 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_157

@[reducible] noncomputable def ec8799_3394_1_255 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_3394_1_252

@[reducible] noncomputable def ec8799_3394_1_256 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_170

@[reducible] noncomputable def ec8799_3394_1_257 :
    Nat :=
  Nat.mul (nat_lit 3) ec8799_3394_1_252

@[reducible] noncomputable def ec8799_3394_1_258 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_170

@[reducible] noncomputable def ec8799_3394_1_259 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_174

@[reducible] noncomputable def ec8799_3394_1_260 :
    Nat :=
  Nat.mul (nat_lit 3) ec8799_3394_1_256

@[reducible] noncomputable def ec8799_3394_1_261 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_174

@[reducible] noncomputable def ec8799_3394_1_262 :
    Nat :=
  Nat.mul (nat_lit 256) ec8799_3394_1_258

@[reducible] noncomputable def ec8799_3394_1_263 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_3394_1_256

@[reducible] noncomputable def ec8799_3394_1_264 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_176

@[reducible] noncomputable def ec8799_3394_1_265 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_176

@[reducible] noncomputable def ec8799_3394_1_266 :
    Nat → Nat :=
  Nat.add ec8799_3394_1_264

@[reducible] noncomputable def ec8799_3394_1_267 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_177

@[reducible] noncomputable def ec8799_3394_1_268 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_177

@[reducible] noncomputable def ec8799_3394_1_269 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_48) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_48 (ec8799_3394_1_120 p C) (ec8799_3394_1_222 p C)

@[reducible] noncomputable def ec8799_3394_1_270 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_184

@[reducible] noncomputable def ec8799_3394_1_271 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_184

@[reducible] noncomputable def ec8799_3394_1_272 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_187

@[reducible] noncomputable def ec8799_3394_1_273 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_187

@[reducible] noncomputable def ec8799_3394_1_274 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_190

@[reducible] noncomputable def ec8799_3394_1_275 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_190

@[reducible] noncomputable def ec8799_3394_1_276 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_193

@[reducible] noncomputable def ec8799_3394_1_277 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_193

@[reducible] noncomputable def ec8799_3394_1_278 :
    Nat :=
  ec8799_3394_1_197 ec8799_3394_1_194

@[reducible] noncomputable def ec8799_3394_1_279 :
    Nat :=
  ec8799_3394_1_196 ec8799_3394_1_194

@[reducible] noncomputable def ec8799_3394_1_280 :
    Nat :=
  Nat.add ec8799_3394_1_201 ec8799_3394_1_206

@[reducible] noncomputable def ec8799_3394_1_281 :
    Nat :=
  ec8799_3394_1_8 ec8799_3394_1_280

@[reducible] noncomputable def ec8799_3394_1_283 :
    Nat :=
  Nat.add ec8799_3394_1_212 ec8799_3394_1_215

@[reducible] noncomputable def ec8799_3394_1_284 :
    Nat :=
  ec8799_3394_1_11 ec8799_3394_1_283

@[reducible] noncomputable def ec8799_3394_1_285 :
    Nat :=
  Nat.add ec8799_3394_1_220 ec8799_3394_1_217

@[reducible] noncomputable def ec8799_3394_1_286 :
    Nat :=
  Nat.add ec8799_3394_1_218 ec8799_3394_1_223

@[reducible] noncomputable def ec8799_3394_1_287 :
    Nat :=
  ec8799_3394_1_12 ec8799_3394_1_285

@[reducible] noncomputable def ec8799_3394_1_288 :
    Nat :=
  ec8799_3394_1_12 ec8799_3394_1_286

@[reducible] noncomputable def ec8799_3394_1_289 :
    Nat :=
  Nat.add ec8799_3394_1_242 ec8799_3394_1_210

@[reducible] noncomputable def ec8799_3394_1_290 :
    Nat :=
  Nat.add ec8799_3394_1_224 ec8799_3394_1_235

@[reducible] noncomputable def ec8799_3394_1_291 :
    Nat :=
  ec8799_3394_1_11 ec8799_3394_1_289

@[reducible] noncomputable def ec8799_3394_1_292 :
    Nat :=
  ec8799_3394_1_12 ec8799_3394_1_290

@[reducible] noncomputable def ec8799_3394_1_293 :
    Nat :=
  Nat.add ec8799_3394_1_209 ec8799_3394_1_251

@[reducible] noncomputable def ec8799_3394_1_294 :
    Nat :=
  Nat.add ec8799_3394_1_216 ec8799_3394_1_250

@[reducible] noncomputable def ec8799_3394_1_295 :
    Nat :=
  Nat.add ec8799_3394_1_244 ec8799_3394_1_221

@[reducible] noncomputable def ec8799_3394_1_296 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 11554559)) ec8799_3394_1_293

@[reducible] noncomputable def ec8799_3394_1_297 :
    Nat :=
  Nat.add ec8799_3394_1_239 ec8799_3394_1_234

@[reducible] noncomputable def ec8799_3394_1_298 :
    Nat :=
  ec8799_3394_1_12 ec8799_3394_1_295

@[reducible] noncomputable def ec8799_3394_1_299 :
    Nat :=
  Nat.add ec8799_3394_1_211 ec8799_3394_1_262

@[reducible] noncomputable def ec8799_3394_1_300 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_82) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_82 (ec8799_3394_1_188 p C) (ec8799_3394_1_269 p C)

@[reducible] noncomputable def ec8799_3394_1_301 :
    Nat :=
  ec8799_3394_1_0 ec8799_3394_1_297

@[reducible] noncomputable def ec8799_3394_1_302 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 45134)) ec8799_3394_1_299

@[reducible] noncomputable def ec8799_3394_1_303 :
    Nat :=
  Nat.add ec8799_3394_1_241 ec8799_3394_1_243

@[reducible] noncomputable def ec8799_3394_1_306 :
    Nat :=
  Nat.add ec8799_3394_1_240 ec8799_3394_1_248

@[reducible] noncomputable def ec8799_3394_1_307 :
    Nat :=
  ec8799_3394_1_11 ec8799_3394_1_306

@[reducible] noncomputable def ec8799_3394_1_308 :
    Nat :=
  Nat.add ec8799_3394_1_249 ec8799_3394_1_245

@[reducible] noncomputable def ec8799_3394_1_309 :
    Nat :=
  Nat.add ec8799_3394_1_232 ec8799_3394_1_267

@[reducible] noncomputable def ec8799_3394_1_310 :
    Nat :=
  ec8799_3394_1_266 ec8799_3394_1_238

@[reducible] noncomputable def ec8799_3394_1_311 :
    Nat :=
  ec8799_3394_1_12 ec8799_3394_1_308

@[reducible] noncomputable def ec8799_3394_1_312 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1919999)) ec8799_3394_1_310

@[reducible] noncomputable def ec8799_3394_1_314 :
    Nat :=
  ec8799_3394_1_0 ec8799_3394_1_309

@[reducible] noncomputable def ec8799_3394_1_315 :
    Nat :=
  Nat.add ec8799_3394_1_268 ec8799_3394_1_241

@[reducible] noncomputable def ec8799_3394_1_316 :
    Nat :=
  ec8799_3394_1_0 ec8799_3394_1_315

@[reducible] noncomputable def ec8799_3394_1_317 :
    Nat :=
  Nat.add ec8799_3394_1_270 ec8799_3394_1_243

@[reducible] noncomputable def ec8799_3394_1_318 :
    Nat :=
  Nat.add ec8799_3394_1_213 ec8799_3394_1_281

@[reducible] noncomputable def ec8799_3394_1_319 :
    Nat :=
  ec8799_3394_1_0 ec8799_3394_1_317

@[reducible] noncomputable def ec8799_3394_1_320 :
    Nat :=
  Nat.add ec8799_3394_1_261 ec8799_3394_1_265

@[reducible] noncomputable def ec8799_3394_1_321 :
    Nat :=
  ec8799_3394_1_9 ec8799_3394_1_320

@[reducible] noncomputable def ec8799_3394_1_322 :
    Nat :=
  Nat.add ec8799_3394_1_272 ec8799_3394_1_259

@[reducible] noncomputable def ec8799_3394_1_323 :
    Nat :=
  Nat.add ec8799_3394_1_255 ec8799_3394_1_277

@[reducible] noncomputable def ec8799_3394_1_324 :
    Nat :=
  ec8799_3394_1_9 ec8799_3394_1_322

@[reducible] noncomputable def ec8799_3394_1_325 :
    Nat :=
  Nat.add ec8799_3394_1_257 ec8799_3394_1_279

@[reducible] noncomputable def ec8799_3394_1_326 :
    Nat :=
  Nat.add ec8799_3394_1_263 ec8799_3394_1_276

@[reducible] noncomputable def ec8799_3394_1_327 :
    Nat :=
  ec8799_3394_1_266 ec8799_3394_1_274

@[reducible] noncomputable def ec8799_3394_1_328 :
    Nat :=
  Nat.add ec8799_3394_1_260 ec8799_3394_1_278

@[reducible] noncomputable def ec8799_3394_1_329 :
    Nat :=
  ec8799_3394_1_9 ec8799_3394_1_326

@[reducible] noncomputable def ec8799_3394_1_330 :
    Nat :=
  ec8799_3394_1_0 ec8799_3394_1_328

@[reducible] noncomputable def ec8799_3394_1_332 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_93) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_93 (ec8799_3394_1_185 p C) (ec8799_3394_1_300 p C)

@[reducible] noncomputable def ec8799_3394_1_334 :
    Nat :=
  Nat.add ec8799_3394_1_226 ec8799_3394_1_303

@[reducible] noncomputable def ec8799_3394_1_335 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2559)) ec8799_3394_1_334

@[reducible] noncomputable def ec8799_3394_1_336 :
    Nat :=
  Nat.add ec8799_3394_1_294 ec8799_3394_1_246

@[reducible] noncomputable def ec8799_3394_1_337 :
    Nat :=
  ec8799_3394_1_11 ec8799_3394_1_336

@[reducible] noncomputable def ec8799_3394_1_338 :
    Nat :=
  Nat.add ec8799_3394_1_284 ec8799_3394_1_287

@[reducible] noncomputable def ec8799_3394_1_339 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_106) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_106 (ec8799_3394_1_171 p) (ec8799_3394_1_332 p C)

@[reducible] noncomputable def ec8799_3394_1_341 :
    Nat :=
  Nat.add ec8799_3394_1_323 ec8799_3394_1_273

@[reducible] noncomputable def ec8799_3394_1_342 :
    Nat :=
  Nat.add ec8799_3394_1_327 ec8799_3394_1_271

@[reducible] noncomputable def ec8799_3394_1_343 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_112) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_112 (ec8799_3394_1_114 p) (ec8799_3394_1_339 p C)

@[reducible] noncomputable def ec8799_3394_1_344 :
    Nat :=
  ec8799_3394_1_9 ec8799_3394_1_341

@[reducible] noncomputable def ec8799_3394_1_345 :
    Nat :=
  ec8799_3394_1_0 ec8799_3394_1_342

@[reducible] noncomputable def ec8799_3394_1_346 :
    Nat :=
  Nat.add ec8799_3394_1_325 ec8799_3394_1_275

@[reducible] noncomputable def ec8799_3394_1_347 :
    Nat :=
  ec8799_3394_1_0 ec8799_3394_1_346

@[reducible] noncomputable def ec8799_3394_1_348 :
    Nat :=
  Nat.add ec8799_3394_1_301 ec8799_3394_1_298

@[reducible] noncomputable def ec8799_3394_1_349 :
    Nat :=
  Nat.add ec8799_3394_1_307 ec8799_3394_1_296

@[reducible] noncomputable def ec8799_3394_1_350 :
    Nat :=
  Nat.add ec8799_3394_1_288 ec8799_3394_1_318

@[reducible] noncomputable def ec8799_3394_1_351 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_116 (ec8799_3394_1_141 p) (ec8799_3394_1_343 p C)

@[reducible] noncomputable def ec8799_3394_1_352 :
    Nat :=
  Nat.add ec8799_3394_1_312 ec8799_3394_1_319

@[reducible] noncomputable def ec8799_3394_1_353 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_123 (ec8799_3394_1_60 p) (ec8799_3394_1_351 p C)

@[reducible] noncomputable def ec8799_3394_1_354 :
    Nat :=
  Nat.add ec8799_3394_1_329 ec8799_3394_1_330

@[reducible] noncomputable def ec8799_3394_1_355 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_130) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_130 (ec8799_3394_1_49 p) (ec8799_3394_1_353 p C)

@[reducible] noncomputable def ec8799_3394_1_356 :
    Nat :=
  Nat.add ec8799_3394_1_311 ec8799_3394_1_337

@[reducible] noncomputable def ec8799_3394_1_357 :
    Nat :=
  Nat.add ec8799_3394_1_335 ec8799_3394_1_316

@[reducible] noncomputable def ec8799_3394_1_358 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_139) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_139 (ec8799_3394_1_21 p) (ec8799_3394_1_355 p C)

@[reducible] noncomputable def ec8799_3394_1_359 :
    Nat :=
  Nat.add ec8799_3394_1_314 ec8799_3394_1_338

@[reducible] noncomputable def ec8799_3394_1_360 :
    Nat :=
  Nat.add ec8799_3394_1_345 ec8799_3394_1_291

@[reducible] noncomputable def ec8799_3394_1_361 :
    Nat :=
  Nat.add ec8799_3394_1_292 ec8799_3394_1_348

@[reducible] noncomputable def ec8799_3394_1_362 :
    Nat :=
  Nat.add ec8799_3394_1_324 ec8799_3394_1_344

@[reducible] noncomputable def ec8799_3394_1_363 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_145) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_145 (ec8799_3394_1_189 p C) (ec8799_3394_1_358 p C)

@[reducible] noncomputable def ec8799_3394_1_364 :
    Nat :=
  Nat.add ec8799_3394_1_321 ec8799_3394_1_352

@[reducible] noncomputable def ec8799_3394_1_365 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_148) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_148 (ec8799_3394_1_153 p C) (ec8799_3394_1_363 p C)

@[reducible] noncomputable def ec8799_3394_1_366 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_151) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_151 (ec8799_3394_1_135 p) (ec8799_3394_1_365 p C)

@[reducible] noncomputable def ec8799_3394_1_368 :
    Nat :=
  Nat.add ec8799_3394_1_302 ec8799_3394_1_362

@[reducible] noncomputable def ec8799_3394_1_369 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_157) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_157 ec8799_3394_1_17 (ec8799_3394_1_366 p C)

@[reducible] noncomputable def ec8799_3394_1_370 :
    Nat :=
  Nat.add ec8799_3394_1_347 ec8799_3394_1_354

@[reducible] noncomputable def ec8799_3394_1_371 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_170) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_170 ec8799_3394_1_18 (ec8799_3394_1_369 p C)

@[reducible] noncomputable def ec8799_3394_1_372 :
    Nat :=
  Nat.add ec8799_3394_1_356 ec8799_3394_1_349

@[reducible] noncomputable def ec8799_3394_1_373 :
    Nat :=
  Nat.add ec8799_3394_1_350 ec8799_3394_1_359

@[reducible] noncomputable def ec8799_3394_1_374 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_174) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_174 ec8799_3394_1_90 (ec8799_3394_1_371 p C)

@[reducible] noncomputable def ec8799_3394_1_375 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_176) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_176 (ec8799_3394_1_52 p) (ec8799_3394_1_374 p C)

@[reducible] noncomputable def ec8799_3394_1_376 :
    Nat :=
  Nat.add ec8799_3394_1_360 ec8799_3394_1_357

@[reducible] noncomputable def ec8799_3394_1_377 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_177) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_177 (ec8799_3394_1_140 p) (ec8799_3394_1_375 p C)

@[reducible] noncomputable def ec8799_3394_1_380 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_184) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_184 (ec8799_3394_1_169 p) (ec8799_3394_1_377 p C)

@[reducible] noncomputable def ec8799_3394_1_381 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_187) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_187 ec8799_3394_1_19 (ec8799_3394_1_380 p C)

@[reducible] noncomputable def ec8799_3394_1_382 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_190) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_190 ec8799_3394_1_20 (ec8799_3394_1_381 p C)

@[reducible] noncomputable def ec8799_3394_1_383 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_193) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_193 ec8799_3394_1_15 (ec8799_3394_1_382 p C)

@[reducible] noncomputable def ec8799_3394_1_384 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 438057584) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 438057584) ec8799_3394_1_194) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 438057584) ec8799_3394_1_194 ec8799_3394_1_22 (ec8799_3394_1_383 p C)

@[reducible] noncomputable def ec8799_3394_1_385 :
    Nat :=
  Nat.add ec8799_3394_1_361 ec8799_3394_1_372

@[reducible] noncomputable def ec8799_3394_1_390 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 438057584) ec8799_3394_1_195 (ec8799_3394_1_384 p C)

@[reducible] noncomputable def ec8799_3394_1_402 :
    Nat :=
  Nat.add ec8799_3394_1_368 ec8799_3394_1_370

@[reducible] noncomputable def ec8799_3394_1_403 :
    Nat :=
  Nat.add ec8799_3394_1_364 ec8799_3394_1_376

@[reducible] noncomputable def ec8799_3394_1_404 :
    Nat :=
  Nat.add ec8799_3394_1_373 ec8799_3394_1_385

@[reducible] noncomputable def ec8799_3394_1_407 :
    Nat :=
  Nat.add ec8799_3394_1_402 ec8799_3394_1_403

@[reducible] noncomputable def ec8799_3394_1_631 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_119 p C

@[reducible] noncomputable def ec8799_3394_1_633 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_178 p C

@[reducible] noncomputable def ec8799_3394_1_636 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3394_1_186 p C

@[reducible] noncomputable def ec8799_3454_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_20 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q p)

@[reducible] noncomputable def ec8799_3454_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) ec8799_3454_1_3

@[reducible] noncomputable def ec8799_3454_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec8799_3454_1_12

@[reducible] noncomputable def ec8799_3454_1_24 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m p)

@[reducible] noncomputable def ec8799_3454_1_25 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_5 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p)

@[reducible] noncomputable def ec8799_3454_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec8799_3454_1_2

@[reducible] noncomputable def ec8799_3454_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_10

@[reducible] noncomputable def ec8799_3454_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec8799_3454_1_8

@[reducible] noncomputable def ec8799_3454_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec8799_3454_1_4

@[reducible] noncomputable def ec8799_3454_1_35 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3454_1_33

@[reducible] noncomputable def ec8799_3454_1_36 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3454_1_33

@[reducible] noncomputable def ec8799_3454_1_38 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3454_1_23

@[reducible] noncomputable def ec8799_3454_1_40 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3454_1_22

@[reducible] noncomputable def ec8799_3454_1_43 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3454_1_22

@[reducible] noncomputable def ec8799_3454_1_44 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3454_1_32

@[reducible] noncomputable def ec8799_3454_1_45 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3454_1_23

@[reducible] noncomputable def ec8799_3454_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3454_1_32

@[reducible] noncomputable def ec8799_3454_1_48 :
    Nat :=
  ec8799_3454_1_36 (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_49 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_20 p)

@[reducible] noncomputable def ec8799_3454_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_31

@[reducible] noncomputable def ec8799_3454_1_51 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_25 p)

@[reducible] noncomputable def ec8799_3454_1_52 :
    Nat :=
  ec8799_3454_1_38 (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_53 :
    Nat :=
  ec8799_3454_1_44 (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec8799_3454_1_26

@[reducible] noncomputable def ec8799_3454_1_57 :
    Nat :=
  ec8799_3454_1_35 (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_58 :
    Nat :=
  ec8799_3454_1_40 (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_59 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_24 p)

@[reducible] noncomputable def ec8799_3454_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3454_1_55

@[reducible] noncomputable def ec8799_3454_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3454_1_55

@[reducible] noncomputable def ec8799_3454_1_71 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3454_1_48

@[reducible] noncomputable def ec8799_3454_1_72 :
    Nat :=
  ec8799_3454_1_40 ec8799_3454_1_3

@[reducible] noncomputable def ec8799_3454_1_73 :
    Nat :=
  Nat.mul (nat_lit 256) ec8799_3454_1_53

@[reducible] noncomputable def ec8799_3454_1_74 :
    Nat :=
  ec8799_3454_1_44 ec8799_3454_1_8

@[reducible] noncomputable def ec8799_3454_1_75 :
    Nat :=
  ec8799_3454_1_46 ec8799_3454_1_8

@[reducible] noncomputable def ec8799_3454_1_76 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) (nat_lit 1) ec8799_3454_1_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 32))

@[reducible] noncomputable def ec8799_3454_1_77 :
    Nat :=
  ec8799_3454_1_45 ec8799_3454_1_12

@[reducible] noncomputable def ec8799_3454_1_78 :
    Nat :=
  ec8799_3454_1_69 (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_79 :
    Nat :=
  ec8799_3454_1_61 (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_80 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec8799_3454_1_57

@[reducible] noncomputable def ec8799_3454_1_81 :
    Nat :=
  ec8799_3454_1_43 ec8799_3454_1_3

@[reducible] noncomputable def ec8799_3454_1_82 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 500) (ec8799_3454_1_51 p)

@[reducible] noncomputable def ec8799_3454_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_50

@[reducible] noncomputable def ec8799_3454_1_84 :
    Nat :=
  ec8799_3454_1_38 ec8799_3454_1_12

@[reducible] noncomputable def ec8799_3454_1_85 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) (nat_lit 1) ec8799_3454_1_15 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 28))

@[reducible] noncomputable def ec8799_3454_1_86 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) (nat_lit 1) ec8799_3454_1_19 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3400))

@[reducible] noncomputable def ec8799_3454_1_87 :
    Nat :=
  ec8799_3454_1_36 ec8799_3454_1_4

@[reducible] noncomputable def ec8799_3454_1_90 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) (nat_lit 1) ec8799_3454_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1426319472))

@[reducible] noncomputable def ec8799_3454_1_91 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3454_1_74

@[reducible] noncomputable def ec8799_3454_1_92 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec8799_3454_1_42 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec8799_3454_1_93 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3454_1_84

@[reducible] noncomputable def ec8799_3454_1_94 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @Inv.inv Real Real.instInv (@OAI.NumberTheory.ExtendedRiemannHypothesis.Low.s K ec_h2 ec_h3 Q E (L k))

@[reducible] noncomputable def ec8799_3454_1_95 :
    Nat :=
  ec8799_3454_1_61 ec8799_3454_1_2

@[reducible] noncomputable def ec8799_3454_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_83

@[reducible] noncomputable def ec8799_3454_1_97 :
    Nat :=
  Nat.mul (nat_lit 594) ec8799_3454_1_75

@[reducible] noncomputable def ec8799_3454_1_98 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3454_1_72

@[reducible] noncomputable def ec8799_3454_1_99 :
    Nat :=
  Nat.mul (nat_lit 500) ec8799_3454_1_81

@[reducible] noncomputable def ec8799_3454_1_101 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_3454_1_77

@[reducible] noncomputable def ec8799_3454_1_102 :
    Nat :=
  ec8799_3454_1_69 ec8799_3454_1_2

@[reducible] noncomputable def ec8799_3454_1_103 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3454_1_78

@[reducible] noncomputable def ec8799_3454_1_104 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec8799_3454_1_71

@[reducible] noncomputable def ec8799_3454_1_108 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3454_1_102

@[reducible] noncomputable def ec8799_3454_1_110 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_3454_1_95

@[reducible] noncomputable def ec8799_3454_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_96

@[reducible] noncomputable def ec8799_3454_1_112 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_94 X Bit K E ec_h2 ec_h3 Q p n L k)

@[reducible] noncomputable def ec8799_3454_1_113 :
    Nat :=
  ec8799_3454_1_69 ec8799_3454_1_26

@[reducible] noncomputable def ec8799_3454_1_114 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 499)) ec8799_3454_1_98

@[reducible] noncomputable def ec8799_3454_1_115 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec8799_3454_1_91

@[reducible] noncomputable def ec8799_3454_1_116 :
    Nat :=
  ec8799_3454_1_1 ec8799_3454_1_93

@[reducible] noncomputable def ec8799_3454_1_117 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_54 (ec8799_3454_1_59 p)

@[reducible] noncomputable def ec8799_3454_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_111

@[reducible] noncomputable def ec8799_3454_1_121 :
    Nat :=
  ec8799_3454_1_1 ec8799_3454_1_108

@[reducible] noncomputable def ec8799_3454_1_124 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_106 (ec8799_3454_1_25 p)

@[reducible] noncomputable def ec8799_3454_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_118

@[reducible] noncomputable def ec8799_3454_1_126 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec8799_3454_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec8799_3454_1_2 ec8799_3454_1_18 ec8799_3454_1_76

@[reducible] noncomputable def ec8799_3454_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 28) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 28) ec8799_3454_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 28) ec8799_3454_1_12 ec8799_3454_1_19 ec8799_3454_1_85

@[reducible] noncomputable def ec8799_3454_1_128 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3454_1_117 p (ec8799_3454_1_16 C)

@[reducible] noncomputable def ec8799_3454_1_129 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B p) ec8799_3454_1_28

@[reducible] noncomputable def ec8799_3454_1_130 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_125

@[reducible] noncomputable def ec8799_3454_1_131 :
    Nat :=
  Nat.add ec8799_3454_1_80 ec8799_3454_1_87

@[reducible] noncomputable def ec8799_3454_1_132 :
    Nat :=
  Nat.add ec8799_3454_1_99 ec8799_3454_1_58

@[reducible] noncomputable def ec8799_3454_1_134 :
    Nat :=
  Nat.add ec8799_3454_1_101 ec8799_3454_1_52

@[reducible] noncomputable def ec8799_3454_1_135 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_117 p ec8799_3454_1_42

@[reducible] noncomputable def ec8799_3454_1_136 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_10 ec8799_3454_1_15 ec8799_3454_1_90

@[reducible] noncomputable def ec8799_3454_1_137 :
    Nat :=
  Nat.add ec8799_3454_1_97 ec8799_3454_1_73

@[reducible] noncomputable def ec8799_3454_1_138 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_130

@[reducible] noncomputable def ec8799_3454_1_141 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_117 p ec8799_3454_1_62

@[reducible] noncomputable def ec8799_3454_1_142 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_5 (ec8799_3454_1_129 p)

@[reducible] noncomputable def ec8799_3454_1_143 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_124 p ec8799_3454_1_28

@[reducible] noncomputable def ec8799_3454_1_144 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_124 p ec8799_3454_1_29

@[reducible] noncomputable def ec8799_3454_1_145 :
    Nat :=
  Nat.add ec8799_3454_1_110 ec8799_3454_1_79

@[reducible] noncomputable def ec8799_3454_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_138

@[reducible] noncomputable def ec8799_3454_1_149 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec8799_3454_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec8799_3454_1_4 ec8799_3454_1_65 ec8799_3454_1_92

@[reducible] noncomputable def ec8799_3454_1_150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_142 p)

@[reducible] noncomputable def ec8799_3454_1_151 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_143 p)

@[reducible] noncomputable def ec8799_3454_1_152 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_144 p)

@[reducible] noncomputable def ec8799_3454_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_147

@[reducible] noncomputable def ec8799_3454_1_157 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 28) ec8799_3454_1_23 ec8799_3454_1_127

@[reducible] noncomputable def ec8799_3454_1_160 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_156

@[reducible] noncomputable def ec8799_3454_1_162 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) (nat_lit 1) (ec8799_3454_1_151 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2004))

@[reducible] noncomputable def ec8799_3454_1_163 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 32) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 32) ec8799_3454_1_26) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 32) ec8799_3454_1_26 ec8799_3454_1_14 ec8799_3454_1_126

@[reducible] noncomputable def ec8799_3454_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_160

@[reducible] noncomputable def ec8799_3454_1_166 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3454_1_117 p (ec8799_3454_1_122 C)

@[reducible] noncomputable def ec8799_3454_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_164

@[reducible] noncomputable def ec8799_3454_1_172 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec8799_3454_1_33 ec8799_3454_1_149

@[reducible] noncomputable def ec8799_3454_1_175 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) (ec8799_3454_1_166 p C)

@[reducible] noncomputable def ec8799_3454_1_179 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_171

@[reducible] noncomputable def ec8799_3454_1_180 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ ec8799_3454_1_54 (ec8799_3454_1_24 p) (ec8799_3454_1_144 p)

@[reducible] noncomputable def ec8799_3454_1_181 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_179

@[reducible] noncomputable def ec8799_3454_1_183 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3400) ec8799_3454_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3400) ec8799_3454_1_8 ec8799_3454_1_140 ec8799_3454_1_86

@[reducible] noncomputable def ec8799_3454_1_184 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_180 p)

@[reducible] noncomputable def ec8799_3454_1_185 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_181

@[reducible] noncomputable def ec8799_3454_1_186 :
    Nat :=
  Nat.add ec8799_3454_1_145 ec8799_3454_1_113

@[reducible] noncomputable def ec8799_3454_1_190 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 32) ec8799_3454_1_55 ec8799_3454_1_163

@[reducible] noncomputable def ec8799_3454_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_185

@[reducible] noncomputable def ec8799_3454_1_195 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_192

@[reducible] noncomputable def ec8799_3454_1_197 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2004) ec8799_3454_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2004) ec8799_3454_1_3 (ec8799_3454_1_51 p) (ec8799_3454_1_162 p)

@[reducible] noncomputable def ec8799_3454_1_198 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3454_1_128 p C) (ec8799_3454_1_141 p)

@[reducible] noncomputable def ec8799_3454_1_199 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3454_1_106 (ec8799_3454_1_24 p) (ec8799_3454_1_153 C)

@[reducible] noncomputable def ec8799_3454_1_201 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3454_1_182 C (ec8799_3454_1_59 p)

@[reducible] noncomputable def ec8799_3454_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3400) ec8799_3454_1_32 ec8799_3454_1_183

@[reducible] noncomputable def ec8799_3454_1_207 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_195

@[reducible] noncomputable def ec8799_3454_1_208 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_199 p C)

@[reducible] noncomputable def ec8799_3454_1_209 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3454_1_117 p (ec8799_3454_1_167 C)

@[reducible] noncomputable def ec8799_3454_1_210 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_207

@[reducible] noncomputable def ec8799_3454_1_211 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3454_1_54 (ec8799_3454_1_180 p) (ec8799_3454_1_17 u)

@[reducible] noncomputable def ec8799_3454_1_213 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_211 p u)

@[reducible] noncomputable def ec8799_3454_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_210

@[reducible] noncomputable def ec8799_3454_1_215 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2004) ec8799_3454_1_22 (ec8799_3454_1_197 p)

@[reducible] noncomputable def ec8799_3454_1_217 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec8799_3454_1_214

@[reducible] noncomputable def ec8799_3454_1_218 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec8799_3454_1_214

@[reducible] noncomputable def ec8799_3454_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_31 ec8799_3454_1_140 ec8799_3454_1_136

@[reducible] noncomputable def ec8799_3454_1_222 :
    Nat :=
  Nat.add ec8799_3454_1_103 ec8799_3454_1_186

@[reducible] noncomputable def ec8799_3454_1_223 :
    Nat :=
  ec8799_3454_1_217 (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_224 :
    Nat :=
  ec8799_3454_1_218 (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_225 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_10

@[reducible] noncomputable def ec8799_3454_1_226 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3454_1_223

@[reducible] noncomputable def ec8799_3454_1_227 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_10

@[reducible] noncomputable def ec8799_3454_1_228 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_31

@[reducible] noncomputable def ec8799_3454_1_229 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_31

@[reducible] noncomputable def ec8799_3454_1_230 :
    Nat :=
  ec8799_3454_1_11 ec8799_3454_1_226

@[reducible] noncomputable def ec8799_3454_1_232 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3454_1_182 C (ec8799_3454_1_135 p)

@[reducible] noncomputable def ec8799_3454_1_233 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_50

@[reducible] noncomputable def ec8799_3454_1_234 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_50

@[reducible] noncomputable def ec8799_3454_1_235 :
    Nat :=
  Nat.mul (nat_lit 594) ec8799_3454_1_229

@[reducible] noncomputable def ec8799_3454_1_236 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_83

@[reducible] noncomputable def ec8799_3454_1_237 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_83

@[reducible] noncomputable def ec8799_3454_1_238 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_96

@[reducible] noncomputable def ec8799_3454_1_239 :
    Nat :=
  Nat.mul (nat_lit 100) ec8799_3454_1_236

@[reducible] noncomputable def ec8799_3454_1_240 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_96

@[reducible] noncomputable def ec8799_3454_1_241 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_111

@[reducible] noncomputable def ec8799_3454_1_242 :
    Nat :=
  Nat.add (nat_lit 0) ec8799_3454_1_240

@[reducible] noncomputable def ec8799_3454_1_243 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_111

@[reducible] noncomputable def ec8799_3454_1_244 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_118

@[reducible] noncomputable def ec8799_3454_1_245 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_118

@[reducible] noncomputable def ec8799_3454_1_246 :
    Nat :=
  ec8799_3454_1_7 ec8799_3454_1_242

@[reducible] noncomputable def ec8799_3454_1_247 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_125

@[reducible] noncomputable def ec8799_3454_1_248 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_125

@[reducible] noncomputable def ec8799_3454_1_250 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_3454_1_248

@[reducible] noncomputable def ec8799_3454_1_251 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_130

@[reducible] noncomputable def ec8799_3454_1_252 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_130

@[reducible] noncomputable def ec8799_3454_1_253 :
    Nat :=
  Nat.mul (nat_lit 6) ec8799_3454_1_252

@[reducible] noncomputable def ec8799_3454_1_254 :
    Nat :=
  Nat.mul (nat_lit 256) ec8799_3454_1_251

@[reducible] noncomputable def ec8799_3454_1_255 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_138

@[reducible] noncomputable def ec8799_3454_1_256 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_138

@[reducible] noncomputable def ec8799_3454_1_257 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_147

@[reducible] noncomputable def ec8799_3454_1_258 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_147

@[reducible] noncomputable def ec8799_3454_1_259 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_156

@[reducible] noncomputable def ec8799_3454_1_260 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_156

@[reducible] noncomputable def ec8799_3454_1_261 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_160

@[reducible] noncomputable def ec8799_3454_1_262 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_160

@[reducible] noncomputable def ec8799_3454_1_263 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_164

@[reducible] noncomputable def ec8799_3454_1_264 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_164

@[reducible] noncomputable def ec8799_3454_1_265 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_171

@[reducible] noncomputable def ec8799_3454_1_266 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_171

@[reducible] noncomputable def ec8799_3454_1_267 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_179

@[reducible] noncomputable def ec8799_3454_1_268 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_179

@[reducible] noncomputable def ec8799_3454_1_269 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_181

@[reducible] noncomputable def ec8799_3454_1_270 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_181

@[reducible] noncomputable def ec8799_3454_1_272 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_185

@[reducible] noncomputable def ec8799_3454_1_273 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_185

@[reducible] noncomputable def ec8799_3454_1_274 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_192

@[reducible] noncomputable def ec8799_3454_1_275 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_192

@[reducible] noncomputable def ec8799_3454_1_276 :
    Nat :=
  Nat.mul (nat_lit 500) ec8799_3454_1_275

@[reducible] noncomputable def ec8799_3454_1_277 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_195

@[reducible] noncomputable def ec8799_3454_1_278 :
    Nat :=
  Nat.mul (nat_lit 3) ec8799_3454_1_274

@[reducible] noncomputable def ec8799_3454_1_279 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_195

@[reducible] noncomputable def ec8799_3454_1_281 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_207

@[reducible] noncomputable def ec8799_3454_1_282 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_207

@[reducible] noncomputable def ec8799_3454_1_283 :
    Nat :=
  ec8799_3454_1_217 ec8799_3454_1_210

@[reducible] noncomputable def ec8799_3454_1_284 :
    Nat :=
  ec8799_3454_1_218 ec8799_3454_1_210

@[reducible] noncomputable def ec8799_3454_1_285 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_50) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_50 (ec8799_3454_1_209 p C) ec8799_3454_1_219

@[reducible] noncomputable def ec8799_3454_1_286 :
    Nat :=
  Nat.add ec8799_3454_1_224 ec8799_3454_1_228

@[reducible] noncomputable def ec8799_3454_1_288 :
    Nat :=
  ec8799_3454_1_11 ec8799_3454_1_286

@[reducible] noncomputable def ec8799_3454_1_289 :
    Nat :=
  Nat.add ec8799_3454_1_239 ec8799_3454_1_234

@[reducible] noncomputable def ec8799_3454_1_291 :
    Nat :=
  ec8799_3454_1_9 ec8799_3454_1_289

@[reducible] noncomputable def ec8799_3454_1_292 :
    Nat :=
  Nat.add ec8799_3454_1_250 ec8799_3454_1_225

@[reducible] noncomputable def ec8799_3454_1_293 :
    Nat :=
  Nat.add ec8799_3454_1_229 ec8799_3454_1_247

@[reducible] noncomputable def ec8799_3454_1_294 :
    Nat :=
  Nat.add ec8799_3454_1_238 ec8799_3454_1_243

@[reducible] noncomputable def ec8799_3454_1_295 :
    Nat :=
  Nat.add ec8799_3454_1_253 ec8799_3454_1_227

@[reducible] noncomputable def ec8799_3454_1_296 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 37629695)) ec8799_3454_1_293

@[reducible] noncomputable def ec8799_3454_1_297 :
    Nat :=
  ec8799_3454_1_0 ec8799_3454_1_295

@[reducible] noncomputable def ec8799_3454_1_298 :
    Nat :=
  Nat.add ec8799_3454_1_235 ec8799_3454_1_254

@[reducible] noncomputable def ec8799_3454_1_299 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 146990)) ec8799_3454_1_298

@[reducible] noncomputable def ec8799_3454_1_300 :
    Nat :=
  Nat.add ec8799_3454_1_245 ec8799_3454_1_256

@[reducible] noncomputable def ec8799_3454_1_302 :
    Nat :=
  ec8799_3454_1_9 ec8799_3454_1_300

@[reducible] noncomputable def ec8799_3454_1_303 :
    Nat :=
  Nat.add ec8799_3454_1_233 ec8799_3454_1_270

@[reducible] noncomputable def ec8799_3454_1_304 :
    Nat :=
  ec8799_3454_1_9 ec8799_3454_1_303

@[reducible] noncomputable def ec8799_3454_1_305 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_83) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_83 (ec8799_3454_1_166 p C) (ec8799_3454_1_285 p C)

@[reducible] noncomputable def ec8799_3454_1_306 :
    Nat :=
  Nat.add ec8799_3454_1_267 ec8799_3454_1_244

@[reducible] noncomputable def ec8799_3454_1_307 :
    Nat :=
  Nat.add ec8799_3454_1_257 ec8799_3454_1_261

@[reducible] noncomputable def ec8799_3454_1_308 :
    Nat :=
  ec8799_3454_1_9 ec8799_3454_1_306

@[reducible] noncomputable def ec8799_3454_1_309 :
    Nat :=
  ec8799_3454_1_0 ec8799_3454_1_307

@[reducible] noncomputable def ec8799_3454_1_310 :
    Nat :=
  Nat.add ec8799_3454_1_260 ec8799_3454_1_264

@[reducible] noncomputable def ec8799_3454_1_311 :
    Nat :=
  Nat.add ec8799_3454_1_279 ec8799_3454_1_241

@[reducible] noncomputable def ec8799_3454_1_312 :
    Nat :=
  ec8799_3454_1_7 ec8799_3454_1_311

@[reducible] noncomputable def ec8799_3454_1_314 :
    Nat :=
  Nat.add ec8799_3454_1_230 ec8799_3454_1_288

@[reducible] noncomputable def ec8799_3454_1_315 :
    Nat :=
  Nat.add ec8799_3454_1_262 ec8799_3454_1_274

@[reducible] noncomputable def ec8799_3454_1_316 :
    Nat :=
  Nat.add ec8799_3454_1_284 ec8799_3454_1_258

@[reducible] noncomputable def ec8799_3454_1_317 :
    Nat :=
  Nat.add ec8799_3454_1_269 ec8799_3454_1_268

@[reducible] noncomputable def ec8799_3454_1_318 :
    Nat :=
  Nat.add ec8799_3454_1_273 ec8799_3454_1_265

@[reducible] noncomputable def ec8799_3454_1_319 :
    Nat :=
  ec8799_3454_1_0 ec8799_3454_1_315

@[reducible] noncomputable def ec8799_3454_1_320 :
    Nat :=
  Nat.add ec8799_3454_1_263 ec8799_3454_1_277

@[reducible] noncomputable def ec8799_3454_1_321 :
    Nat :=
  ec8799_3454_1_6 ec8799_3454_1_318

@[reducible] noncomputable def ec8799_3454_1_322 :
    Nat :=
  ec8799_3454_1_0 ec8799_3454_1_316

@[reducible] noncomputable def ec8799_3454_1_323 :
    Nat :=
  ec8799_3454_1_9 ec8799_3454_1_317

@[reducible] noncomputable def ec8799_3454_1_324 :
    Nat :=
  Nat.add ec8799_3454_1_266 ec8799_3454_1_277

@[reducible] noncomputable def ec8799_3454_1_325 :
    Nat :=
  ec8799_3454_1_9 ec8799_3454_1_320

@[reducible] noncomputable def ec8799_3454_1_326 :
    Nat :=
  ec8799_3454_1_6 ec8799_3454_1_324

@[reducible] noncomputable def ec8799_3454_1_327 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_96) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_96 (ec8799_3454_1_128 p C) (ec8799_3454_1_305 p C)

@[reducible] noncomputable def ec8799_3454_1_328 :
    Nat :=
  Nat.add ec8799_3454_1_276 ec8799_3454_1_272

@[reducible] noncomputable def ec8799_3454_1_329 :
    Nat :=
  ec8799_3454_1_6 ec8799_3454_1_328

@[reducible] noncomputable def ec8799_3454_1_330 :
    Nat :=
  Nat.add ec8799_3454_1_294 ec8799_3454_1_237

@[reducible] noncomputable def ec8799_3454_1_331 :
    Nat :=
  Nat.add ec8799_3454_1_281 ec8799_3454_1_278

@[reducible] noncomputable def ec8799_3454_1_332 :
    Nat :=
  Nat.add ec8799_3454_1_277 ec8799_3454_1_282

@[reducible] noncomputable def ec8799_3454_1_333 :
    Nat :=
  ec8799_3454_1_7 ec8799_3454_1_330

@[reducible] noncomputable def ec8799_3454_1_334 :
    Nat :=
  ec8799_3454_1_9 ec8799_3454_1_331

@[reducible] noncomputable def ec8799_3454_1_335 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_111) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_111 (ec8799_3454_1_141 p) (ec8799_3454_1_327 p C)

@[reducible] noncomputable def ec8799_3454_1_336 :
    Nat :=
  Nat.add ec8799_3454_1_308 ec8799_3454_1_246

@[reducible] noncomputable def ec8799_3454_1_337 :
    Nat :=
  Nat.add ec8799_3454_1_292 ec8799_3454_1_283

@[reducible] noncomputable def ec8799_3454_1_338 :
    Nat :=
  ec8799_3454_1_0 ec8799_3454_1_337

@[reducible] noncomputable def ec8799_3454_1_339 :
    Nat :=
  Nat.add ec8799_3454_1_255 ec8799_3454_1_310

@[reducible] noncomputable def ec8799_3454_1_340 :
    Nat :=
  ec8799_3454_1_9 ec8799_3454_1_339

@[reducible] noncomputable def ec8799_3454_1_341 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_118) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_118 (ec8799_3454_1_112 X Bit K E ec_h2 ec_h3 Q p n L k) (ec8799_3454_1_335 p C)

@[reducible] noncomputable def ec8799_3454_1_342 :
    Nat :=
  Nat.add ec8799_3454_1_259 ec8799_3454_1_332

@[reducible] noncomputable def ec8799_3454_1_343 :
    Nat :=
  ec8799_3454_1_9 ec8799_3454_1_342

@[reducible] noncomputable def ec8799_3454_1_344 :
    Nat :=
  Nat.add ec8799_3454_1_304 ec8799_3454_1_291

@[reducible] noncomputable def ec8799_3454_1_345 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_125) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_125 ec8799_3454_1_18 (ec8799_3454_1_341 X Bit K E ec_h2 ec_h3 Q p C n L k)

@[reducible] noncomputable def ec8799_3454_1_346 :
    Nat :=
  Nat.add ec8799_3454_1_312 ec8799_3454_1_296

@[reducible] noncomputable def ec8799_3454_1_347 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_130) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_130 ec8799_3454_1_19 (ec8799_3454_1_345 X Bit K E ec_h2 ec_h3 Q p C n L k)

@[reducible] noncomputable def ec8799_3454_1_348 :
    Nat :=
  Nat.add ec8799_3454_1_309 ec8799_3454_1_319

@[reducible] noncomputable def ec8799_3454_1_349 :
    Nat :=
  Nat.add ec8799_3454_1_325 ec8799_3454_1_314

@[reducible] noncomputable def ec8799_3454_1_350 :
    Nat :=
  Nat.add ec8799_3454_1_323 ec8799_3454_1_329

@[reducible] noncomputable def ec8799_3454_1_351 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_138) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_138 (ec8799_3454_1_213 p u) (ec8799_3454_1_347 X Bit K E ec_h2 ec_h3 Q p C n L k)

@[reducible] noncomputable def ec8799_3454_1_352 :
    Nat :=
  Nat.add ec8799_3454_1_322 ec8799_3454_1_338

@[reducible] noncomputable def ec8799_3454_1_353 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_147) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_147 ec8799_3454_1_88 (ec8799_3454_1_351 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_354 :
    Nat :=
  Nat.add ec8799_3454_1_326 ec8799_3454_1_340

@[reducible] noncomputable def ec8799_3454_1_355 :
    Nat :=
  Nat.add ec8799_3454_1_297 ec8799_3454_1_348

@[reducible] noncomputable def ec8799_3454_1_356 :
    Nat :=
  Nat.add ec8799_3454_1_334 ec8799_3454_1_344

@[reducible] noncomputable def ec8799_3454_1_357 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_156) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_156 (ec8799_3454_1_184 p) (ec8799_3454_1_353 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_358 :
    Nat :=
  Nat.add ec8799_3454_1_333 ec8799_3454_1_346

@[reducible] noncomputable def ec8799_3454_1_359 :
    Nat :=
  Nat.add ec8799_3454_1_343 ec8799_3454_1_336

@[reducible] noncomputable def ec8799_3454_1_360 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_160) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_160 (ec8799_3454_1_49 p) (ec8799_3454_1_357 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_361 :
    Nat :=
  Nat.add ec8799_3454_1_299 ec8799_3454_1_352

@[reducible] noncomputable def ec8799_3454_1_362 :
    Nat :=
  Nat.add ec8799_3454_1_321 ec8799_3454_1_350

@[reducible] noncomputable def ec8799_3454_1_363 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_164) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_164 (ec8799_3454_1_34 u) (ec8799_3454_1_360 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_364 :
    Nat :=
  Nat.add ec8799_3454_1_302 ec8799_3454_1_354

@[reducible] noncomputable def ec8799_3454_1_365 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_171) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_171 (ec8799_3454_1_150 p) (ec8799_3454_1_363 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_366 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_179) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_179 (ec8799_3454_1_208 p C) (ec8799_3454_1_365 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_367 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_181) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_181 (ec8799_3454_1_201 p C) (ec8799_3454_1_366 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_368 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_185) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_185 (ec8799_3454_1_151 p) (ec8799_3454_1_367 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_369 :
    Nat :=
  Nat.add ec8799_3454_1_349 ec8799_3454_1_362

@[reducible] noncomputable def ec8799_3454_1_370 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_192) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_192 (ec8799_3454_1_51 p) (ec8799_3454_1_368 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_375 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_195) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_195 (ec8799_3454_1_59 p) (ec8799_3454_1_370 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_376 :
    Nat :=
  Nat.add ec8799_3454_1_356 ec8799_3454_1_358

@[reducible] noncomputable def ec8799_3454_1_377 :
    Nat :=
  Nat.add ec8799_3454_1_361 ec8799_3454_1_355

@[reducible] noncomputable def ec8799_3454_1_378 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_207) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_207 (ec8799_3454_1_152 p) (ec8799_3454_1_375 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_379 :
    Nat :=
  Nat.add ec8799_3454_1_364 ec8799_3454_1_359

@[reducible] noncomputable def ec8799_3454_1_381 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1426319472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1426319472) ec8799_3454_1_210) :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1426319472) ec8799_3454_1_210 ec8799_3454_1_14 (ec8799_3454_1_378 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_384 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → Nat → Nat → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C u n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1426319472) ec8799_3454_1_214 (ec8799_3454_1_381 X Bit K E ec_h2 ec_h3 Q p C u n L k)

@[reducible] noncomputable def ec8799_3454_1_399 :
    Nat :=
  Nat.add ec8799_3454_1_369 ec8799_3454_1_376

@[reducible] noncomputable def ec8799_3454_1_400 :
    Nat :=
  Nat.add ec8799_3454_1_377 ec8799_3454_1_379

@[reducible] noncomputable def ec8799_3454_1_587 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (u : Nat) ↦ ec8799_3454_1_211 p u

@[reducible] noncomputable def ec8799_3454_1_588 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (C : Nat) ↦ ec8799_3454_1_199 p C

@[reducible] noncomputable def ec8799_3454_1_589 :
    (X Bit K E : Type) → (ec_h2 : Field K) → (ec_h3 : @NumberField K ec_h2) → (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) → (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) → (n : Nat) → (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) → OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → Real :=
  fun (X Bit K E : Type) (ec_h2 : Field K) (ec_h3 : @NumberField K ec_h2) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h2 ec_h3) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params) (n : Nat) (L : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p → @OAI.NumberTheory.ExtendedRiemannHypothesis.Low K ec_h2 ec_h3 Q E) (k : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Idx X n Bit p) ↦ ec8799_3454_1_94 X Bit K E ec_h2 ec_h3 Q p n L k

/-! ### Pad tensor -/

variable {K : Type} [Field K] [NumberField K]

/-! ### Width-cost estimates -/

variable {p : Params} {Q : DigitPrime K}

@[reducible] noncomputable def ec8799_5671_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164926744170400) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_25 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164926744170400) ec8799_5671_1_24

@[reducible] noncomputable def ec8799_5671_1_41 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) ec8799_5671_1_6 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) ec8799_5671_1_6) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) ec8799_5671_1_6

@[reducible] noncomputable def ec8799_5671_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec8799_5671_1_1

@[reducible] noncomputable def ec8799_5671_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) ec8799_5671_1_6

@[reducible] noncomputable def ec8799_5671_1_45 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.c K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec8799_5671_1_48 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime.C K ec_h0 ec_h1 Q

@[reducible] noncomputable def ec8799_5671_1_52 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec8799_5671_1_1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec8799_5671_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec8799_5671_1_1

@[reducible] noncomputable def ec8799_5671_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) ec8799_5671_1_23

@[reducible] noncomputable def ec8799_5671_1_75 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec8799_5671_1_43 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec8799_5671_1_43) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec8799_5671_1_43

@[reducible] noncomputable def ec8799_5671_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) ec8799_5671_1_44

@[reducible] noncomputable def ec8799_5671_1_80 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_45 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec8799_5671_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec8799_5671_1_43

@[reducible] noncomputable def ec8799_5671_1_83 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec8799_5671_1_48 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec8799_5671_1_91 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec8799_5671_1_45 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec8799_5671_1_92 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) ec8799_5671_1_44 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) ec8799_5671_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) ec8799_5671_1_44

@[reducible] noncomputable def ec8799_5671_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) ec8799_5671_1_58

@[reducible] noncomputable def ec8799_5671_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164926744170400) ec8799_5671_1_33

@[reducible] noncomputable def ec8799_5671_1_114 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5671_1_83 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec8799_5671_1_127 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) ec8799_5671_1_76 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) ec8799_5671_1_76) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) ec8799_5671_1_76

@[reducible] noncomputable def ec8799_5671_1_133 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1356236) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1356236) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1356236) (nat_lit 1) ec8799_5671_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1356236))

@[reducible] noncomputable def ec8799_5671_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec8799_5671_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec8799_5671_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) ec8799_5671_1_76

@[reducible] noncomputable def ec8799_5671_1_147 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec8799_5671_1_82 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec8799_5671_1_82

@[reducible] noncomputable def ec8799_5671_1_153 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) ec8799_5671_1_99

@[reducible] noncomputable def ec8799_5671_1_156 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) (nat_lit 1)) :=
  ec8799_5671_1_25 ec8799_5671_1_29 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1338572))

@[reducible] noncomputable def ec8799_5671_1_170 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 350680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 350680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 350680) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 350680))

@[reducible] noncomputable def ec8799_5671_1_175 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec8799_5671_1_177 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec8799_5671_1_180 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec8799_5671_1_182 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 109951162781600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 109951162781600) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 109951162781600))

@[reducible] noncomputable def ec8799_5671_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) ec8799_5671_1_144

@[reducible] noncomputable def ec8799_5671_1_192 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) ec8799_5671_1_153

@[reducible] noncomputable def ec8799_5671_1_193 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → Real :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_5671_1_45 K ec_h0 ec_h1 Q) (ec8799_5671_1_48 K ec_h0 ec_h1 Q)

@[reducible] noncomputable def ec8799_5671_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec8799_5671_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 164926744170400) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 164926744170400) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 164926744170400) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 164926744170400))

@[reducible] noncomputable def ec8799_5671_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec8799_5671_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec8799_5671_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) (nat_lit 1) ec8799_5671_1_72 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31224))

@[reducible] noncomputable def ec8799_5671_1_212 :
    (K : Type) → (ec_h0 : Field K) → (ec_h1 : @NumberField K ec_h0) → @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) (nat_lit 1)) :=
  fun (K : Type) (ec_h0 : Field K) (ec_h1 : @NumberField K ec_h0) (Q : @OAI.NumberTheory.ExtendedRiemannHypothesis.DigitPrime K ec_h0 ec_h1) ↦ ec8799_5671_1_25 (ec8799_5671_1_80 K ec_h0 ec_h1 Q) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1338572))

@[reducible] noncomputable def ec8799_5671_1_221 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) ec8799_5671_1_192

@[reducible] noncomputable def ec8799_5671_1_224 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) ec8799_5671_1_191

@[reducible] noncomputable def ec8799_5671_1_253 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) ec8799_5671_1_221

@[reducible] noncomputable def ec8799_5671_1_279 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) ec8799_5671_1_253

@[reducible] noncomputable def ec8799_5671_1_294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) ec8799_5671_1_224 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1338572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1338572) ec8799_5671_1_224) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1338572) ec8799_5671_1_224 ec8799_5671_1_31

@[reducible] noncomputable def ec8799_5671_1_300 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 109951162781200) ec8799_5671_1_279

@[reducible] noncomputable def ec8799_5671_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec8799_5671_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec8799_5671_1_11 ec8799_5671_1_72 ec8799_5671_1_143

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Locate
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Pair.instCoeFunForallPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instFintypeBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.instInhabitedBin _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instFunLikePLPlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instNontrivial _root_.OAI.NumberTheory.Transcendence.Arith.instCharZeroClosureAt _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.ZHat.instCharZero _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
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

theorem ec95076_2748_1_255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.add ec95076_2748_1_117 ec95076_2748_1_102) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_254 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_2748_1_84 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_2748_1_74)

theorem ec95076_2748_1_262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_2748_1_157) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_208 q p ec95076_2748_1_157 Bool.false (nat_lit 63) (ec95076_2748_1_255 q p)

theorem ec95076_2748_1_290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.add ec95076_2748_1_114 ec95076_2748_1_155) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_282 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_2748_1_103 q p) (ec95076_2748_1_66 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.left ec95076_2748_1_54 (ec95076_2748_1_66 q p) Bool.false (nat_lit 2) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 2))) (@Eq.refl Bool Bool.true)).1 ((ec95076_2748_1_63 q p).2.1 ((ec95076_2748_1_47 q p).1 (ec95076_2748_1_212 q p))))

theorem ec95076_2748_1_291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_2748_1_168) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_208 q p ec95076_2748_1_168 Bool.false (nat_lit 63) (ec95076_2748_1_290 q p)

theorem ec95076_2748_1_299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.add ec95076_2748_1_150 ec95076_2748_1_110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_295 q p ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_2748_1_111 q p) (ec95076_2748_1_67 q p) Bool.false (nat_lit 1) (nat_lit 2) (ec95076_2748_1_131 q p) (@Eq.refl Bool Bool.true)).1 (ec95076_2748_1_213 q p))

theorem ec95076_2748_1_301 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.mul (Nat.succ (nat_lit 63)) ec95076_2748_1_164) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_208 q p ec95076_2748_1_164 Bool.false (nat_lit 63) (ec95076_2748_1_299 q p)

theorem ec95076_2748_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) ec95076_2748_1_169 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.add ec95076_2748_1_166 ec95076_2748_1_169) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_207 q p ec95076_2748_1_166 ec95076_2748_1_169 Bool.false Bool.false (ec95076_2748_1_301 q p)

theorem ec95076_2748_1_308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.add ec95076_2748_1_151 ec95076_2748_1_159) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_285 q p (ec95076_2748_1_262 q p)

theorem ec95076_2748_1_313 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.add ec95076_2748_1_166 ec95076_2748_1_169) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_303 q p (ec95076_2748_1_291 q p)

theorem ec95076_2748_1_317 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.add ec95076_2748_1_175 ec95076_2748_1_178) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_310 q p (ec95076_2748_1_308 q p)

theorem ec95076_2748_1_318 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.add ec95076_2748_1_172 ec95076_2748_1_184) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_312 q p (ec95076_2748_1_313 q p)

theorem ec95076_2748_1_319 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_2748_1_196 q p) (Nat.add ec95076_2748_1_191 ec95076_2748_1_190) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_2748_1_316 q p (ec95076_2748_1_318 q p)

theorem ec95076_2748_1_330 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_2748_1_103 q p) (ec95076_2748_1_108 q p)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_2748_1_103 q p) (ec95076_2748_1_108 q p))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 11152) ec95076_2748_1_75 (ec95076_2748_1_193 q p) (Nat.add ec95076_2748_1_209 ec95076_2748_1_210) (ec95076_2748_1_327 q p ec95076_2748_1_209 ec95076_2748_1_210 Bool.true Bool.false (ec95076_2748_1_327 q p ec95076_2748_1_183 ec95076_2748_1_186 Bool.true Bool.false (ec95076_2748_1_327 q p ec95076_2748_1_165 ec95076_2748_1_170 Bool.true Bool.false (ec95076_2748_1_327 q p ec95076_2748_1_158 ec95076_2748_1_92 Bool.true Bool.true (ec95076_2748_1_208 q p ec95076_2748_1_156 Bool.true (nat_lit 63) (ec95076_2748_1_257 q p (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_2748_1_328 q p) (ec95076_2748_1_323 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_2748_1_323 q p) (ec95076_2748_1_108 q p) h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 12) ec95076_2748_1_13 (ec95076_2748_1_137 q p) (Nat.add ec95076_2748_1_41 ec95076_2748_1_52) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_2748_1_328 q p) (nat_lit 0) (ec95076_2748_1_23 (nat_lit 1)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_2748_1_326 q p)) (ec95076_2748_1_324 q p (nat_lit 1) (ec95076_2748_1_328 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_2748_1_329 q p)) (nat_lit 1) (@Eq.refl Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_2748_1_326 q p) ec95076_2748_1_41 ec95076_2748_1_52 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_2748_1_326 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_2748_1_322 q p) (nat_lit 0) ec95076_2748_1_34 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_2748_1_326 q p)) (ec95076_2748_1_325 q p ec95076_2748_1_1 (ec95076_2748_1_322 q p) (ec95076_2748_1_320 q p) (ec95076_2748_1_321 q p)) (ec95076_2748_1_213 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_2748_1_326 q p) (ec95076_2748_1_322 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_2748_1_328 q p)) ec95076_2748_1_37 ec95076_2748_1_32 (ec95076_2748_1_324 q p ec95076_2748_1_1 (ec95076_2748_1_322 q p) (ec95076_2748_1_320 q p) (ec95076_2748_1_321 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_2748_1_326 q p) (ec95076_2748_1_328 q p) ec95076_2748_1_30 (nat_lit 2) (ec95076_2748_1_325 q p (nat_lit 1) (ec95076_2748_1_328 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec95076_2748_1_329 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec95076_2748_1_328 q p) (ec95076_2748_1_322 q p) Bool.false (nat_lit 1) (nat_lit 1) (ec95076_2748_1_131 q p)))))))) (ec95076_2748_1_263 q p)) (ec95076_2748_1_314 q p)) (ec95076_2748_1_317 q p)) (ec95076_2748_1_319 q p)) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem in_band (h : l.dev i P < 2 * (p.B ^ 3)⁻¹) :
    P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) := by
  have hd : |P 0 / i - l.t0| < p.eta / 2 :=
    h.trans_le (by 
                     exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_2748_1_103 q p) (ec95076_2748_1_108 q p)) (ec95076_2748_1_330 q p)))
  obtain ⟨lo, hi⟩ := abs_lt.mp hd
  exact ⟨by linarith [l.t0_mem.1], by linarith [l.t0_mem.2]⟩

theorem ec95076_3317_1_297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.mul (Nat.succ (nat_lit 831)) ec95076_3317_1_193) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_261 q p ec95076_3317_1_193 Bool.false (nat_lit 831) (ec95076_3317_1_262 q p ec95076_3317_1_12 ec95076_3317_1_133 ec95076_3317_1_113 ec95076_3317_1_169 (ec95076_3317_1_253 q p ec95076_3317_1_17 ec95076_3317_1_12 ec95076_3317_1_130 (ec95076_3317_1_292 q p)) (ec95076_3317_1_257 q p ec95076_3317_1_95 ec95076_3317_1_133 (ec95076_3317_1_249 q p) (ec95076_3317_1_254 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_3317_1_124 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_3317_1_105))

theorem ec95076_3317_1_303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_232 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_196 ec95076_3317_1_232) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_196 ec95076_3317_1_232 Bool.false Bool.false (ec95076_3317_1_297 q p)

theorem ec95076_3317_1_346 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_196 ec95076_3317_1_232) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_303 q p (ec95076_3317_1_342 q p)

theorem ec95076_3317_1_347 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) ec95076_3317_1_266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_3317_1_256 q p) (Nat.add ec95076_3317_1_239 ec95076_3317_1_266) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_3317_1_260 q p ec95076_3317_1_239 ec95076_3317_1_266 Bool.false Bool.false (ec95076_3317_1_346 q p)

theorem ec95076_3317_1_363 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance)))) → Not (@LE.le Real Real.instLE (ec95076_3317_1_79 q p) (ec95076_3317_1_179 q p l i P)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) (@HDiv.hDiv Real Real Real (@instHDiv Real (@DivInvMonoid.toDiv Real Real.instDivInvMonoid)) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3))))) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (by infer_instance))))) (h_1 : Not (@LE.le Real Real.instLE (ec95076_3317_1_79 q p) (ec95076_3317_1_179 q p l i P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 131152) ec95076_3317_1_98 (ec95076_3317_1_251 q p) (Nat.add ec95076_3317_1_268 ec95076_3317_1_270) (ec95076_3317_1_349 q p (ec95076_3317_1_347 q p (ec95076_3317_1_340 q p (ec95076_3317_1_318 q p (ec95076_3317_1_261 q p ec95076_3317_1_213 Bool.false (nat_lit 63) (ec95076_3317_1_329 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareLe Bool.true Bool.false Bool.false (nat_lit 0) (nat_lit 1) (ec95076_3317_1_350 q p) (ec95076_3317_1_351 q p) (ec95076_3317_1_284 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 32) ec95076_3317_1_43 (ec95076_3317_1_238 q p l i P) (Nat.add ec95076_3317_1_190 ec95076_3317_1_194) (ec95076_3317_1_350 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_3317_1_351 q p)) (ec95076_3317_1_52 ec95076_3317_1_1) (Nat.mul (nat_lit 2) ec95076_3317_1_71) (ec95076_3317_1_357 q p l i P ec95076_3317_1_1 (ec95076_3317_1_350 q p) (ec95076_3317_1_132 q p l i P) (ec95076_3317_1_280 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_3317_1_361 q p l i P) (ec95076_3317_1_351 q p) ec95076_3317_1_71 (nat_lit 2) (ec95076_3317_1_360 q p l i P ec95076_3317_1_31 (ec95076_3317_1_351 q p) (ec95076_3317_1_355 q p l i P) (ec95076_3317_1_352 q p l i P))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (ec95076_3317_1_359 q p l i P ec95076_3317_1_190 ec95076_3317_1_194 Bool.true Bool.false (ec95076_3317_1_359 q p l i P ec95076_3317_1_137 ec95076_3317_1_143 Bool.true Bool.false (ec95076_3317_1_358 q p l i P ec95076_3317_1_131 Bool.true (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_3317_1_361 q p l i P) (ec95076_3317_1_353 q p l i P) (ec95076_3317_1_351 q p) ec95076_3317_1_69 ec95076_3317_1_75 (ec95076_3317_1_360 q p l i P ec95076_3317_1_16 (ec95076_3317_1_353 q p l i P) (ec95076_3317_1_356 q p l i P) (ec95076_3317_1_354 q p l i P)) (ec95076_3317_1_357 q p l i P ec95076_3317_1_31 (ec95076_3317_1_351 q p) (ec95076_3317_1_355 q p l i P) (ec95076_3317_1_352 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_3317_1_351 q p) (ec95076_3317_1_353 q p l i P) h_1))) (ec95076_3317_1_358 q p l i P ec95076_3317_1_136 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_3317_1_361 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_3317_1_362 q p l i P)) (ec95076_3317_1_353 q p l i P) ec95076_3317_1_83 ec95076_3317_1_65 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_3317_1_361 q p l i P) (ec95076_3317_1_362 q p l i P) ec95076_3317_1_83 (ec95076_3317_1_357 q p l i P ec95076_3317_1_37 (ec95076_3317_1_362 q p l i P) (ec95076_3317_1_235 q p l i P) (ec95076_3317_1_243 q p l i P))) (ec95076_3317_1_357 q p l i P ec95076_3317_1_16 (ec95076_3317_1_353 q p l i P) (ec95076_3317_1_356 q p l i P) (ec95076_3317_1_354 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.neg_rule (ec95076_3317_1_362 q p l i P))))) (ec95076_3317_1_339 q p l i P h)))))))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem strip_penalty (h : P ∈ l.strip i) : p.B ^ 4 ≤ -l.penalty i P := by
  unfold penalty
  change l.dev i P ≤ _ at h
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec95076_3317_1_79 q p) (ec95076_3317_1_179 q p l i P)) (ec95076_3317_1_363 q p l i P h))

@[reducible] noncomputable def ec95076_5935_1_306 :
    Nat :=
  Nat.mul (nat_lit 2) ec95076_5935_1_238

@[reducible] noncomputable def ec95076_5935_1_403 :
    Nat :=
  Nat.add ec95076_5935_1_306 ec95076_5935_1_183

@[reducible] noncomputable def ec95076_5935_1_421 :
    Nat :=
  Nat.add ec95076_5935_1_286 ec95076_5935_1_245

@[reducible] noncomputable def ec95076_5935_1_510 :
    Nat :=
  Nat.add ec95076_5935_1_191 ec95076_5935_1_421

@[reducible] noncomputable def ec95076_5935_1_539 :
    Nat :=
  ec95076_5935_1_29 ec95076_5935_1_510

theorem ec95076_5935_1_866 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec95076_5935_1_523) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_5935_1_523 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_5935_1_463

theorem ec95076_5935_1_1516 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_5935_1_890 (Nat.add ec95076_5935_1_465 ec95076_5935_1_436) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_5935_1_890 ec95076_5935_1_465 ec95076_5935_1_436 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_5935_1_890 ec95076_5935_1_158 ec95076_5935_1_82 ec95076_5935_1_288 ec95076_5935_1_318 (ec95076_5935_1_902 ec95076_5935_1_96 ec95076_5935_1_227 (nat_lit 425) (ec95076_5935_1_888 ec95076_5935_1_0 ec95076_5935_1_96 ec95076_5935_1_592 ec95076_5935_1_1210)) (ec95076_5935_1_901 ec95076_5935_1_45 ec95076_5935_1_293 (nat_lit 32) (ec95076_5935_1_892 ec95076_5935_1_66 ec95076_5935_1_45 ec95076_5935_1_721 ec95076_5935_1_889)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec95076_5935_1_204 ec95076_5935_1_601 (Nat.add ec95076_5935_1_475 ec95076_5935_1_964) ec95076_5935_1_158 ec95076_5935_1_82 (Nat.mul (nat_lit 425) ec95076_5935_1_270) (Nat.mul (nat_lit 32) ec95076_5935_1_284) (ec95076_5935_1_752 ec95076_5935_1_96 ec95076_5935_1_270 (nat_lit 425) (ec95076_5935_1_730 (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec95076_5935_1_1263)) (ec95076_5935_1_748 ec95076_5935_1_45 ec95076_5935_1_284 (nat_lit 32) (ec95076_5935_1_736 ec95076_5935_1_10 ec95076_5935_1_45 ec95076_5935_1_222 ec95076_5935_1_1231)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_5935_1_746 ec95076_5935_1_475 ec95076_5935_1_964 Bool.false Bool.false (ec95076_5935_1_749 ec95076_5935_1_447 Bool.false (nat_lit 127) (ec95076_5935_1_747 ec95076_5935_1_96 ec95076_5935_1_48 ec95076_5935_1_241 ec95076_5935_1_336 ec95076_5935_1_1287 (ec95076_5935_1_730 ec95076_5935_1_75 ec95076_5935_1_48 ec95076_5935_1_373 ec95076_5935_1_1138) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec95076_5935_1_96 ec95076_5935_1_376 ec95076_5935_1_48 ec95076_5935_1_795 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_5935_1_48 ec95076_5935_1_376 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec95076_5935_1_746 ec95076_5935_1_501 ec95076_5935_1_693 Bool.false Bool.false (ec95076_5935_1_747 ec95076_5935_1_139 ec95076_5935_1_86 ec95076_5935_1_289 ec95076_5935_1_362 (ec95076_5935_1_748 ec95076_5935_1_96 ec95076_5935_1_241 (nat_lit 297) ec95076_5935_1_1287) (ec95076_5935_1_752 ec95076_5935_1_44 ec95076_5935_1_350 (nat_lit 32) (ec95076_5935_1_730 ec95076_5935_1_102 ec95076_5935_1_44 ec95076_5935_1_483 ec95076_5935_1_734)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec95076_5935_1_104 ec95076_5935_1_484 (Nat.add ec95076_5935_1_474 ec95076_5935_1_477) ec95076_5935_1_139 ec95076_5935_1_86 (Nat.mul (nat_lit 297) ec95076_5935_1_187) (Nat.mul (nat_lit 32) ec95076_5935_1_264) (ec95076_5935_1_571 ec95076_5935_1_96 ec95076_5935_1_187 (nat_lit 297) (ec95076_5935_1_556 (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_5935_1_1166)) (ec95076_5935_1_570 ec95076_5935_1_44 ec95076_5935_1_264 (nat_lit 32) (ec95076_5935_1_558 ec95076_5935_1_5 ec95076_5935_1_44 ec95076_5935_1_244 ec95076_5935_1_1025)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_5935_1_552 ec95076_5935_1_474 ec95076_5935_1_477 Bool.false Bool.false (ec95076_5935_1_567 ec95076_5935_1_450 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_5935_1_552 ec95076_5935_1_139 ec95076_5935_1_97 ec95076_5935_1_261 ec95076_5935_1_321 (ec95076_5935_1_570 ec95076_5935_1_96 ec95076_5935_1_165 (nat_lit 297) (ec95076_5935_1_558 (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_5935_1_1166)) (ec95076_5935_1_571 ec95076_5935_1_46 ec95076_5935_1_310 (nat_lit 128) (ec95076_5935_1_556 ec95076_5935_1_63 ec95076_5935_1_46 ec95076_5935_1_371 ec95076_5935_1_555)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec95076_5935_1_110 ec95076_5935_1_642 (Nat.add ec95076_5935_1_415 ec95076_5935_1_470) ec95076_5935_1_139 ec95076_5935_1_97 (Nat.mul (nat_lit 297) ec95076_5935_1_181) (Nat.mul (nat_lit 128) ec95076_5935_1_291) (ec95076_5935_1_770 ec95076_5935_1_96 ec95076_5935_1_181 (nat_lit 297) (ec95076_5935_1_767 (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_5935_1_1240)) (ec95076_5935_1_772 ec95076_5935_1_46 ec95076_5935_1_291 (nat_lit 128) (ec95076_5935_1_763 ec95076_5935_1_70 ec95076_5935_1_46 ec95076_5935_1_528 ec95076_5935_1_761)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_5935_1_759 ec95076_5935_1_415 ec95076_5935_1_470 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_5935_1_759 ec95076_5935_1_384 Bool.false (nat_lit 593) (ec95076_5935_1_769 ec95076_5935_1_96 ec95076_5935_1_376 ec95076_5935_1_199 ec95076_5935_1_228 (ec95076_5935_1_763 (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_5935_1_1240) (ec95076_5935_1_767 ec95076_5935_1_33 ec95076_5935_1_376 ec95076_5935_1_263 ec95076_5935_1_1153) ec95076_5935_1_795)) (ec95076_5935_1_769 ec95076_5935_1_405 ec95076_5935_1_98 ec95076_5935_1_311 ec95076_5935_1_334 (ec95076_5935_1_772 ec95076_5935_1_376 ec95076_5935_1_242 (nat_lit 594) (ec95076_5935_1_763 ec95076_5935_1_33 ec95076_5935_1_376 ec95076_5935_1_263 ec95076_5935_1_1153)) (ec95076_5935_1_770 ec95076_5935_1_46 ec95076_5935_1_281 (nat_lit 256) (ec95076_5935_1_767 ec95076_5935_1_70 ec95076_5935_1_46 ec95076_5935_1_528 ec95076_5935_1_761)) ec95076_5935_1_277))))) (ec95076_5935_1_567 ec95076_5935_1_451 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_5935_1_552 ec95076_5935_1_85 ec95076_5935_1_44 ec95076_5935_1_324 ec95076_5935_1_269 (ec95076_5935_1_570 ec95076_5935_1_46 ec95076_5935_1_301 (nat_lit 4) (ec95076_5935_1_558 ec95076_5935_1_63 ec95076_5935_1_46 ec95076_5935_1_371 ec95076_5935_1_555)) (ec95076_5935_1_556 ec95076_5935_1_5 ec95076_5935_1_44 ec95076_5935_1_244 ec95076_5935_1_1025) ec95076_5935_1_151))))) (ec95076_5935_1_749 ec95076_5935_1_648 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_5935_1_738 ec95076_5935_1_260 ec95076_5935_1_45 ec95076_5935_1_511 ec95076_5935_1_283 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec95076_5935_1_738 ec95076_5935_1_101 ec95076_5935_1_44 ec95076_5935_1_354 ec95076_5935_1_352 (ec95076_5935_1_748 ec95076_5935_1_48 ec95076_5935_1_330 (nat_lit 4) (ec95076_5935_1_736 ec95076_5935_1_75 ec95076_5935_1_48 ec95076_5935_1_373 ec95076_5935_1_1138)) (ec95076_5935_1_736 ec95076_5935_1_102 ec95076_5935_1_44 ec95076_5935_1_483 ec95076_5935_1_734)) (ec95076_5935_1_730 ec95076_5935_1_10 ec95076_5935_1_45 ec95076_5935_1_222 ec95076_5935_1_1231) ec95076_5935_1_274)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_5935_1_890 ec95076_5935_1_404 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_5935_1_890 ec95076_5935_1_45 ec95076_5935_1_537 ec95076_5935_1_282 ec95076_5935_1_190 (ec95076_5935_1_888 ec95076_5935_1_66 ec95076_5935_1_45 ec95076_5935_1_721 ec95076_5935_1_889) (ec95076_5935_1_892 (nat_lit 1) ec95076_5935_1_537 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_5935_1_1276) ec95076_5935_1_866))

theorem ec95076_5935_1_1541 :
    @LE.le Real Real.instLE ec95076_5935_1_158 ec95076_5935_1_553 :=
  ec95076_5935_1_180 ec95076_5935_1_832 (Nat.add ec95076_5935_1_465 ec95076_5935_1_436) ec95076_5935_1_158 ec95076_5935_1_553 (Nat.mul (nat_lit 425) ec95076_5935_1_254) (Nat.mul (nat_lit 32) ec95076_5935_1_177) (ec95076_5935_1_901 ec95076_5935_1_96 ec95076_5935_1_254 (nat_lit 425) (ec95076_5935_1_892 ec95076_5935_1_0 ec95076_5935_1_96 ec95076_5935_1_592 ec95076_5935_1_1210)) (ec95076_5935_1_902 ec95076_5935_1_537 ec95076_5935_1_177 (nat_lit 32) (ec95076_5935_1_888 (nat_lit 1) ec95076_5935_1_537 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_5935_1_1276)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec95076_5935_1_1516

theorem ec95076_5935_1_1566 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_893 q p) (Nat.add ec95076_5935_1_221 ec95076_5935_1_308) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_909 q p ec95076_5935_1_158 ec95076_5935_1_553 ec95076_5935_1_221 ec95076_5935_1_308 (ec95076_5935_1_906 q p ec95076_5935_1_96 ec95076_5935_1_177 (nat_lit 425) (ec95076_5935_1_900 q p (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_5935_1_1277 q p))) (ec95076_5935_1_908 q p ec95076_5935_1_537 ec95076_5935_1_254 (nat_lit 32) (ec95076_5935_1_899 q p ec95076_5935_1_0 ec95076_5935_1_537 ec95076_5935_1_251 (ec95076_5935_1_1212 q p))) ec95076_5935_1_1541

theorem ec95076_5935_1_1567 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_893 q p) ec95076_5935_1_452 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_893 q p) (Nat.add ec95076_5935_1_422 ec95076_5935_1_452) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_5935_1_893 q p) ec95076_5935_1_422 ec95076_5935_1_452 Bool.false Bool.false (ec95076_5935_1_1566 q p)

theorem ec95076_5935_1_1620 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_893 q p) (Nat.add ec95076_5935_1_422 ec95076_5935_1_452) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_1567 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_5935_1_893 q p) ec95076_5935_1_430 Bool.false (nat_lit 31) (ec95076_5935_1_909 q p ec95076_5935_1_537 (ec95076_5935_1_74 q p) ec95076_5935_1_227 ec95076_5935_1_293 (ec95076_5935_1_900 q p ec95076_5935_1_0 ec95076_5935_1_537 ec95076_5935_1_251 (ec95076_5935_1_1212 q p)) (ec95076_5935_1_899 q p ec95076_5935_1_66 (ec95076_5935_1_74 q p) ec95076_5935_1_719 (ec95076_5935_1_896 q p)) (ec95076_5935_1_1468 q p)))

theorem ec95076_5935_1_1643 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_5935_1_158 (ec95076_5935_1_109 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_180 (ec95076_5935_1_841 q p) (Nat.add ec95076_5935_1_422 ec95076_5935_1_452) ec95076_5935_1_158 (ec95076_5935_1_109 q p) (Nat.mul (nat_lit 425) ec95076_5935_1_190) (Nat.mul (nat_lit 32) ec95076_5935_1_282) (ec95076_5935_1_908 q p ec95076_5935_1_96 ec95076_5935_1_190 (nat_lit 425) (ec95076_5935_1_899 q p (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_5935_1_1277 q p))) (ec95076_5935_1_906 q p (ec95076_5935_1_74 q p) ec95076_5935_1_282 (nat_lit 32) (ec95076_5935_1_900 q p ec95076_5935_1_66 (ec95076_5935_1_74 q p) ec95076_5935_1_719 (ec95076_5935_1_896 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_5935_1_1620 q p)

theorem ec95076_5935_1_1650 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_790 q p) (Nat.add ec95076_5935_1_267 ec95076_5935_1_278) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_5935_1_790 q p) ec95076_5935_1_158 (ec95076_5935_1_109 q p) ec95076_5935_1_267 ec95076_5935_1_278 (ec95076_5935_1_797 q p ec95076_5935_1_96 ec95076_5935_1_164 (nat_lit 425) (ec95076_5935_1_786 q p (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_5935_1_1235 q p))) (ec95076_5935_1_796 q p (ec95076_5935_1_74 q p) ec95076_5935_1_268 (nat_lit 32) (ec95076_5935_1_785 q p ec95076_5935_1_2 (ec95076_5935_1_74 q p) ec95076_5935_1_230 (ec95076_5935_1_1164 q p))) (ec95076_5935_1_1643 q p)

theorem ec95076_5935_1_1656 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_790 q p) (Nat.mul (Nat.succ (nat_lit 39)) ec95076_5935_1_427) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_794 q p ec95076_5935_1_427 Bool.false (nat_lit 39) (ec95076_5935_1_1650 q p)

theorem ec95076_5935_1_1659 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_790 q p) ec95076_5935_1_471 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_790 q p) (Nat.add ec95076_5935_1_458 ec95076_5935_1_471) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_5935_1_790 q p) ec95076_5935_1_458 ec95076_5935_1_471 Bool.false Bool.false (ec95076_5935_1_1656 q p)

theorem ec95076_5935_1_1675 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_790 q p) (Nat.add ec95076_5935_1_458 ec95076_5935_1_471) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_1659 q p (ec95076_5935_1_794 q p ec95076_5935_1_437 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_5935_1_790 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec95076_5935_1_74 q p)) (ec95076_5935_1_390 q p) ec95076_5935_1_304 ec95076_5935_1_292 (ec95076_5935_1_797 q p (ec95076_5935_1_74 q p) ec95076_5935_1_226 (nat_lit 40) (ec95076_5935_1_786 q p ec95076_5935_1_2 (ec95076_5935_1_74 q p) ec95076_5935_1_230 (ec95076_5935_1_1164 q p))) (ec95076_5935_1_785 q p ec95076_5935_1_52 (ec95076_5935_1_390 q p) (ec95076_5935_1_379 q p) (ec95076_5935_1_781 q p)) (ec95076_5935_1_76 q p ec95076_5935_1_77 (@Eq.refl Bool Bool.true)).2.2.1))

theorem ec95076_5935_1_1702 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_5935_1_160 (ec95076_5935_1_416 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73248) ec95076_5935_1_119 (ec95076_5935_1_664 q p) (Nat.add ec95076_5935_1_458 ec95076_5935_1_471) ec95076_5935_1_160 (ec95076_5935_1_416 q p) (Nat.mul (nat_lit 2125) ec95076_5935_1_167) (Nat.mul (nat_lit 4) ec95076_5935_1_280) (ec95076_5935_1_796 q p ec95076_5935_1_96 ec95076_5935_1_167 (nat_lit 2125) (ec95076_5935_1_785 q p (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_5935_1_1235 q p))) (ec95076_5935_1_797 q p (ec95076_5935_1_390 q p) ec95076_5935_1_280 (nat_lit 4) (ec95076_5935_1_786 q p ec95076_5935_1_52 (ec95076_5935_1_390 q p) (ec95076_5935_1_379 q p) (ec95076_5935_1_781 q p))) (nat_lit 7) (@Eq.refl Bool Bool.true) Bool.false (ec95076_5935_1_1675 q p)

theorem ec95076_5935_1_1713 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.add ec95076_5935_1_698 ec95076_5935_1_608) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1711 q p l i P ec95076_5935_1_866

theorem ec95076_5935_1_1730 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_923 q p) (Nat.add ec95076_5935_1_225 ec95076_5935_1_322) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_5935_1_923 q p) ec95076_5935_1_160 (ec95076_5935_1_416 q p) ec95076_5935_1_225 ec95076_5935_1_322 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_5935_1_923 q p) ec95076_5935_1_96 ec95076_5935_1_203 (nat_lit 2125) (ec95076_5935_1_925 q p (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_5935_1_1278 q p))) (ec95076_5935_1_931 q p (ec95076_5935_1_390 q p) ec95076_5935_1_302 (nat_lit 4) (ec95076_5935_1_928 q p ec95076_5935_1_60 (ec95076_5935_1_390 q p) (ec95076_5935_1_565 q p) (ec95076_5935_1_921 q p))) (ec95076_5935_1_1702 q p)

theorem ec95076_5935_1_1731 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_923 q p) ec95076_5935_1_456 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_923 q p) (Nat.add ec95076_5935_1_438 ec95076_5935_1_456) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_5935_1_923 q p) ec95076_5935_1_438 ec95076_5935_1_456 Bool.false Bool.false (ec95076_5935_1_1730 q p)

theorem ec95076_5935_1_1735 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.mul (Nat.succ (nat_lit 1215)) ec95076_5935_1_998) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1338 q p l i P ec95076_5935_1_998 Bool.false (nat_lit 1215) (ec95076_5935_1_1713 q p l i P)

theorem ec95076_5935_1_1750 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_923 q p) (Nat.add ec95076_5935_1_438 ec95076_5935_1_456) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_1731 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_5935_1_923 q p) ec95076_5935_1_420 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_5935_1_923 q p) (ec95076_5935_1_432 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_5935_1_390 q p)) ec95076_5935_1_250 ec95076_5935_1_290 (ec95076_5935_1_925 q p ec95076_5935_1_4 (ec95076_5935_1_432 q p) ec95076_5935_1_247 (ec95076_5935_1_1218 q p)) (ec95076_5935_1_925 q p ec95076_5935_1_60 (ec95076_5935_1_390 q p) (ec95076_5935_1_565 q p) (ec95076_5935_1_921 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_5935_1_372 q p)).1))

theorem ec95076_5935_1_1758 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) ec95076_5935_1_1178 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.add ec95076_5935_1_1010 ec95076_5935_1_1178) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1341 q p l i P ec95076_5935_1_1010 ec95076_5935_1_1178 Bool.false Bool.false (ec95076_5935_1_1735 q p l i P)

theorem ec95076_5935_1_1778 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_5935_1_440 q p) ec95076_5935_1_185 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8532) ec95076_5935_1_111 (ec95076_5935_1_867 q p) (Nat.add ec95076_5935_1_438 ec95076_5935_1_456) (ec95076_5935_1_440 q p) ec95076_5935_1_185 (Nat.mul (nat_lit 4) ec95076_5935_1_223) ec95076_5935_1_258 (ec95076_5935_1_931 q p (ec95076_5935_1_432 q p) ec95076_5935_1_223 (nat_lit 4) (ec95076_5935_1_928 q p ec95076_5935_1_4 (ec95076_5935_1_432 q p) ec95076_5935_1_247 (ec95076_5935_1_1218 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_5935_1_923 q p) ec95076_5935_1_160 ec95076_5935_1_258 (ec95076_5935_1_931 q p ec95076_5935_1_96 ec95076_5935_1_207 (nat_lit 2125) (ec95076_5935_1_928 q p (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_5935_1_1278 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_5935_1_1750 q p)

theorem ec95076_5935_1_1804 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_986 q p) (Nat.add ec95076_5935_1_368 ec95076_5935_1_279) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_995 q p (ec95076_5935_1_440 q p) ec95076_5935_1_185 ec95076_5935_1_368 ec95076_5935_1_279 (ec95076_5935_1_992 q p (ec95076_5935_1_432 q p) ec95076_5935_1_344 (nat_lit 4) (ec95076_5935_1_983 q p ec95076_5935_1_124 (ec95076_5935_1_432 q p) ec95076_5935_1_694 (ec95076_5935_1_987 q p))) (ec95076_5935_1_992 q p ec95076_5935_1_96 ec95076_5935_1_255 (nat_lit 2125) (ec95076_5935_1_983 q p (nat_lit 1) ec95076_5935_1_96 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556)) (ec95076_5935_1_1319 q p))) (ec95076_5935_1_1778 q p)

theorem ec95076_5935_1_1817 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_986 q p) ec95076_5935_1_476 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_986 q p) (Nat.add ec95076_5935_1_496 ec95076_5935_1_476) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_993 q p ec95076_5935_1_496 ec95076_5935_1_476 Bool.false Bool.false (ec95076_5935_1_1804 q p)

theorem ec95076_5935_1_1844 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_986 q p) (Nat.add ec95076_5935_1_496 ec95076_5935_1_476) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_1817 q p (ec95076_5935_1_994 q p ec95076_5935_1_442 Bool.false (nat_lit 255) (ec95076_5935_1_995 q p ec95076_5935_1_376 ec95076_5935_1_96 ec95076_5935_1_317 ec95076_5935_1_259 (ec95076_5935_1_983 q p ec95076_5935_1_53 ec95076_5935_1_376 ec95076_5935_1_418 (ec95076_5935_1_1253 q p)) (ec95076_5935_1_1358 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec95076_5935_1_376 ec95076_5935_1_96 ec95076_5935_1_493)))

theorem ec95076_5935_1_1855 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_986 q p) ec95076_5935_1_509 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_986 q p) (Nat.add ec95076_5935_1_821 ec95076_5935_1_509) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_993 q p ec95076_5935_1_821 ec95076_5935_1_509 Bool.false Bool.true (ec95076_5935_1_1844 q p)

theorem ec95076_5935_1_1890 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_986 q p) (Nat.add ec95076_5935_1_821 ec95076_5935_1_509) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_5935_1_1855 q p (ec95076_5935_1_993 q p ec95076_5935_1_356 ec95076_5935_1_338 Bool.false Bool.true (ec95076_5935_1_994 q p ec95076_5935_1_331 Bool.false (nat_lit 3) (ec95076_5935_1_995 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_5935_1_163 (nat_lit 0) ec95076_5935_1_298 (ec95076_5935_1_996 q p) (ec95076_5935_1_991 q p ec95076_5935_1_39 ec95076_5935_1_163 ec95076_5935_1_229 (ec95076_5935_1_1299 q p)) ec95076_5935_1_275)) (ec95076_5935_1_994 q p ec95076_5935_1_287 Bool.true (nat_lit 1868) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_5935_1_986 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_5935_1_96 (nat_lit 0) ec95076_5935_1_259 (ec95076_5935_1_996 q p) (ec95076_5935_1_1358 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

theorem ec95076_5935_1_1910 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_560 ec95076_5935_1_885) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1908 q p l i P (ec95076_5935_1_396 q p)

theorem ec95076_5935_1_1920 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_5935_1_656 q p) ec95076_5935_1_163 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9556) ec95076_5935_1_201 (ec95076_5935_1_966 q p) (Nat.add ec95076_5935_1_821 ec95076_5935_1_509) (ec95076_5935_1_656 q p) ec95076_5935_1_163 (Nat.add ec95076_5935_1_346 ec95076_5935_1_341) (ec95076_5935_1_217 ec95076_5935_1_39) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_5935_1_986 q p) (ec95076_5935_1_432 q p) ec95076_5935_1_408 ec95076_5935_1_346 ec95076_5935_1_341 (ec95076_5935_1_991 q p ec95076_5935_1_124 (ec95076_5935_1_432 q p) ec95076_5935_1_694 (ec95076_5935_1_987 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_5935_1_986 q p) ec95076_5935_1_376 ec95076_5935_1_319 (nat_lit 64) (ec95076_5935_1_991 q p ec95076_5935_1_53 ec95076_5935_1_376 ec95076_5935_1_418 (ec95076_5935_1_1253 q p)))) (ec95076_5935_1_983 q p ec95076_5935_1_39 ec95076_5935_1_163 ec95076_5935_1_229 (ec95076_5935_1_1299 q p)) (nat_lit 3) (@Eq.refl Bool Bool.true) (ec95076_5935_1_1890 q p)

theorem ec95076_5935_1_1923 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_5935_1_96 (ec95076_5935_1_431 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_5935_1_96 (ec95076_5935_1_431 q p)) ec95076_5935_1_163 (ec95076_5935_1_656 q p) (ec95076_5935_1_68 (nat_lit 64) ec95076_5935_1_96 (ec95076_5935_1_409 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec95076_5935_1_1920 q p)

theorem ec95076_5935_1_1924 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 604462909807314587353087)) ec95076_5935_1_1046) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1046 Bool.false (nat_lit 604462909807314587353087) (ec95076_5935_1_1910 q p l i P)

theorem ec95076_5935_1_1925 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_5935_1_431 q p) ec95076_5935_1_96 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec95076_5935_1_96 (ec95076_5935_1_431 q p) (ec95076_5935_1_1923 q p)

theorem ec95076_5935_1_1929 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.add ec95076_5935_1_805 ec95076_5935_1_737) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1927 q p l i P ec95076_5935_1_866

theorem ec95076_5935_1_1930 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_800 ec95076_5935_1_742) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1928 q p l i P ec95076_5935_1_866

theorem ec95076_5935_1_1939 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1057 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1059 ec95076_5935_1_1057) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1059 ec95076_5935_1_1057 Bool.false Bool.false (ec95076_5935_1_1924 q p l i P)

theorem ec95076_5935_1_1940 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.mul (Nat.succ (nat_lit 20551738933448695970004991)) ec95076_5935_1_1055) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1413 q p l i P ec95076_5935_1_1055 Bool.false (nat_lit 20551738933448695970004991) (ec95076_5935_1_1929 q p l i P)

theorem ec95076_5935_1_1941 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 10275869466724347985002495)) ec95076_5935_1_1056) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1056 Bool.false (nat_lit 10275869466724347985002495) (ec95076_5935_1_1930 q p l i P)

theorem ec95076_5935_1_1960 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1123 ec95076_5935_1_704) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1911 q p l i P (ec95076_5935_1_1480 q p)

theorem ec95076_5935_1_1964 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_630 ec95076_5935_1_856) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1963 q p l i P ec95076_5935_1_277

theorem ec95076_5935_1_1976 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 604462909807314587353087)) ec95076_5935_1_1198) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1198 Bool.false (nat_lit 604462909807314587353087) (ec95076_5935_1_1960 q p l i P)

theorem ec95076_5935_1_1984 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 160560460417567937265663)) ec95076_5935_1_1052) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1052 Bool.false (nat_lit 160560460417567937265663) (ec95076_5935_1_1964 q p l i P)

theorem ec95076_5935_1_2013 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1094 ec95076_5935_1_803) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2012 q p l i P ec95076_5935_1_274

theorem ec95076_5935_1_2023 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 10275869466724347985002495)) ec95076_5935_1_1193) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1193 Bool.false (nat_lit 10275869466724347985002495) (ec95076_5935_1_2013 q p l i P)

theorem ec95076_5935_1_2039 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1036 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1197 ec95076_5935_1_1036) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1197 ec95076_5935_1_1036 Bool.false Bool.false (ec95076_5935_1_2023 q p l i P)

theorem ec95076_5935_1_2046 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_858 ec95076_5935_1_754) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2045 q p l i P ec95076_5935_1_866

theorem ec95076_5935_1_2051 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1154 ec95076_5935_1_874) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2029 q p l i P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_5935_1_657 q p) (ec95076_5935_1_401 q p) Bool.false (nat_lit 2) (nat_lit 1) (ec95076_5935_1_643 q p) (@Eq.refl Bool Bool.true)).1 (ec95076_5935_1_1470 q p))

theorem ec95076_5935_1_2057 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.mul (Nat.succ (nat_lit 1919)) ec95076_5935_1_1082) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1397 q p l i P ec95076_5935_1_1082 Bool.false (nat_lit 1919) (ec95076_5935_1_2046 q p l i P)

theorem ec95076_5935_1_2059 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec95076_5935_1_1226) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1226 Bool.false (nat_lit 1208925819614629174706175) (ec95076_5935_1_2051 q p l i P)

theorem ec95076_5935_1_2061 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_637 ec95076_5935_1_954) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2060 q p l i P (ec95076_5935_1_396 q p)

theorem ec95076_5935_1_2068 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_878 ec95076_5935_1_820) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2066 q p l i P ec95076_5935_1_866

theorem ec95076_5935_1_2069 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.add ec95076_5935_1_1010 ec95076_5935_1_1178) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1758 q p l i P (ec95076_5935_1_1710 q p l i P)

theorem ec95076_5935_1_2071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec95076_5935_1_1096) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1096 Bool.false (nat_lit 1208925819614629174706175) (ec95076_5935_1_2061 q p l i P)

theorem ec95076_5935_1_2072 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1095 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1230 ec95076_5935_1_1095) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1230 ec95076_5935_1_1095 Bool.false Bool.false (ec95076_5935_1_2059 q p l i P)

theorem ec95076_5935_1_2078 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) ec95076_5935_1_1227 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.add ec95076_5935_1_1256 ec95076_5935_1_1227) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1341 q p l i P ec95076_5935_1_1256 ec95076_5935_1_1227 Bool.false Bool.false (ec95076_5935_1_2069 q p l i P)

theorem ec95076_5935_1_2079 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 20551738933448695970004991)) ec95076_5935_1_1110) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1110 Bool.false (nat_lit 20551738933448695970004991) (ec95076_5935_1_2068 q p l i P)

theorem ec95076_5935_1_2080 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1108 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1107 ec95076_5935_1_1108) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1107 ec95076_5935_1_1108 Bool.false Bool.false (ec95076_5935_1_2071 q p l i P)

theorem ec95076_5935_1_2095 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1145 ec95076_5935_1_886) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2094 q p l i P ec95076_5935_1_274

theorem ec95076_5935_1_2103 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_717 ec95076_5935_1_938) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2102 q p l i P ec95076_5935_1_277

theorem ec95076_5935_1_2105 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 20551738933448695970004991)) ec95076_5935_1_1221) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1221 Bool.false (nat_lit 20551738933448695970004991) (ec95076_5935_1_2095 q p l i P)

theorem ec95076_5935_1_2108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 321120920835135874531327)) ec95076_5935_1_1102) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1102 Bool.false (nat_lit 321120920835135874531327) (ec95076_5935_1_2103 q p l i P)

theorem ec95076_5935_1_2116 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1086 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1225 ec95076_5935_1_1086) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1225 ec95076_5935_1_1086 Bool.false Bool.false (ec95076_5935_1_2105 q p l i P)

theorem ec95076_5935_1_2122 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1049 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1114 ec95076_5935_1_1049) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1114 ec95076_5935_1_1049 Bool.false Bool.false (ec95076_5935_1_2108 q p l i P)

theorem ec95076_5935_1_2128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_559 ec95076_5935_1_619) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2126 q p l i P (ec95076_5935_1_316 q p)

theorem ec95076_5935_1_2134 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 604462909807314587353087)) ec95076_5935_1_968) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_968 Bool.false (nat_lit 604462909807314587353087) (ec95076_5935_1_2128 q p l i P)

theorem ec95076_5935_1_2145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1254 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_977 ec95076_5935_1_1254) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_977 ec95076_5935_1_1254 Bool.false Bool.false (ec95076_5935_1_2134 q p l i P)

theorem ec95076_5935_1_2161 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1115 ec95076_5935_1_1063) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1753 q p l i P (ec95076_5935_1_1984 q p l i P)

theorem ec95076_5935_1_2181 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1078 ec95076_5935_1_815) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2175 q p l i P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.lift Bool.true (ec95076_5935_1_479 q) (ec95076_5935_1_50 q) Bool.false (nat_lit 100) (nat_lit 1) (ec95076_5935_1_464 q) (@Eq.refl Bool Bool.true)).1 (ec95076_5935_1_1458 q p))

theorem ec95076_5935_1_2183 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.mul (Nat.succ (nat_lit 127)) ec95076_5935_1_1191) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1397 q p l i P ec95076_5935_1_1191 Bool.false (nat_lit 127) (ec95076_5935_1_2181 q p l i P)

theorem ec95076_5935_1_2186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.add ec95076_5935_1_879 ec95076_5935_1_545) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1948 q p l i P (ec95076_5935_1_1925 q p)

theorem ec95076_5935_1_2187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_887 ec95076_5935_1_546) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1949 q p l i P (ec95076_5935_1_1925 q p)

theorem ec95076_5935_1_2190 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) ec95076_5935_1_1219 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1194 ec95076_5935_1_1219) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1394 q p l i P ec95076_5935_1_1194 ec95076_5935_1_1219 Bool.false Bool.false (ec95076_5935_1_2183 q p l i P)

theorem ec95076_5935_1_2192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) ec95076_5935_1_603 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.add ec95076_5935_1_1039 ec95076_5935_1_603) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1411 q p l i P ec95076_5935_1_1039 ec95076_5935_1_603 Bool.true Bool.true (ec95076_5935_1_2186 q p l i P)

theorem ec95076_5935_1_2193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1032 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1041 ec95076_5935_1_1032) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1041 ec95076_5935_1_1032 Bool.true Bool.false (ec95076_5935_1_2187 q p l i P)

theorem ec95076_5935_1_2199 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1059 ec95076_5935_1_1057) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1939 q p l i P (ec95076_5935_1_1955 q p l i P)

theorem ec95076_5935_1_2202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1286 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1232 ec95076_5935_1_1286) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1232 ec95076_5935_1_1286 Bool.false Bool.false (ec95076_5935_1_2199 q p l i P)

theorem ec95076_5935_1_2215 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1117 ec95076_5935_1_808) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2201 q p l i P (ec95076_5935_1_1490 q p l i P h)

theorem ec95076_5935_1_2217 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_633 ec95076_5935_1_672) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2216 q p l i P (ec95076_5935_1_316 q p)

theorem ec95076_5935_1_2219 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_744 ec95076_5935_1_979) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2205 q p l i P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec95076_5935_1_661 q p)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_5935_1_661 q p) (ec95076_5935_1_1479 q p)))

theorem ec95076_5935_1_2221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.mul (Nat.succ (nat_lit 9223372036854775807)) ec95076_5935_1_1127) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1423 q p l i P ec95076_5935_1_1127 Bool.true (nat_lit 9223372036854775807) (ec95076_5935_1_2219 q p l i P)

theorem ec95076_5935_1_2222 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec95076_5935_1_1202) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1202 Bool.false (nat_lit 1208925819614629174706175) (ec95076_5935_1_2215 q p l i P h)

theorem ec95076_5935_1_2223 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 1208925819614629174706175)) ec95076_5935_1_999) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_999 Bool.false (nat_lit 1208925819614629174706175) (ec95076_5935_1_2217 q p l i P)

theorem ec95076_5935_1_2224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.add ec95076_5935_1_1256 ec95076_5935_1_1227) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2078 q p l i P (ec95076_5935_1_1914 q p l i P)

theorem ec95076_5935_1_2227 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1215 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1130 ec95076_5935_1_1215) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1130 ec95076_5935_1_1215 Bool.true Bool.true (ec95076_5935_1_2221 q p l i P)

theorem ec95076_5935_1_2229 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1197 ec95076_5935_1_1036) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2039 q p l i P (ec95076_5935_1_2007 q p l i P)

theorem ec95076_5935_1_2230 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1270 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1008 ec95076_5935_1_1270) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1008 ec95076_5935_1_1270 Bool.false Bool.false (ec95076_5935_1_2223 q p l i P)

theorem ec95076_5935_1_2231 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1266 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1204 ec95076_5935_1_1266) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1204 ec95076_5935_1_1266 Bool.false Bool.false (ec95076_5935_1_2222 q p l i P h)

theorem ec95076_5935_1_2232 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_958 ec95076_5935_1_610) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2086 q p l i P (ec95076_5935_1_1925 q p)

theorem ec95076_5935_1_2235 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1245 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1265 ec95076_5935_1_1245) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1265 ec95076_5935_1_1245 Bool.false Bool.false (ec95076_5935_1_2229 q p l i P)

theorem ec95076_5935_1_2237 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_665 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1093 ec95076_5935_1_665) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1093 ec95076_5935_1_665 Bool.true Bool.true (ec95076_5935_1_2232 q p l i P)

theorem ec95076_5935_1_2239 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1011 ec95076_5935_1_1201) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2093 q p l i P (ec95076_5935_1_1976 q p l i P)

theorem ec95076_5935_1_2240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1290 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1260 ec95076_5935_1_1290) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1260 ec95076_5935_1_1290 Bool.false Bool.true (ec95076_5935_1_2239 q p l i P)

theorem ec95076_5935_1_2242 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.add ec95076_5935_1_976 ec95076_5935_1_1064) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2140 q p l i P (ec95076_5935_1_1940 q p l i P)

theorem ec95076_5935_1_2248 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_872 ec95076_5935_1_1018) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2247 q p l i P (ec95076_5935_1_981 P)

theorem ec95076_5935_1_2249 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1107 ec95076_5935_1_1108) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2080 q p l i P (ec95076_5935_1_2096 q p l i P)

theorem ec95076_5935_1_2251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.mul (Nat.succ (nat_lit 18446744073709551615)) ec95076_5935_1_1177) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1450 q p l i P ec95076_5935_1_1177 Bool.true (nat_lit 18446744073709551615) (ec95076_5935_1_2248 q p l i P)

theorem ec95076_5935_1_2253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1297 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1250 ec95076_5935_1_1297) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1250 ec95076_5935_1_1297 Bool.false Bool.false (ec95076_5935_1_2249 q p l i P)

theorem ec95076_5935_1_2254 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.add ec95076_5935_1_1039 ec95076_5935_1_603) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2192 q p l i P (ec95076_5935_1_1888 q p l i P)

theorem ec95076_5935_1_2255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1285 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1179 ec95076_5935_1_1285) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1179 ec95076_5935_1_1285 Bool.true Bool.false (ec95076_5935_1_2251 q p l i P)

theorem ec95076_5935_1_2257 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) ec95076_5935_1_1203 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.add ec95076_5935_1_1150 ec95076_5935_1_1203) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1411 q p l i P ec95076_5935_1_1150 ec95076_5935_1_1203 Bool.true Bool.true (ec95076_5935_1_2254 q p l i P)

theorem ec95076_5935_1_2258 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1149 ec95076_5935_1_1062) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2188 q p l i P (ec95076_5935_1_1941 q p l i P)

theorem ec95076_5935_1_2260 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1230 ec95076_5935_1_1095) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2072 q p l i P (ec95076_5935_1_2148 q p l i P h)

theorem ec95076_5935_1_2262 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1225 ec95076_5935_1_1086) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2116 q p l i P (ec95076_5935_1_2123 q p l i P)

theorem ec95076_5935_1_2263 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1296 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1282 ec95076_5935_1_1296) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1282 ec95076_5935_1_1296 Bool.false Bool.false (ec95076_5935_1_2262 q p l i P)

theorem ec95076_5935_1_2264 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1006 ec95076_5935_1_1089) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2177 q p l i P (ec95076_5935_1_2057 q p l i P)

theorem ec95076_5935_1_2265 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1194 ec95076_5935_1_1219) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2190 q p l i P (ec95076_5935_1_2033 q p l i P)

theorem ec95076_5935_1_2266 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) ec95076_5935_1_1346 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1228 ec95076_5935_1_1346) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1394 q p l i P ec95076_5935_1_1228 ec95076_5935_1_1346 Bool.false Bool.false (ec95076_5935_1_2264 q p l i P)

theorem ec95076_5935_1_2271 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1114 ec95076_5935_1_1049) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2122 q p l i P (ec95076_5935_1_2189 q p l i P)

theorem ec95076_5935_1_2273 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1041 ec95076_5935_1_1032) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2193 q p l i P (ec95076_5935_1_2143 q p l i P h)

theorem ec95076_5935_1_2274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1093 ec95076_5935_1_665) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2237 q p l i P (ec95076_5935_1_2053 q p l i P)

theorem ec95076_5935_1_2276 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.add ec95076_5935_1_1060 ec95076_5935_1_1208) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1975 q p l i P (ec95076_5935_1_2242 q p l i P)

theorem ec95076_5935_1_2277 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1305 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1181 ec95076_5935_1_1305) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1181 ec95076_5935_1_1305 Bool.true Bool.true (ec95076_5935_1_2274 q p l i P)

theorem ec95076_5935_1_2281 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1265 ec95076_5935_1_1245) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2235 q p l i P (ec95076_5935_1_2161 q p l i P)

theorem ec95076_5935_1_2282 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1175 ec95076_5935_1_1118) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2252 q p l i P (ec95076_5935_1_2079 q p l i P)

theorem ec95076_5935_1_2284 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) ec95076_5935_1_1361 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1328 ec95076_5935_1_1361) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1420 q p l i P ec95076_5935_1_1328 ec95076_5935_1_1361 Bool.false Bool.true (ec95076_5935_1_2281 q p l i P)

theorem ec95076_5935_1_2285 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1157 ec95076_5935_1_1241) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1869 q p l i P (ec95076_5935_1_2271 q p l i P)

theorem ec95076_5935_1_2286 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) i → @LE.le Nat instLENat i (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1088 ec95076_5935_1_1298) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hi : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) i) (hik : @LE.le Nat instLENat i (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) ↦ ec95076_5935_1_2070 q p l i P hi hik (ec95076_5935_1_2265 q p l i P)

theorem ec95076_5935_1_2288 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) i → @LE.le Nat instLENat i (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) ec95076_5935_1_1314 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1322 ec95076_5935_1_1314) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hi : @LE.le Nat instLENat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) i) (hik : @LE.le Nat instLENat i (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.k q p)) ↦ ec95076_5935_1_1394 q p l i P ec95076_5935_1_1322 ec95076_5935_1_1314 Bool.false Bool.true (ec95076_5935_1_2286 q p l i P hi hik)

theorem ec95076_5935_1_2289 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_977 ec95076_5935_1_1254) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2145 q p l i P (ec95076_5935_1_2258 q p l i P)

theorem ec95076_5935_1_2290 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.add ec95076_5935_1_1267 ec95076_5935_1_1315) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2261 q p l i P (ec95076_5935_1_2224 q p l i P)

theorem ec95076_5935_1_2291 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) ec95076_5935_1_1437 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1333 q p l i P) (Nat.add ec95076_5935_1_1379 ec95076_5935_1_1437) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1341 q p l i P ec95076_5935_1_1379 ec95076_5935_1_1437 Bool.true Bool.true (ec95076_5935_1_2290 q p l i P)

theorem ec95076_5935_1_2294 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1179 ec95076_5935_1_1285) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2255 q p l i P (ec95076_5935_1_2260 q p l i P h)

theorem ec95076_5935_1_2295 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1130 ec95076_5935_1_1215) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2227 q p l i P (ec95076_5935_1_2273 q p l i P h)

theorem ec95076_5935_1_2296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1316 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1320 ec95076_5935_1_1316) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1320 ec95076_5935_1_1316 Bool.true Bool.false (ec95076_5935_1_2294 q p l i P h)

theorem ec95076_5935_1_2297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1400 q p l i P) (Nat.add ec95076_5935_1_1258 ec95076_5935_1_1274) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2238 q p l i P (ec95076_5935_1_2276 q p l i P)

theorem ec95076_5935_1_2298 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1008 ec95076_5935_1_1270) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2230 q p l i P (ec95076_5935_1_2282 q p l i P)

theorem ec95076_5935_1_2299 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1232 ec95076_5935_1_1286) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2202 q p l i P (ec95076_5935_1_2289 q p l i P)

theorem ec95076_5935_1_2302 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1228 ec95076_5935_1_1346) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2266 q p l i P (ec95076_5935_1_2275 q p l i P)

theorem ec95076_5935_1_2303 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1282 ec95076_5935_1_1296) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2263 q p l i P (ec95076_5935_1_2285 q p l i P)

theorem ec95076_5935_1_2304 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) ec95076_5935_1_1440 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1374 ec95076_5935_1_1440) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1456 q p l i P ec95076_5935_1_1374 ec95076_5935_1_1440 Bool.false Bool.true (ec95076_5935_1_2303 q p l i P)

theorem ec95076_5935_1_2305 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1260 ec95076_5935_1_1290) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2240 q p l i P (ec95076_5935_1_2295 q p l i P h)

theorem ec95076_5935_1_2306 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1443 q p l i P) (Nat.add ec95076_5935_1_1250 ec95076_5935_1_1297) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2253 q p l i P (ec95076_5935_1_2298 q p l i P)

theorem ec95076_5935_1_2307 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1418 q p l i P) (Nat.add ec95076_5935_1_1328 ec95076_5935_1_1361) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_2284 q p l i P (ec95076_5935_1_2305 q p l i P h)

theorem ec95076_5935_1_2308 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1318 ec95076_5935_1_1378) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_2301 q p l i P (ec95076_5935_1_2302 q p l i P)

theorem ec95076_5935_1_2309 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) ec95076_5935_1_1472 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_5935_1_1385 q p l i P) (Nat.add ec95076_5935_1_1465 ec95076_5935_1_1472) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1394 q p l i P ec95076_5935_1_1465 ec95076_5935_1_1472 Bool.true Bool.true (ec95076_5935_1_2308 q p l i P)

theorem ec95076_5935_1_2311 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P)) (ec95076_5935_1_339 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_5935_1_138 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_5935_1_1259 q p l i P

theorem ec95076_5935_1_2332 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → @LT.lt Real Real.instLT (@OfNat.ofNat Real (nat_lit 0) (@Zero.toOfNat0 Real Real.instZero)) (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec95076_5935_1_374 q p) (ec95076_5935_1_91 q p l i P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) ↦ ec95076_5935_1_1489 q p l i P h

theorem ec95076_5935_1_2335 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P) → Not (@LE.le Real Real.instLE (ec95076_5935_1_905 q p P) (ec95076_5935_1_812 q p l i P)) → @LT.lt Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec95076_5935_1_661 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) (ec95076_5935_1_622 P)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (l : @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent q p (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.psi q p)) (i : Nat) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (h : @LE.le Real Real.instLE (@HMul.hMul Real Real Real (@instHMul Real Real.instMul) (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0))))))) (@Inv.inv Real Real.instInv (@HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p) (@OfNat.ofNat Nat (nat_lit 3) (instOfNatNat (nat_lit 3)))))) (@OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent.dev q p l i P)) (h_1 : Not (@LE.le Real Real.instLE (ec95076_5935_1_905 q p P) (ec95076_5935_1_812 q p l i P))) ↦ ec95076_5935_1_51 (nat_lit 1) (ec95076_5935_1_661 q p) (ec95076_5935_1_622 P) (ec95076_5935_1_1479 q p) (ec95076_5935_1_2196 q p l i P (ec95076_5935_1_2321 q p l i P ec95076_5935_1_1464 ec95076_5935_1_1473 Bool.true Bool.true (ec95076_5935_1_2321 q p l i P ec95076_5935_1_1353 ec95076_5935_1_1364 Bool.true Bool.false (ec95076_5935_1_2277 q p l i P (ec95076_5935_1_2321 q p l i P ec95076_5935_1_1106 ec95076_5935_1_1268 Bool.true Bool.false (ec95076_5935_1_2328 q p l i P ec95076_5935_1_1099 Bool.true (nat_lit 18446744073709551615) (ec95076_5935_1_2097 q p l i P (ec95076_5935_1_2333 q p l i P h_1))) (ec95076_5935_1_2280 q p l i P))) (ec95076_5935_1_2306 q p l i P)) (ec95076_5935_1_2304 q p l i P (ec95076_5935_1_2296 q p l i P h (ec95076_5935_1_2231 q p l i P h (ec95076_5935_1_2220 q p l i P h (ec95076_5935_1_2328 q p l i P ec95076_5935_1_1184 Bool.false (nat_lit 1208925819614629174706175) (ec95076_5935_1_2241 q p l i P (ec95076_5935_1_68 (nat_lit 2) (ec95076_5935_1_2324 q p l i P) (ec95076_5935_1_622 P) (ec95076_5935_1_2332 q p l i P h) (ec95076_5935_1_2091 q p l i P (ec95076_5935_1_2315 q p l i P ec95076_5935_1_1438 ec95076_5935_1_1461 Bool.true Bool.true (ec95076_5935_1_2315 q p l i P ec95076_5935_1_1303 ec95076_5935_1_1348 Bool.true Bool.false (ec95076_5935_1_2315 q p l i P ec95076_5935_1_1162 ec95076_5935_1_1251 Bool.true Bool.false (ec95076_5935_1_2315 q p l i P ec95076_5935_1_1065 ec95076_5935_1_602 Bool.true Bool.true (ec95076_5935_1_1423 q p l i P ec95076_5935_1_1053 Bool.true (nat_lit 18446744073709551615) (ec95076_5935_1_1932 q p l i P (ec95076_5935_1_2333 q p l i P h_1))) (ec95076_5935_1_1889 q p l i P)) (ec95076_5935_1_2256 q p l i P)) (ec95076_5935_1_2299 q p l i P)) (ec95076_5935_1_2307 q p l i P h))))))))))))

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
theorem penalty_far (hi : 1 ≤ i) (hik : i ≤ p.k)
    (h : 2 * (p.B ^ 3)⁻¹ ≤ l.dev i P) :
    |P 0| + p.zeta ≤ l.penalty i P := by
  have hx : |P 0| ≤ i * (l.dev i P + q) := by
    have ht : |l.t0| ≤ q := by
      rw [abs_of_pos (by linarith [l.t0_mem.1, p.eta_pos])]
      linarith [l.t0_mem.2, p.eta_pos]
    rw [dev_eq hi, mul_add, mul_div_cancel₀ _ (by positivity)]
    have := abs_add_le (P 0 - i * l.t0) (i * l.t0)
    rw [sub_add_cancel, abs_mul, Nat.abs_cast] at this
    exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left ht (by positivity)))
  unfold penalty
  exact (@Classical.byContradiction (@LE.le Real Real.instLE (ec95076_5935_1_905 q p P) (ec95076_5935_1_812 q p l i P)) fun (h_1 : Not (@LE.le Real Real.instLE (ec95076_5935_1_905 q p P) (ec95076_5935_1_812 q p l i P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 189104) ec95076_5935_1_497 (ec95076_5935_1_1321 q p l i P) (Nat.add ec95076_5935_1_1379 ec95076_5935_1_1437) (ec95076_5935_1_2291 q p l i P (ec95076_5935_1_2268 q p l i P hi hik h (ec95076_5935_1_2316 q p l i P ec95076_5935_1_1249 ec95076_5935_1_1255 Bool.false Bool.true (ec95076_5935_1_1950 q p l i P hi h (ec95076_5935_1_2323 q p l i P ec95076_5935_1_1005 Bool.false (nat_lit 63) (ec95076_5935_1_1701 q p l i P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec95076_5935_1_622 P) (ec95076_5935_1_457 q p l i P) hx (ec95076_5935_1_604 P) (ec95076_5935_1_1599 q p l i P hi h))))) (ec95076_5935_1_2316 q p l i P ec95076_5935_1_1112 ec95076_5935_1_1125 Bool.true Bool.false (ec95076_5935_1_2323 q p l i P ec95076_5935_1_1101 Bool.true (nat_lit 63) (ec95076_5935_1_2025 q p l i P (ec95076_5935_1_51 (nat_lit 2) (ec95076_5935_1_2324 q p l i P) (ec95076_5935_1_622 P) (ec95076_5935_1_2332 q p l i P h) (ec95076_5935_1_2101 q p l i P (ec95076_5935_1_2310 q p l i P ec95076_5935_1_1435 ec95076_5935_1_1463 Bool.true Bool.true (ec95076_5935_1_2310 q p l i P ec95076_5935_1_1281 ec95076_5935_1_1351 Bool.true Bool.false (ec95076_5935_1_2257 q p l i P (ec95076_5935_1_2310 q p l i P ec95076_5935_1_1043 ec95076_5935_1_969 Bool.true Bool.false (ec95076_5935_1_2330 q p l i P ec95076_5935_1_1033 Bool.true (nat_lit 18446744073709551615) (ec95076_5935_1_1991 q p l i P (ec95076_5935_1_2333 q p l i P h_1))) (ec95076_5935_1_2129 q p l i P))) (ec95076_5935_1_2297 q p l i P)) (ec95076_5935_1_2283 q p l i P (ec95076_5935_1_2272 q p l i P (ec95076_5935_1_2018 q p l i P (ec95076_5935_1_2157 q p l i P h (ec95076_5935_1_2330 q p l i P ec95076_5935_1_1151 Bool.true (nat_lit 1208925819614629174706175) (ec95076_5935_1_2176 q p l i P (ec95076_5935_1_2335 q p l i P h h_1)))))))))))) (ec95076_5935_1_2323 q p l i P ec95076_5935_1_1121 Bool.false (nat_lit 63) (ec95076_5935_1_1981 q p l i P (ec95076_5935_1_2325 q p l i P (ec95076_5935_1_2318 q p l i P) (ec95076_5935_1_2331 q p l i P h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 24) ec95076_5935_1_138 (ec95076_5935_1_598 q p l i P) (Nat.add ec95076_5935_1_539 ec95076_5935_1_403) (ec95076_5935_1_2320 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec95076_5935_1_2318 q p l i P)) ec95076_5935_1_183 (Nat.mul (nat_lit 2) ec95076_5935_1_305) (ec95076_5935_1_2311 q p l i P) (ec95076_5935_1_2322 q p l i P (ec95076_5935_1_2318 q p l i P) ec95076_5935_1_305 (nat_lit 2) (ec95076_5935_1_2327 q p l i P ec95076_5935_1_69 (ec95076_5935_1_2318 q p l i P) (ec95076_5935_1_2314 q p l i P) (ec95076_5935_1_2329 q p l i P))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_5935_1_2313 q p l i P) ec95076_5935_1_539 ec95076_5935_1_403 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_5935_1_2313 q p l i P) ec95076_5935_1_510 Bool.false (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_5935_1_2313 q p l i P) (ec95076_5935_1_2320 q p l i P) (ec95076_5935_1_239 q p l i P) ec95076_5935_1_191 ec95076_5935_1_421 (ec95076_5935_1_2327 q p l i P (nat_lit 1) (ec95076_5935_1_2320 q p l i P) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24)) (ec95076_5935_1_1223 q p l i P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_5935_1_2313 q p l i P) (ec95076_5935_1_2318 q p l i P) (ec95076_5935_1_50 q) ec95076_5935_1_286 ec95076_5935_1_245 (ec95076_5935_1_2317 q p l i P ec95076_5935_1_69 (ec95076_5935_1_2318 q p l i P) (ec95076_5935_1_2314 q p l i P) (ec95076_5935_1_2329 q p l i P)) (ec95076_5935_1_2317 q p l i P ec95076_5935_1_11 (ec95076_5935_1_50 q) (ec95076_5935_1_2312 q p l i P) (ec95076_5935_1_2319 q p l i P))) (ec95076_5935_1_243 q p l i P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_5935_1_2313 q p l i P) (ec95076_5935_1_90 q) (ec95076_5935_1_2320 q p l i P) ec95076_5935_1_306 ec95076_5935_1_183 (ec95076_5935_1_2322 q p l i P (ec95076_5935_1_50 q) ec95076_5935_1_238 (nat_lit 2) (ec95076_5935_1_2327 q p l i P ec95076_5935_1_11 (ec95076_5935_1_50 q) (ec95076_5935_1_2312 q p l i P) (ec95076_5935_1_2319 q p l i P))) (ec95076_5935_1_2311 q p l i P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec95076_5935_1_2320 q p l i P) (ec95076_5935_1_90 q) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec95076_5935_1_2320 q p l i P) (ec95076_5935_1_90 q)) (ec95076_5935_1_370 q p l i P) (ec95076_5935_1_478 q) (ec95076_5935_1_2325 q p l i P (ec95076_5935_1_50 q) (ec95076_5935_1_2331 q p l i P h)) (ec95076_5935_1_2214 q p l i P (ec95076_5935_1_2309 q p l i P (ec95076_5935_1_2293 q p l i P (ec95076_5935_1_2288 q p l i P hi hik (ec95076_5935_1_2180 q p l i P hi h (ec95076_5935_1_1394 q p l i P ec95076_5935_1_1090 ec95076_5935_1_1172 Bool.false Bool.true (ec95076_5935_1_2326 q p l i P ec95076_5935_1_1079 Bool.false (nat_lit 127) (ec95076_5935_1_2052 q p l i P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.weak_le Bool.true (ec95076_5935_1_622 P) (ec95076_5935_1_457 q p l i P) hx (ec95076_5935_1_604 P) (ec95076_5935_1_1599 q p l i P hi h)))) (ec95076_5935_1_2326 q p l i P ec95076_5935_1_1171 Bool.true (nat_lit 127) (ec95076_5935_1_2226 q p l i P (ec95076_5935_1_2335 q p l i P h h_1))))))))))))))))))))) (@Eq.refl Bool Bool.true))

theorem ec95076_7715_1_635 :
    @Eq Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec95076_7715_1_460) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 10000) (nat_lit 1)) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_7715_1_460 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_7715_1_412

@[reducible] noncomputable def ec95076_7715_1_774 :
    Nat :=
  Nat.add ec95076_7715_1_683 ec95076_7715_1_680

@[reducible] noncomputable def ec95076_7715_1_857 :
    Nat :=
  Nat.add ec95076_7715_1_774 ec95076_7715_1_822

@[reducible] noncomputable def ec95076_7715_1_877 :
    Nat :=
  Nat.add ec95076_7715_1_829 ec95076_7715_1_857

theorem ec95076_7715_1_969 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec95076_7715_1_648 (Nat.add ec95076_7715_1_373 ec95076_7715_1_407) (Bool.or Bool.false Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_7715_1_648 ec95076_7715_1_373 ec95076_7715_1_407 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_7715_1_648 ec95076_7715_1_108 ec95076_7715_1_68 ec95076_7715_1_197 ec95076_7715_1_241 (ec95076_7715_1_653 ec95076_7715_1_66 ec95076_7715_1_122 (nat_lit 425) (ec95076_7715_1_649 (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_7715_1_830)) (ec95076_7715_1_655 ec95076_7715_1_32 ec95076_7715_1_188 (nat_lit 32) (ec95076_7715_1_647 ec95076_7715_1_6 ec95076_7715_1_32 ec95076_7715_1_207 ec95076_7715_1_784)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2468) ec95076_7715_1_143 ec95076_7715_1_501 (Nat.add ec95076_7715_1_428 ec95076_7715_1_675) ec95076_7715_1_108 ec95076_7715_1_68 (Nat.mul (nat_lit 425) ec95076_7715_1_165) (Nat.mul (nat_lit 32) ec95076_7715_1_255) (ec95076_7715_1_557 ec95076_7715_1_66 ec95076_7715_1_165 (nat_lit 425) (ec95076_7715_1_548 (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2468)) ec95076_7715_1_833)) (ec95076_7715_1_556 ec95076_7715_1_32 ec95076_7715_1_255 (nat_lit 32) (ec95076_7715_1_551 ec95076_7715_1_15 ec95076_7715_1_32 ec95076_7715_1_211 ec95076_7715_1_810)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_7715_1_559 ec95076_7715_1_428 ec95076_7715_1_675 Bool.false Bool.false (ec95076_7715_1_560 ec95076_7715_1_398 Bool.false (nat_lit 127) (ec95076_7715_1_558 ec95076_7715_1_66 ec95076_7715_1_29 ec95076_7715_1_192 ec95076_7715_1_279 ec95076_7715_1_847 (ec95076_7715_1_548 ec95076_7715_1_41 ec95076_7715_1_29 ec95076_7715_1_336 ec95076_7715_1_744) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec95076_7715_1_66 ec95076_7715_1_344 ec95076_7715_1_29 ec95076_7715_1_610 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec95076_7715_1_29 ec95076_7715_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))))) (ec95076_7715_1_559 ec95076_7715_1_443 ec95076_7715_1_541 Bool.false Bool.false (ec95076_7715_1_558 ec95076_7715_1_115 ec95076_7715_1_65 ec95076_7715_1_264 ec95076_7715_1_320 (ec95076_7715_1_556 ec95076_7715_1_66 ec95076_7715_1_192 (nat_lit 297) ec95076_7715_1_847) (ec95076_7715_1_557 ec95076_7715_1_30 ec95076_7715_1_303 (nat_lit 32) (ec95076_7715_1_548 ec95076_7715_1_90 ec95076_7715_1_30 ec95076_7715_1_434 ec95076_7715_1_553)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 7312) ec95076_7715_1_94 ec95076_7715_1_432 (Nat.add ec95076_7715_1_426 ec95076_7715_1_427) ec95076_7715_1_115 ec95076_7715_1_65 (Nat.mul (nat_lit 297) ec95076_7715_1_149) (Nat.mul (nat_lit 32) ec95076_7715_1_201) (ec95076_7715_1_490 ec95076_7715_1_66 ec95076_7715_1_149 (nat_lit 297) (ec95076_7715_1_479 (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_7715_1_757)) (ec95076_7715_1_494 ec95076_7715_1_30 ec95076_7715_1_201 (nat_lit 32) (ec95076_7715_1_481 ec95076_7715_1_8 ec95076_7715_1_30 ec95076_7715_1_198 ec95076_7715_1_710)) (nat_lit 3) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_7715_1_477 ec95076_7715_1_426 ec95076_7715_1_427 Bool.false Bool.false (ec95076_7715_1_488 ec95076_7715_1_390 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec95076_7715_1_477 ec95076_7715_1_115 ec95076_7715_1_67 ec95076_7715_1_177 ec95076_7715_1_274 (ec95076_7715_1_494 ec95076_7715_1_66 ec95076_7715_1_126 (nat_lit 297) (ec95076_7715_1_481 (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7312)) ec95076_7715_1_757)) (ec95076_7715_1_490 ec95076_7715_1_31 ec95076_7715_1_252 (nat_lit 128) (ec95076_7715_1_479 ec95076_7715_1_35 ec95076_7715_1_31 ec95076_7715_1_331 ec95076_7715_1_480)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 5776) ec95076_7715_1_71 ec95076_7715_1_518 (Nat.add ec95076_7715_1_371 ec95076_7715_1_416) ec95076_7715_1_115 ec95076_7715_1_67 (Nat.mul (nat_lit 297) ec95076_7715_1_132) (Nat.mul (nat_lit 128) ec95076_7715_1_261) (ec95076_7715_1_573 ec95076_7715_1_66 ec95076_7715_1_132 (nat_lit 297) (ec95076_7715_1_561 (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_7715_1_814)) (ec95076_7715_1_576 ec95076_7715_1_31 ec95076_7715_1_261 (nat_lit 128) (ec95076_7715_1_566 ec95076_7715_1_53 ec95076_7715_1_31 ec95076_7715_1_463 ec95076_7715_1_571)) (nat_lit 1) (@Eq.refl Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec95076_7715_1_564 ec95076_7715_1_371 ec95076_7715_1_416 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_7715_1_564 ec95076_7715_1_343 Bool.false (nat_lit 593) (ec95076_7715_1_574 ec95076_7715_1_66 ec95076_7715_1_344 ec95076_7715_1_148 ec95076_7715_1_206 (ec95076_7715_1_566 (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec95076_7715_1_814) (ec95076_7715_1_561 ec95076_7715_1_14 ec95076_7715_1_344 ec95076_7715_1_176 ec95076_7715_1_751) ec95076_7715_1_610)) (ec95076_7715_1_574 ec95076_7715_1_358 ec95076_7715_1_61 ec95076_7715_1_262 ec95076_7715_1_289 (ec95076_7715_1_576 ec95076_7715_1_344 ec95076_7715_1_215 (nat_lit 594) (ec95076_7715_1_566 ec95076_7715_1_14 ec95076_7715_1_344 ec95076_7715_1_176 ec95076_7715_1_751)) (ec95076_7715_1_573 ec95076_7715_1_31 ec95076_7715_1_263 (nat_lit 256) (ec95076_7715_1_561 ec95076_7715_1_53 ec95076_7715_1_31 ec95076_7715_1_463 ec95076_7715_1_571)) ec95076_7715_1_224))))) (ec95076_7715_1_488 ec95076_7715_1_396 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_7715_1_477 ec95076_7715_1_70 ec95076_7715_1_30 ec95076_7715_1_296 ec95076_7715_1_193 (ec95076_7715_1_494 ec95076_7715_1_31 ec95076_7715_1_246 (nat_lit 4) (ec95076_7715_1_481 ec95076_7715_1_35 ec95076_7715_1_31 ec95076_7715_1_331 ec95076_7715_1_480)) (ec95076_7715_1_479 ec95076_7715_1_8 ec95076_7715_1_30 ec95076_7715_1_198 ec95076_7715_1_710) ec95076_7715_1_106))))) (ec95076_7715_1_560 ec95076_7715_1_522 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_7715_1_549 ec95076_7715_1_204 ec95076_7715_1_32 ec95076_7715_1_455 ec95076_7715_1_253 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec95076_7715_1_549 ec95076_7715_1_69 ec95076_7715_1_30 ec95076_7715_1_309 ec95076_7715_1_314 (ec95076_7715_1_556 ec95076_7715_1_29 ec95076_7715_1_270 (nat_lit 4) (ec95076_7715_1_551 ec95076_7715_1_41 ec95076_7715_1_29 ec95076_7715_1_336 ec95076_7715_1_744)) (ec95076_7715_1_551 ec95076_7715_1_90 ec95076_7715_1_30 ec95076_7715_1_434 ec95076_7715_1_553)) (ec95076_7715_1_548 ec95076_7715_1_15 ec95076_7715_1_32 ec95076_7715_1_211 ec95076_7715_1_810) ec95076_7715_1_222)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec95076_7715_1_648 ec95076_7715_1_381 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec95076_7715_1_648 ec95076_7715_1_32 ec95076_7715_1_471 ec95076_7715_1_182 ec95076_7715_1_247 (ec95076_7715_1_649 ec95076_7715_1_6 ec95076_7715_1_32 ec95076_7715_1_207 ec95076_7715_1_784) (ec95076_7715_1_647 ec95076_7715_1_43 ec95076_7715_1_471 ec95076_7715_1_338 ec95076_7715_1_646) ec95076_7715_1_635))

theorem ec95076_7715_1_980 :
    @LE.le Real Real.instLE ec95076_7715_1_108 ec95076_7715_1_482 :=
  ec95076_7715_1_144 ec95076_7715_1_620 (Nat.add ec95076_7715_1_373 ec95076_7715_1_407) ec95076_7715_1_108 ec95076_7715_1_482 ec95076_7715_1_186 (Nat.mul (nat_lit 32) ec95076_7715_1_239) (ec95076_7715_1_655 ec95076_7715_1_66 ec95076_7715_1_150 (nat_lit 425) (ec95076_7715_1_647 (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) ec95076_7715_1_830)) (ec95076_7715_1_653 ec95076_7715_1_471 ec95076_7715_1_239 (nat_lit 32) (ec95076_7715_1_649 ec95076_7715_1_43 ec95076_7715_1_471 ec95076_7715_1_338 ec95076_7715_1_646)) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false ec95076_7715_1_969

theorem ec95076_7715_1_993 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_652 q p) (Nat.add ec95076_7715_1_197 ec95076_7715_1_293) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_658 q p ec95076_7715_1_108 ec95076_7715_1_482 ec95076_7715_1_197 ec95076_7715_1_293 (ec95076_7715_1_657 q p ec95076_7715_1_66 ec95076_7715_1_122 (nat_lit 425) (ec95076_7715_1_651 q p (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_7715_1_832 q p))) (ec95076_7715_1_659 q p ec95076_7715_1_471 ec95076_7715_1_247 (nat_lit 32) (ec95076_7715_1_656 q p ec95076_7715_1_43 ec95076_7715_1_471 (ec95076_7715_1_346 q p) (ec95076_7715_1_654 q p))) ec95076_7715_1_980

theorem ec95076_7715_1_994 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_652 q p) ec95076_7715_1_410 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_652 q p) (Nat.add ec95076_7715_1_394 ec95076_7715_1_410) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_7715_1_652 q p) ec95076_7715_1_394 ec95076_7715_1_410 Bool.false Bool.false (ec95076_7715_1_993 q p)

theorem ec95076_7715_1_1009 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) (ec95076_7715_1_350 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_7715_1_413 ec95076_7715_1_121) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_880 q p P ec95076_7715_1_121 (ec95076_7715_1_350 q p) (ec95076_7715_1_752 q p P) (ec95076_7715_1_996 q p P)

theorem ec95076_7715_1_1011 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_7715_1_350 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_7715_1_413 ec95076_7715_1_121) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_884 q p P ec95076_7715_1_121 (ec95076_7715_1_350 q p) (ec95076_7715_1_752 q p P) (ec95076_7715_1_996 q p P)

theorem ec95076_7715_1_1015 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_7715_1_502 P)) ec95076_7715_1_493 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_7715_1_350 q p) (ec95076_7715_1_502 P))) (Nat.add ec95076_7715_1_475 ec95076_7715_1_493) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_889 q p P (ec95076_7715_1_350 q p) (ec95076_7715_1_502 P) ec95076_7715_1_475 ec95076_7715_1_493 (ec95076_7715_1_1011 q p P)

theorem ec95076_7715_1_1017 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) (ec95076_7715_1_639 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_7715_1_413 ec95076_7715_1_92) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_880 q p P ec95076_7715_1_92 (ec95076_7715_1_639 q p P) ec95076_7715_1_671 (ec95076_7715_1_1010 q p P)

theorem ec95076_7715_1_1019 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_652 q p) (Nat.add ec95076_7715_1_394 ec95076_7715_1_410) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_994 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_7715_1_652 q p) ec95076_7715_1_372 Bool.false (nat_lit 31) (ec95076_7715_1_658 q p ec95076_7715_1_471 (ec95076_7715_1_57 q p) ec95076_7715_1_239 ec95076_7715_1_188 (ec95076_7715_1_651 q p ec95076_7715_1_43 ec95076_7715_1_471 (ec95076_7715_1_346 q p) (ec95076_7715_1_654 q p)) (ec95076_7715_1_656 q p ec95076_7715_1_6 (ec95076_7715_1_57 q p) ec95076_7715_1_207 (ec95076_7715_1_785 q p)) (ec95076_7715_1_936 q p)))

theorem ec95076_7715_1_1032 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_44 ec95076_7715_1_466 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_44 ec95076_7715_1_471 ec95076_7715_1_466 (ec95076_7715_1_1016 q p P)

theorem ec95076_7715_1_1033 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) ec95076_7715_1_471 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_7715_1_413 ec95076_7715_1_44) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_880 q p P ec95076_7715_1_44 ec95076_7715_1_471 ec95076_7715_1_466 (ec95076_7715_1_1016 q p P)

theorem ec95076_7715_1_1037 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_7715_1_108 (ec95076_7715_1_75 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_144 (ec95076_7715_1_623 q p) (Nat.add ec95076_7715_1_394 ec95076_7715_1_410) ec95076_7715_1_108 (ec95076_7715_1_75 q p) ec95076_7715_1_186 (Nat.mul (nat_lit 32) ec95076_7715_1_182) (ec95076_7715_1_659 q p ec95076_7715_1_66 ec95076_7715_1_150 (nat_lit 425) (ec95076_7715_1_656 q p (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1956)) (ec95076_7715_1_832 q p))) (ec95076_7715_1_657 q p (ec95076_7715_1_57 q p) ec95076_7715_1_182 (nat_lit 32) (ec95076_7715_1_651 q p ec95076_7715_1_6 (ec95076_7715_1_57 q p) ec95076_7715_1_207 (ec95076_7715_1_785 q p))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_7715_1_1019 q p)

theorem ec95076_7715_1_1040 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_7715_1_344) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_7715_1_413 ec95076_7715_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_884 q p P ec95076_7715_1_4 ec95076_7715_1_344 ec95076_7715_1_180 (ec95076_7715_1_1032 q p P)

theorem ec95076_7715_1_1041 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) ec95076_7715_1_4 ec95076_7715_1_180 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_883 q p P ec95076_7715_1_4 ec95076_7715_1_344 ec95076_7715_1_180 (ec95076_7715_1_1032 q p P)

theorem ec95076_7715_1_1042 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) ec95076_7715_1_344 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_7715_1_413 ec95076_7715_1_4) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_880 q p P ec95076_7715_1_4 ec95076_7715_1_344 ec95076_7715_1_180 (ec95076_7715_1_1032 q p P)

theorem ec95076_7715_1_1043 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_586 q p) (Nat.add ec95076_7715_1_243 ec95076_7715_1_291) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_7715_1_586 q p) ec95076_7715_1_108 (ec95076_7715_1_75 q p) ec95076_7715_1_243 ec95076_7715_1_291 (ec95076_7715_1_608 q p ec95076_7715_1_66 ec95076_7715_1_217 (nat_lit 425) (ec95076_7715_1_588 q p ec95076_7715_1_13 ec95076_7715_1_66 (ec95076_7715_1_391 q p) (ec95076_7715_1_754 q p))) (ec95076_7715_1_605 q p (ec95076_7715_1_57 q p) ec95076_7715_1_225 (nat_lit 32) (ec95076_7715_1_580 q p ec95076_7715_1_42 (ec95076_7715_1_57 q p) (ec95076_7715_1_468 q p) (ec95076_7715_1_579 q p))) (ec95076_7715_1_1037 q p)

theorem ec95076_7715_1_1045 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_581 q p) (Nat.add ec95076_7715_1_167 ec95076_7715_1_286) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_7715_1_581 q p) ec95076_7715_1_108 (ec95076_7715_1_75 q p) ec95076_7715_1_167 ec95076_7715_1_286 (ec95076_7715_1_603 q p ec95076_7715_1_66 ec95076_7715_1_152 (nat_lit 425) (ec95076_7715_1_585 q p (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9140128)) (ec95076_7715_1_821 q p))) (ec95076_7715_1_600 q p (ec95076_7715_1_57 q p) ec95076_7715_1_226 (nat_lit 32) (ec95076_7715_1_594 q p ec95076_7715_1_52 (ec95076_7715_1_57 q p) (ec95076_7715_1_470 q p) (ec95076_7715_1_583 q p))) (ec95076_7715_1_1037 q p)

theorem ec95076_7715_1_1046 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_586 q p) (Nat.mul (Nat.succ (nat_lit 119)) ec95076_7715_1_415) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_602 q p ec95076_7715_1_415 Bool.false (nat_lit 119) (ec95076_7715_1_1043 q p)

theorem ec95076_7715_1_1047 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_599 q p) (Nat.add ec95076_7715_1_166 ec95076_7715_1_233) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_7715_1_599 q p) ec95076_7715_1_108 (ec95076_7715_1_75 q p) ec95076_7715_1_166 ec95076_7715_1_233 (ec95076_7715_1_609 q p ec95076_7715_1_66 ec95076_7715_1_142 (nat_lit 425) (ec95076_7715_1_589 q p (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_7715_1_813 q p))) (ec95076_7715_1_606 q p (ec95076_7715_1_57 q p) ec95076_7715_1_191 (nat_lit 32) (ec95076_7715_1_598 q p ec95076_7715_1_3 (ec95076_7715_1_57 q p) ec95076_7715_1_171 (ec95076_7715_1_756 q p))) (ec95076_7715_1_1037 q p)

theorem ec95076_7715_1_1048 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_581 q p) (Nat.mul (Nat.succ (nat_lit 4999)) ec95076_7715_1_400) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_607 q p ec95076_7715_1_400 Bool.false (nat_lit 4999) (ec95076_7715_1_1045 q p)

theorem ec95076_7715_1_1049 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_599 q p) (Nat.mul (Nat.succ (nat_lit 39)) ec95076_7715_1_386) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_604 q p ec95076_7715_1_386 Bool.false (nat_lit 39) (ec95076_7715_1_1047 q p)

theorem ec95076_7715_1_1050 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_586 q p) ec95076_7715_1_405 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_586 q p) (Nat.add ec95076_7715_1_437 ec95076_7715_1_405) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_7715_1_586 q p) ec95076_7715_1_437 ec95076_7715_1_405 Bool.false Bool.false (ec95076_7715_1_1046 q p)

theorem ec95076_7715_1_1051 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_581 q p) ec95076_7715_1_423 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_581 q p) (Nat.add ec95076_7715_1_425 ec95076_7715_1_423) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_7715_1_581 q p) ec95076_7715_1_425 ec95076_7715_1_423 Bool.false Bool.false (ec95076_7715_1_1048 q p)

theorem ec95076_7715_1_1052 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_599 q p) ec95076_7715_1_429 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_599 q p) (Nat.add ec95076_7715_1_406 ec95076_7715_1_429) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_7715_1_599 q p) ec95076_7715_1_406 ec95076_7715_1_429 Bool.false Bool.false (ec95076_7715_1_1049 q p)

theorem ec95076_7715_1_1057 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) ec95076_7715_1_66 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec95076_7715_1_413 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_880 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 789776)) (ec95076_7715_1_1041 q p P)

theorem ec95076_7715_1_1058 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec95076_7715_1_66) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec95076_7715_1_413 (nat_lit 1)) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_884 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 789776)) (ec95076_7715_1_1041 q p P)

theorem ec95076_7715_1_1059 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec95076_7715_1_344) (Nat.mul (nat_lit 2) ec95076_7715_1_440) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_892 q p P ec95076_7715_1_344 ec95076_7715_1_440 (nat_lit 2) (ec95076_7715_1_1042 q p P)

theorem ec95076_7715_1_1060 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec95076_7715_1_344)) (Nat.mul (nat_lit 594) ec95076_7715_1_446) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_886 q p P ec95076_7715_1_344 ec95076_7715_1_446 (nat_lit 594) (ec95076_7715_1_1040 q p P)

theorem ec95076_7715_1_1061 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) ec95076_7715_1_29 ec95076_7715_1_525 → @Eq Real ec95076_7715_1_29 ec95076_7715_1_344 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_446 ec95076_7715_1_525) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_891 q p P ec95076_7715_1_344 ec95076_7715_1_29 ec95076_7715_1_446 ec95076_7715_1_525 (ec95076_7715_1_1040 q p P)

theorem ec95076_7715_1_1062 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_581 q p) (Nat.add ec95076_7715_1_425 ec95076_7715_1_423) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_1051 q p (ec95076_7715_1_607 q p ec95076_7715_1_393 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_7715_1_581 q p) (ec95076_7715_1_91 q p) (ec95076_7715_1_352 q p) ec95076_7715_1_272 ec95076_7715_1_173 (ec95076_7715_1_603 q p (ec95076_7715_1_57 q p) ec95076_7715_1_237 (nat_lit 5000) (ec95076_7715_1_585 q p ec95076_7715_1_52 (ec95076_7715_1_57 q p) (ec95076_7715_1_470 q p) (ec95076_7715_1_583 q p))) (ec95076_7715_1_594 q p ec95076_7715_1_28 (ec95076_7715_1_352 q p) ec95076_7715_1_203 (ec95076_7715_1_755 q p)) (ec95076_7715_1_268 q p)))

theorem ec95076_7715_1_1063 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_586 q p) (Nat.add ec95076_7715_1_437 ec95076_7715_1_405) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_1050 q p (ec95076_7715_1_602 q p ec95076_7715_1_383 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_7715_1_586 q p) (ec95076_7715_1_79 q p) (ec95076_7715_1_350 q p) ec95076_7715_1_287 ec95076_7715_1_133 (ec95076_7715_1_608 q p (ec95076_7715_1_57 q p) ec95076_7715_1_250 (nat_lit 120) (ec95076_7715_1_588 q p ec95076_7715_1_42 (ec95076_7715_1_57 q p) (ec95076_7715_1_468 q p) (ec95076_7715_1_579 q p))) (ec95076_7715_1_580 q p (nat_lit 1) (ec95076_7715_1_350 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219488)) (ec95076_7715_1_820 q p)) (ec95076_7715_1_269 q p)))

theorem ec95076_7715_1_1064 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_599 q p) (Nat.add ec95076_7715_1_406 ec95076_7715_1_429) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_1052 q p (ec95076_7715_1_604 q p ec95076_7715_1_404 Bool.false (nat_lit 31) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_7715_1_599 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 40) (ec95076_7715_1_57 q p)) (ec95076_7715_1_349 q p) ec95076_7715_1_242 ec95076_7715_1_244 (ec95076_7715_1_609 q p (ec95076_7715_1_57 q p) ec95076_7715_1_179 (nat_lit 40) (ec95076_7715_1_589 q p ec95076_7715_1_3 (ec95076_7715_1_57 q p) ec95076_7715_1_171 (ec95076_7715_1_756 q p))) (ec95076_7715_1_598 q p ec95076_7715_1_60 (ec95076_7715_1_349 q p) (ec95076_7715_1_347 q p) (ec95076_7715_1_595 q p)) (ec95076_7715_1_51 q p ec95076_7715_1_38 (@Eq.refl Bool Bool.true)).2.2.1))

theorem ec95076_7715_1_1066 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) ec95076_7715_1_344 ec95076_7715_1_440 → @Eq Real ec95076_7715_1_344 ec95076_7715_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_433 ec95076_7715_1_440) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_891 q p P ec95076_7715_1_66 ec95076_7715_1_344 ec95076_7715_1_433 ec95076_7715_1_440 (ec95076_7715_1_1058 q p P)

theorem ec95076_7715_1_1067 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) ec95076_7715_1_61 ec95076_7715_1_593 → @LE.le Real Real.instLE ec95076_7715_1_358 ec95076_7715_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_451 ec95076_7715_1_593) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_887 q p P ec95076_7715_1_358 ec95076_7715_1_61 ec95076_7715_1_451 ec95076_7715_1_593 (ec95076_7715_1_1060 q p P)

theorem ec95076_7715_1_1068 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_7715_1_119 (ec95076_7715_1_369 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 73248) ec95076_7715_1_81 (ec95076_7715_1_531 q p) (Nat.add ec95076_7715_1_406 ec95076_7715_1_429) ec95076_7715_1_119 (ec95076_7715_1_369 q p) (Nat.mul (nat_lit 2125) ec95076_7715_1_125) (Nat.mul (nat_lit 4) ec95076_7715_1_228) (ec95076_7715_1_606 q p ec95076_7715_1_66 ec95076_7715_1_125 (nat_lit 2125) (ec95076_7715_1_598 q p (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73248)) (ec95076_7715_1_813 q p))) (ec95076_7715_1_609 q p (ec95076_7715_1_349 q p) ec95076_7715_1_228 (nat_lit 4) (ec95076_7715_1_589 q p ec95076_7715_1_60 (ec95076_7715_1_349 q p) (ec95076_7715_1_347 q p) (ec95076_7715_1_595 q p))) (nat_lit 7) (@Eq.refl Bool Bool.true) Bool.false (ec95076_7715_1_1064 q p)

theorem ec95076_7715_1_1070 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_7715_1_99 (ec95076_7715_1_367 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 9140128) ec95076_7715_1_87 (ec95076_7715_1_528 q p) (Nat.add ec95076_7715_1_425 ec95076_7715_1_423) ec95076_7715_1_99 (ec95076_7715_1_367 q p) (Nat.mul (nat_lit 265625) ec95076_7715_1_131) (Nat.mul (nat_lit 4) ec95076_7715_1_196) (ec95076_7715_1_600 q p ec95076_7715_1_66 ec95076_7715_1_131 (nat_lit 265625) (ec95076_7715_1_594 q p (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9140128)) (ec95076_7715_1_821 q p))) (ec95076_7715_1_603 q p (ec95076_7715_1_352 q p) ec95076_7715_1_196 (nat_lit 4) (ec95076_7715_1_585 q p ec95076_7715_1_28 (ec95076_7715_1_352 q p) ec95076_7715_1_203 (ec95076_7715_1_755 q p))) (nat_lit 7) (@Eq.refl Bool Bool.true) Bool.false (ec95076_7715_1_1062 q p)

theorem ec95076_7715_1_1071 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE ec95076_7715_1_104 (ec95076_7715_1_370 q p) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 219488) ec95076_7715_1_74 (ec95076_7715_1_526 q p) (Nat.add ec95076_7715_1_437 ec95076_7715_1_405) ec95076_7715_1_104 (ec95076_7715_1_370 q p) (Nat.mul (nat_lit 6375) ec95076_7715_1_200) (Nat.mul (nat_lit 4) ec95076_7715_1_123) (ec95076_7715_1_605 q p ec95076_7715_1_66 ec95076_7715_1_200 (nat_lit 6375) (ec95076_7715_1_580 q p ec95076_7715_1_13 ec95076_7715_1_66 (ec95076_7715_1_391 q p) (ec95076_7715_1_754 q p))) (ec95076_7715_1_608 q p (ec95076_7715_1_350 q p) ec95076_7715_1_123 (nat_lit 4) (ec95076_7715_1_588 q p (nat_lit 1) (ec95076_7715_1_350 q p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 219488)) (ec95076_7715_1_820 q p))) (nat_lit 7) (@Eq.refl Bool Bool.true) Bool.false (ec95076_7715_1_1063 q p)

theorem ec95076_7715_1_1075 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LT.lt Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_7715_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add (nat_lit 0) ec95076_7715_1_430) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_7715_1_882 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_7715_1_66 (nat_lit 0) ec95076_7715_1_430 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_7715_1_882 q p P)) (ec95076_7715_1_1057 q p P)

theorem ec95076_7715_1_1076 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add (nat_lit 0) ec95076_7715_1_430) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1075 q p P OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

theorem ec95076_7715_1_1078 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_663 q p) (Nat.add ec95076_7715_1_181 ec95076_7715_1_276) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec95076_7715_1_663 q p) ec95076_7715_1_119 (ec95076_7715_1_369 q p) ec95076_7715_1_181 ec95076_7715_1_276 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_7715_1_663 q p) ec95076_7715_1_66 ec95076_7715_1_120 (nat_lit 2125) (ec95076_7715_1_664 q p (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_7715_1_836 q p))) (ec95076_7715_1_668 q p (ec95076_7715_1_349 q p) ec95076_7715_1_259 (nat_lit 4) (ec95076_7715_1_666 q p ec95076_7715_1_56 (ec95076_7715_1_349 q p) (ec95076_7715_1_485 q p) (ec95076_7715_1_665 q p))) (ec95076_7715_1_1068 q p)

theorem ec95076_7715_1_1079 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_7715_1_350 q p) (ec95076_7715_1_79 q p) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_568 ec95076_7715_1_472) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_891 q p P (ec95076_7715_1_79 q p) (ec95076_7715_1_350 q p) ec95076_7715_1_568 ec95076_7715_1_472 (ec95076_7715_1_894 q p P (nat_lit 120) (ec95076_7715_1_950 q p P)) (ec95076_7715_1_1009 q p P)

theorem ec95076_7715_1_1080 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_568 ec95076_7715_1_472) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1079 q p P (ec95076_7715_1_269 q p)

theorem ec95076_7715_1_1081 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_663 q p) ec95076_7715_1_408 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_663 q p) (Nat.add ec95076_7715_1_402 ec95076_7715_1_408) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_7715_1_663 q p) ec95076_7715_1_402 ec95076_7715_1_408 Bool.false Bool.false (ec95076_7715_1_1078 q p)

theorem ec95076_7715_1_1082 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.mul (Nat.succ (nat_lit 67997)) ec95076_7715_1_442) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_885 q p P ec95076_7715_1_442 Bool.true (nat_lit 67997) (ec95076_7715_1_1076 q p P)

theorem ec95076_7715_1_1087 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_663 q p) (Nat.add ec95076_7715_1_402 ec95076_7715_1_408) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_1081 q p (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_7715_1_663 q p) ec95076_7715_1_384 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec95076_7715_1_663 q p) (ec95076_7715_1_378 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec95076_7715_1_349 q p)) ec95076_7715_1_194 ec95076_7715_1_257 (ec95076_7715_1_664 q p ec95076_7715_1_7 (ec95076_7715_1_378 q p) ec95076_7715_1_189 (ec95076_7715_1_789 q p)) (ec95076_7715_1_664 q p ec95076_7715_1_56 (ec95076_7715_1_349 q p) (ec95076_7715_1_485 q p) (ec95076_7715_1_665 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec95076_7715_1_334 q p)).1))

theorem ec95076_7715_1_1089 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) ec95076_7715_1_704 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_690 ec95076_7715_1_704) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_890 q p P ec95076_7715_1_690 ec95076_7715_1_704 Bool.false Bool.false (ec95076_7715_1_1080 q p P)

theorem ec95076_7715_1_1090 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) ec95076_7715_1_627 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_456 ec95076_7715_1_627) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_890 q p P ec95076_7715_1_456 ec95076_7715_1_627 Bool.true Bool.false (ec95076_7715_1_1082 q p P)

theorem ec95076_7715_1_1095 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_765 q p P) (Nat.add ec95076_7715_1_227 ec95076_7715_1_285) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_769 q p P ec95076_7715_1_104 (ec95076_7715_1_370 q p) ec95076_7715_1_227 ec95076_7715_1_285 (ec95076_7715_1_768 q p P ec95076_7715_1_66 ec95076_7715_1_214 (nat_lit 6375) (ec95076_7715_1_764 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25548)) (ec95076_7715_1_911 q p P))) (ec95076_7715_1_770 q p P (ec95076_7715_1_350 q p) ec95076_7715_1_245 (nat_lit 4) (ec95076_7715_1_767 q p P ec95076_7715_1_16 (ec95076_7715_1_350 q p) ec95076_7715_1_184 (ec95076_7715_1_888 q p P))) (ec95076_7715_1_1071 q p)

theorem ec95076_7715_1_1096 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE ec95076_7715_1_358 ec95076_7715_1_61 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_451 ec95076_7715_1_593) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1067 q p P (ec95076_7715_1_892 q p P ec95076_7715_1_31 ec95076_7715_1_563 (nat_lit 256) (ec95076_7715_1_880 q p P ec95076_7715_1_387 ec95076_7715_1_31 (ec95076_7715_1_876 q p P) (ec95076_7715_1_881 q p P)))

theorem ec95076_7715_1_1097 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_451 ec95076_7715_1_593) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1096 q p P ec95076_7715_1_224

theorem ec95076_7715_1_1101 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_765 q p P) ec95076_7715_1_640 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_765 q p P) (Nat.add ec95076_7715_1_414 ec95076_7715_1_640) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_772 q p P ec95076_7715_1_414 ec95076_7715_1_640 Bool.false Bool.false (ec95076_7715_1_1095 q p P)

theorem ec95076_7715_1_1102 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LE.le Real Real.instLE (ec95076_7715_1_388 q p) ec95076_7715_1_136 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 8532) ec95076_7715_1_82 (ec95076_7715_1_636 q p) (Nat.add ec95076_7715_1_402 ec95076_7715_1_408) (ec95076_7715_1_388 q p) ec95076_7715_1_136 (Nat.mul (nat_lit 4) ec95076_7715_1_174) ec95076_7715_1_190 (ec95076_7715_1_668 q p (ec95076_7715_1_378 q p) ec95076_7715_1_174 (nat_lit 4) (ec95076_7715_1_666 q p ec95076_7715_1_7 (ec95076_7715_1_378 q p) ec95076_7715_1_189 (ec95076_7715_1_789 q p))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec95076_7715_1_663 q p) ec95076_7715_1_119 ec95076_7715_1_190 (ec95076_7715_1_668 q p ec95076_7715_1_66 ec95076_7715_1_140 (nat_lit 2125) (ec95076_7715_1_666 q p (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8532)) (ec95076_7715_1_836 q p)))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_7715_1_1087 q p)

theorem ec95076_7715_1_1105 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.mul (Nat.succ (nat_lit 79)) ec95076_7715_1_685) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_885 q p P ec95076_7715_1_685 Bool.false (nat_lit 79) (ec95076_7715_1_1097 q p P)

theorem ec95076_7715_1_1108 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.mul (Nat.succ (nat_lit 5119)) ec95076_7715_1_681) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_885 q p P ec95076_7715_1_681 Bool.false (nat_lit 5119) (ec95076_7715_1_1103 q p P)

theorem ec95076_7715_1_1109 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_687 q p) (Nat.add ec95076_7715_1_321 ec95076_7715_1_231) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_697 q p (ec95076_7715_1_388 q p) ec95076_7715_1_136 ec95076_7715_1_321 ec95076_7715_1_231 (ec95076_7715_1_692 q p (ec95076_7715_1_378 q p) ec95076_7715_1_316 (nat_lit 4) (ec95076_7715_1_691 q p ec95076_7715_1_73 (ec95076_7715_1_378 q p) ec95076_7715_1_539 (ec95076_7715_1_686 q p))) (ec95076_7715_1_692 q p ec95076_7715_1_66 ec95076_7715_1_216 (nat_lit 2125) (ec95076_7715_1_691 q p (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9556)) (ec95076_7715_1_864 q p))) (ec95076_7715_1_1102 q p)

theorem ec95076_7715_1_1113 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_687 q p) ec95076_7715_1_424 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_687 q p) (Nat.add ec95076_7715_1_445 ec95076_7715_1_424) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_695 q p ec95076_7715_1_445 ec95076_7715_1_424 Bool.false Bool.false (ec95076_7715_1_1109 q p)

theorem ec95076_7715_1_1114 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_841 q p P) (Nat.add ec95076_7715_1_249 ec95076_7715_1_301) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_843 q p P ec95076_7715_1_99 (ec95076_7715_1_367 q p) ec95076_7715_1_249 ec95076_7715_1_301 (ec95076_7715_1_849 q p P (nat_lit 265625) (ec95076_7715_1_945 q p P)) (ec95076_7715_1_846 q p P (ec95076_7715_1_352 q p) ec95076_7715_1_273 (nat_lit 4) (ec95076_7715_1_838 q p P ec95076_7715_1_40 (ec95076_7715_1_352 q p) (ec95076_7715_1_760 q p P) (ec95076_7715_1_913 q p P))) (ec95076_7715_1_1070 q p)

theorem ec95076_7715_1_1115 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) ec95076_7715_1_680 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_683 ec95076_7715_1_680) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_890 q p P ec95076_7715_1_683 ec95076_7715_1_680 Bool.false Bool.false (ec95076_7715_1_1108 q p P)

theorem ec95076_7715_1_1116 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_841 q p P) (Nat.mul (Nat.succ (nat_lit 3)) ec95076_7715_1_436) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_844 q p P ec95076_7715_1_436 Bool.false (nat_lit 3) (ec95076_7715_1_1114 q p P)

theorem ec95076_7715_1_1122 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_687 q p) (Nat.add ec95076_7715_1_445 ec95076_7715_1_424) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_1113 q p (ec95076_7715_1_694 q p ec95076_7715_1_395 Bool.false (nat_lit 255) (ec95076_7715_1_697 q p ec95076_7715_1_344 ec95076_7715_1_66 ec95076_7715_1_290 ec95076_7715_1_168 (ec95076_7715_1_691 q p ec95076_7715_1_33 ec95076_7715_1_344 ec95076_7715_1_366 (ec95076_7715_1_824 q p)) (ec95076_7715_1_867 q p) ec95076_7715_1_611))

theorem ec95076_7715_1_1123 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_841 q p P) ec95076_7715_1_678 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_841 q p P) (Nat.add ec95076_7715_1_448 ec95076_7715_1_678) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_845 q p P ec95076_7715_1_448 ec95076_7715_1_678 Bool.false Bool.false (ec95076_7715_1_1116 q p P)

theorem ec95076_7715_1_1124 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_687 q p) ec95076_7715_1_450 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_687 q p) (Nat.add ec95076_7715_1_617 ec95076_7715_1_450) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_695 q p ec95076_7715_1_617 ec95076_7715_1_450 Bool.false Bool.true (ec95076_7715_1_1122 q p)

theorem ec95076_7715_1_1127 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_7715_1_29 ec95076_7715_1_344 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_446 ec95076_7715_1_525) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1061 q p P (ec95076_7715_1_880 q p P ec95076_7715_1_325 ec95076_7715_1_29 (ec95076_7715_1_859 q p P) (ec95076_7715_1_959 q p P))

theorem ec95076_7715_1_1128 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_446 ec95076_7715_1_525) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1127 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

theorem ec95076_7715_1_1137 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.mul (Nat.succ (nat_lit 20479)) ec95076_7715_1_672) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_885 q p P ec95076_7715_1_672 Bool.false (nat_lit 20479) (ec95076_7715_1_1128 q p P)

theorem ec95076_7715_1_1143 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_687 q p) (Nat.add ec95076_7715_1_617 ec95076_7715_1_450) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec95076_7715_1_1124 q p (ec95076_7715_1_695 q p ec95076_7715_1_319 ec95076_7715_1_300 Bool.false Bool.true (ec95076_7715_1_694 q p ec95076_7715_1_284 Bool.false (nat_lit 3) (ec95076_7715_1_697 q p OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_7715_1_118 (nat_lit 0) ec95076_7715_1_258 (ec95076_7715_1_693 q p) (ec95076_7715_1_688 q p ec95076_7715_1_25 ec95076_7715_1_118 ec95076_7715_1_175 (ec95076_7715_1_852 q p)) ec95076_7715_1_223)) (ec95076_7715_1_694 q p ec95076_7715_1_230 Bool.true (nat_lit 1868) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_7715_1_687 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_7715_1_66 (nat_lit 0) ec95076_7715_1_168 (ec95076_7715_1_693 q p) (ec95076_7715_1_867 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))

theorem ec95076_7715_1_1145 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_7715_1_471 ec95076_7715_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_505 ec95076_7715_1_449) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_986 q p P (ec95076_7715_1_1033 q p P)

theorem ec95076_7715_1_1150 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_505 ec95076_7715_1_449) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1145 q p P ec95076_7715_1_635

theorem ec95076_7715_1_1153 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) ec95076_7715_1_787 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_676 ec95076_7715_1_787) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_890 q p P ec95076_7715_1_676 ec95076_7715_1_787 Bool.false Bool.false (ec95076_7715_1_1137 q p P)

theorem ec95076_7715_1_1155 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_7715_1_350 q p) (ec95076_7715_1_502 P))) (Nat.add ec95076_7715_1_475 ec95076_7715_1_493) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1015 q p P (ec95076_7715_1_997 q p P)

theorem ec95076_7715_1_1159 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.mul (Nat.succ (nat_lit 5119)) ec95076_7715_1_669) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_885 q p P ec95076_7715_1_669 Bool.false (nat_lit 5119) (ec95076_7715_1_1150 q p P)

theorem ec95076_7715_1_1164 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_765 q p P) (Nat.add ec95076_7715_1_414 ec95076_7715_1_640) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hone : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec95076_7715_1_1101 q p P (ec95076_7715_1_772 q p P ec95076_7715_1_332 ec95076_7715_1_527 Bool.false Bool.false (ec95076_7715_1_771 q p P ec95076_7715_1_317 Bool.false (nat_lit 3) (ec95076_7715_1_769 q p P OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_7715_1_502 P) (nat_lit 0) ec95076_7715_1_280 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_7715_1_765 q p P)) (ec95076_7715_1_767 q p P ec95076_7715_1_50 (ec95076_7715_1_502 P) (ec95076_7715_1_469 q p) (ec95076_7715_1_862 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_7715_1_118 (ec95076_7715_1_502 P) ec95076_7715_1_223 (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec95076_7715_1_66 (ec95076_7715_1_496 P) hone OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)))) (ec95076_7715_1_771 q p P ec95076_7715_1_509 Bool.false (nat_lit 3) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_7715_1_765 q p P) (ec95076_7715_1_625 q p P) (ec95076_7715_1_639 q p P) ec95076_7715_1_419 ec95076_7715_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_7715_1_765 q p P) (ec95076_7715_1_350 q p) (ec95076_7715_1_502 P) ec95076_7715_1_240 ec95076_7715_1_275 (ec95076_7715_1_764 q p P ec95076_7715_1_16 (ec95076_7715_1_350 q p) ec95076_7715_1_184 (ec95076_7715_1_888 q p P)) (ec95076_7715_1_764 q p P ec95076_7715_1_50 (ec95076_7715_1_502 P) (ec95076_7715_1_469 q p) (ec95076_7715_1_862 q p P))) (ec95076_7715_1_767 q p P ec95076_7715_1_86 (ec95076_7715_1_639 q p P) (ec95076_7715_1_679 q p P) (ec95076_7715_1_766 q p P)) (ec95076_7715_1_940 q p P hone))))

theorem ec95076_7715_1_1166 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) (ec95076_7715_1_639 q p P) ec95076_7715_1_464 → @Eq Real (ec95076_7715_1_639 q p P) (ec95076_7715_1_625 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_670 ec95076_7715_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_891 q p P (ec95076_7715_1_625 q p P) (ec95076_7715_1_639 q p P) ec95076_7715_1_670 ec95076_7715_1_464 (ec95076_7715_1_1155 q p P)

theorem ec95076_7715_1_1167 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_7715_1_519 q p) ec95076_7715_1_118 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 9556) ec95076_7715_1_141 (ec95076_7715_1_677 q p) (Nat.add ec95076_7715_1_617 ec95076_7715_1_450) (ec95076_7715_1_519 q p) ec95076_7715_1_118 (Nat.add ec95076_7715_1_305 ec95076_7715_1_307) (ec95076_7715_1_159 ec95076_7715_1_25) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_7715_1_687 q p) (ec95076_7715_1_378 q p) ec95076_7715_1_360 ec95076_7715_1_305 ec95076_7715_1_307 (ec95076_7715_1_688 q p ec95076_7715_1_73 (ec95076_7715_1_378 q p) ec95076_7715_1_539 (ec95076_7715_1_686 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_7715_1_687 q p) ec95076_7715_1_344 ec95076_7715_1_288 (nat_lit 64) (ec95076_7715_1_688 q p ec95076_7715_1_33 ec95076_7715_1_344 ec95076_7715_1_366 (ec95076_7715_1_824 q p)))) (ec95076_7715_1_691 q p ec95076_7715_1_25 ec95076_7715_1_118 ec95076_7715_1_175 (ec95076_7715_1_852 q p)) (nat_lit 3) (@Eq.refl Bool Bool.true) (ec95076_7715_1_1143 q p)

theorem ec95076_7715_1_1168 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_7715_1_66 (ec95076_7715_1_385 q p) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le ec95076_7715_1_66 (ec95076_7715_1_385 q p)) ec95076_7715_1_118 (ec95076_7715_1_519 q p) (ec95076_7715_1_64 ec95076_7715_1_66 (ec95076_7715_1_356 q p) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule) (ec95076_7715_1_1167 q p)

theorem ec95076_7715_1_1169 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q), @LT.lt Real Real.instLT (ec95076_7715_1_385 q p) ec95076_7715_1_66 :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe ec95076_7715_1_66 (ec95076_7715_1_385 q p) (ec95076_7715_1_1168 q p)

theorem ec95076_7715_1_1172 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) ec95076_7715_1_745 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_674 ec95076_7715_1_745) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_890 q p P ec95076_7715_1_674 ec95076_7715_1_745 Bool.false Bool.false (ec95076_7715_1_1159 q p P)

theorem ec95076_7715_1_1186 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → @LE.le Real Real.instLE ec95076_7715_1_104 (ec95076_7715_1_643 q p P) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hone : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 25548) ec95076_7715_1_134 (ec95076_7715_1_759 q p P) (Nat.add ec95076_7715_1_414 ec95076_7715_1_640) ec95076_7715_1_104 (ec95076_7715_1_643 q p P) (Nat.mul (nat_lit 6375) ec95076_7715_1_185) (Nat.mul (nat_lit 4) ec95076_7715_1_313) (ec95076_7715_1_770 q p P ec95076_7715_1_66 ec95076_7715_1_185 (nat_lit 6375) (ec95076_7715_1_767 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25548)) (ec95076_7715_1_911 q p P))) (ec95076_7715_1_768 q p P (ec95076_7715_1_639 q p P) ec95076_7715_1_313 (nat_lit 4) (ec95076_7715_1_764 q p P ec95076_7715_1_86 (ec95076_7715_1_639 q p P) (ec95076_7715_1_679 q p P) (ec95076_7715_1_766 q p P))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_7715_1_1164 q p P hone)

theorem ec95076_7715_1_1187 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec95076_7715_1_882 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_7715_1_502 P) ec95076_7715_1_365) (Nat.add ec95076_7715_1_483 ec95076_7715_1_452) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1008 q p P (ec95076_7715_1_1059 q p P)

theorem ec95076_7715_1_1192 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_715 ec95076_7715_1_696) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_981 q p P (ec95076_7715_1_1105 q p P)

theorem ec95076_7715_1_1193 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_803 q p P) (Nat.add ec95076_7715_1_178 ec95076_7715_1_271) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hone : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec95076_7715_1_807 q p P ec95076_7715_1_104 (ec95076_7715_1_643 q p P) ec95076_7715_1_178 ec95076_7715_1_271 (ec95076_7715_1_809 q p P ec95076_7715_1_66 ec95076_7715_1_146 (nat_lit 6375) (ec95076_7715_1_805 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25532)) (ec95076_7715_1_915 q p P))) (ec95076_7715_1_808 q p P (ec95076_7715_1_639 q p P) ec95076_7715_1_234 (nat_lit 4) (ec95076_7715_1_800 q p P ec95076_7715_1_58 (ec95076_7715_1_639 q p P) (ec95076_7715_1_740 q p P) (ec95076_7715_1_802 q p P))) (ec95076_7715_1_1186 q p P hone)

theorem ec95076_7715_1_1196 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_803 q p P) ec95076_7715_1_409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_803 q p P) (Nat.add ec95076_7715_1_392 ec95076_7715_1_409) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hone : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec95076_7715_1_803 q p P) ec95076_7715_1_392 ec95076_7715_1_409 Bool.false Bool.false (ec95076_7715_1_1193 q p P hone)

theorem ec95076_7715_1_1197 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real ec95076_7715_1_344 ec95076_7715_1_66 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_433 ec95076_7715_1_440) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1066 q p P (ec95076_7715_1_1042 q p P)

theorem ec95076_7715_1_1198 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_433 ec95076_7715_1_440) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1197 q p P ec95076_7715_1_438

theorem ec95076_7715_1_1201 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_690 ec95076_7715_1_704) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1089 q p P (ec95076_7715_1_1025 q p P)

theorem ec95076_7715_1_1202 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.mul (Nat.succ (nat_lit 67997)) ec95076_7715_1_619) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_885 q p P ec95076_7715_1_619 Bool.false (nat_lit 67997) (ec95076_7715_1_1198 q p P)

theorem ec95076_7715_1_1207 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_916 q p P) (Nat.add ec95076_7715_1_569 ec95076_7715_1_534) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1206 q p P ec95076_7715_1_635

theorem ec95076_7715_1_1208 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) ec95076_7715_1_812 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_781 ec95076_7715_1_812) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_890 q p P ec95076_7715_1_781 ec95076_7715_1_812 Bool.false Bool.false (ec95076_7715_1_1201 q p P)

theorem ec95076_7715_1_1210 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_916 q p P) (Nat.mul (Nat.succ (nat_lit 330559)) ec95076_7715_1_709) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_923 q p P ec95076_7715_1_709 Bool.false (nat_lit 330559) (ec95076_7715_1_1207 q p P)

theorem ec95076_7715_1_1220 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @Eq Real (ec95076_7715_1_639 q p P) (ec95076_7715_1_625 q p P) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_670 ec95076_7715_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1166 q p P (ec95076_7715_1_1017 q p P)

theorem ec95076_7715_1_1221 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (ec95076_7715_1_750 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec95076_7715_1_502 P) ec95076_7715_1_365) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_497 ec95076_7715_1_660) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_998 q p P (ec95076_7715_1_1187 q p P)

theorem ec95076_7715_1_1224 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_670 ec95076_7715_1_464) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hone : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec95076_7715_1_1220 q p P (ec95076_7715_1_940 q p P hone)

theorem ec95076_7715_1_1225 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) ec95076_7715_1_737 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_716 ec95076_7715_1_737) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hone : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) ↦ ec95076_7715_1_890 q p P ec95076_7715_1_716 ec95076_7715_1_737 Bool.false Bool.false (ec95076_7715_1_1224 q p P hone)

theorem ec95076_7715_1_1238 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add ec95076_7715_1_355 ec95076_7715_1_315) Bool.true :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1104 q p P (ec95076_7715_1_1169 q p)

theorem ec95076_7715_1_1240 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) ec95076_7715_1_673 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_903 q p P) (Nat.add ec95076_7715_1_486 ec95076_7715_1_673) (Bool.or Bool.true Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_905 q p P ec95076_7715_1_486 ec95076_7715_1_673 Bool.true Bool.true (ec95076_7715_1_1238 q p P)

theorem ec95076_7715_1_1243 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_456 ec95076_7715_1_627) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1090 q p P (ec95076_7715_1_1202 q p P)

theorem ec95076_7715_1_1245 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_674 ec95076_7715_1_745) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1172 q p P (ec95076_7715_1_1156 q p P)

theorem ec95076_7715_1_1251 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_676 ec95076_7715_1_787) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1153 q p P (ec95076_7715_1_1192 q p P)

theorem ec95076_7715_1_1253 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) ec95076_7715_1_857 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_829 ec95076_7715_1_857) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_890 q p P ec95076_7715_1_829 ec95076_7715_1_857 Bool.false Bool.false (ec95076_7715_1_1251 q p P)

theorem ec95076_7715_1_1255 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_916 q p P) (Nat.add ec95076_7715_1_721 ec95076_7715_1_711) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1190 q p P (ec95076_7715_1_1210 q p P)

theorem ec95076_7715_1_1274 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_882 q p P) (Nat.add ec95076_7715_1_781 ec95076_7715_1_812) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1208 q p P (ec95076_7715_1_1245 q p P)

theorem ec95076_7715_1_1293 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_916 q p P) (Nat.add ec95076_7715_1_782 ec95076_7715_1_806) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1278 q p P (ec95076_7715_1_1255 q p P)

theorem ec95076_7715_1_1296 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_916 q p P) (Nat.add ec95076_7715_1_850 ec95076_7715_1_854) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_1291 q p P (ec95076_7715_1_1293 q p P)

theorem ec95076_7715_1_1297 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_916 q p P) ec95076_7715_1_930 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_7715_1_916 q p P) (Nat.add ec95076_7715_1_893 ec95076_7715_1_930) (Bool.or Bool.true Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_7715_1_929 q p P ec95076_7715_1_893 ec95076_7715_1_930 Bool.true Bool.false (ec95076_7715_1_1296 q p P)

theorem ec95076_8674_1_411 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_8674_1_246 q p P) (Nat.add ec95076_8674_1_108 ec95076_8674_1_97) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_8674_1_409 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec95076_8674_1_77 Bool.false (nat_lit 10000) (nat_lit 1) ec95076_8674_1_72)

theorem ec95076_8674_1_413 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_8674_1_246 q p P) (Nat.mul (Nat.succ (nat_lit 319)) ec95076_8674_1_165) Bool.false :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_8674_1_249 q p P ec95076_8674_1_165 Bool.false (nat_lit 319) (ec95076_8674_1_411 q p P)

theorem ec95076_8674_1_431 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_8674_1_246 q p P) (Nat.add ec95076_8674_1_178 ec95076_8674_1_166) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_8674_1_392 q p P (ec95076_8674_1_413 q p P)

theorem ec95076_8674_1_432 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_8674_1_246 q p P) ec95076_8674_1_226 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_8674_1_246 q p P) (Nat.add ec95076_8674_1_212 ec95076_8674_1_226) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_8674_1_257 q p P ec95076_8674_1_212 ec95076_8674_1_226 Bool.false Bool.false (ec95076_8674_1_431 q p P)

theorem ec95076_8674_1_439 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_8674_1_246 q p P) (Nat.add ec95076_8674_1_212 ec95076_8674_1_226) (Bool.or Bool.false Bool.false) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_8674_1_432 q p P (ec95076_8674_1_438 q p P)

theorem ec95076_8674_1_440 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_8674_1_246 q p P) ec95076_8674_1_239 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec95076_8674_1_246 q p P) (Nat.add ec95076_8674_1_233 ec95076_8674_1_239) (Bool.or Bool.false Bool.true) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec95076_8674_1_257 q p P ec95076_8674_1_233 ec95076_8674_1_239 Bool.false Bool.true (ec95076_8674_1_439 q p P)

theorem ec95076_8674_1_451 :
    ∀ (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane), @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0)))) → Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_8674_1_157 q p) (ec95076_8674_1_134 q p P)) → False :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) (hone : @LE.le Real Real.instLE (@OfNat.ofNat Real (nat_lit 1) (@One.toOfNat1 Real Real.instOne)) (@WithLp.ofLp (@OfNat.ofNat ENNReal (nat_lit 2) (@instOfNatAtLeastTwo ENNReal (nat_lit 2) (@AddMonoidWithOne.toNatCast ENNReal (@AddCommMonoidWithOne.toAddMonoidWithOne ENNReal ENNReal.instAddCommMonoidWithOne)) PiLp.innerProductSpace._proof_1)) (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) → Real) P (@OfNat.ofNat (Fin (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2)))) (nat_lit 0) (@Fin.instOfNat (@OfNat.ofNat Nat (nat_lit 2) (instOfNatNat (nat_lit 2))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1)))) (nat_lit 0))))) (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_8674_1_157 q p) (ec95076_8674_1_134 q p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 94928) ec95076_8674_1_83 (ec95076_8674_1_242 q p P) (Nat.add ec95076_8674_1_261 ec95076_8674_1_263) (ec95076_8674_1_447 q p P ec95076_8674_1_261 ec95076_8674_1_263 Bool.true Bool.true (ec95076_8674_1_447 q p P ec95076_8674_1_232 ec95076_8674_1_240 Bool.true Bool.false (ec95076_8674_1_447 q p P ec95076_8674_1_217 ec95076_8674_1_218 Bool.true Bool.false (ec95076_8674_1_447 q p P ec95076_8674_1_214 ec95076_8674_1_95 Bool.false Bool.true (ec95076_8674_1_446 q p P ec95076_8674_1_213 Bool.false (nat_lit 63) (ec95076_8674_1_317 q p P ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec95076_8674_1_63 q p) (ec95076_8674_1_64 q p)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec95076_8674_1_444 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec95076_8674_1_444 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec95076_8674_1_442 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_8674_1_106 q p).2.2.2.2 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec95076_8674_1_442 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec95076_8674_1_442 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec95076_8674_1_443 q p) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ((ec95076_8674_1_441 q p).1 ((ec95076_8674_1_57 q p).2.2.2.1 (ec95076_8674_1_445 q p ec95076_8674_1_18 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 20))).1)) (ec95076_8674_1_450 q p P hone h)))))))) (ec95076_8674_1_375 q p P)) (ec95076_8674_1_434 q p P)) (ec95076_8674_1_437 q p P)) (ec95076_8674_1_440 q p P (ec95076_8674_1_436 q p P hone (ec95076_8674_1_447 q p P ec95076_8674_1_210 ec95076_8674_1_222 Bool.false Bool.true (ec95076_8674_1_446 q p P ec95076_8674_1_209 Bool.false (nat_lit 63) (ec95076_8674_1_395 q p P ((ec95076_8674_1_441 q p).2.2.2.2.2.1 (ec95076_8674_1_450 q p P hone h)))) (ec95076_8674_1_447 q p P ec95076_8674_1_185 ec95076_8674_1_207 Bool.true Bool.false (ec95076_8674_1_446 q p P ec95076_8674_1_182 Bool.true (nat_lit 63) (ec95076_8674_1_382 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLt Bool.true (ec95076_8674_1_448 q p P) (ec95076_8674_1_443 q p) (ec95076_8674_1_449 q p P h) (ec95076_8674_1_264 q p P hone)))) (ec95076_8674_1_421 q p P hone)))))) (@Eq.refl Bool Bool.true)

set_option maxRecDepth 4000000 in
set_option maxHeartbeats 2000000 in
/-- **Localization** (numerical core of t:loc). Against a profile d which
dominates both the common wall and the curved band, the positive penalty
pays for tilted affine depth everywhere. If shallow, the momentum must be
in the zone. Only the pointwise profile hypotheses at P are needed. -/
theorem locate (hi : 1 ≤ i) (hik : i ≤ p.k) {d : ℝ}
    (hwall : p.W * max 0 (-p.T * P 0 - P 1) ≤ d)
    (hband : P 0 / i ∈ Set.Icc (1 + p.eta / 2) (q - p.eta / 2) →
      i * p.psi (P 0 / i) ≤ d)
    (hshallow : d + max 0 (l.penalty i P) < l.aff i P + p.zeta) :
    l.aff i P ≤ d + max 0 (l.penalty i P) ∧ P ∈ l.zone i := by
  -- The localization penalty itself confines us to a rough band.
  have hnear : l.dev i P < 2 * (p.B ^ 3)⁻¹ := by
    by_contra! h
    have hpaid := (penalty_far hi hik h).trans (le_max_right 0 _)
    have hpaid' : p.kappa * max 0 (-p.T * P 0 - P 1) ≤ d :=
      le_trans (mul_le_mul_of_nonneg_right (by 
                                                 exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_6915_1_172 q p) (ec95076_6915_1_127 q p)) (ec95076_6915_1_265 q p))) (le_max_left ..)) hwall
    linarith [aff_global (l := l) (i := i) (P := P)]
  have hs : d < l.aff i P + p.zeta :=
    lt_of_le_of_lt (le_add_of_nonneg_right (le_max_left ..)) hshallow
  have hin := in_band hnear
  specialize hband hin
  have hin' : P 0 / i ∈ Set.Icc 1 (q : ℝ) :=
    ⟨by linarith [hin.1, p.eta_pos], by linarith [hin.2, p.eta_pos]⟩
  have hone := hz_one hi hin'.1
  -- The wall bounds the slope from below; consequently the tilt is a loss.
  have hlo : -(2 * p.T) * P 0 ≤ P 1 := by
    by_contra! h
    have hwall' : p.T * P 0 ≤ max 0 (-p.T * P 0 - P 1) :=
      le_trans (by linarith) (le_max_right ..)
    refine (not_le_of_gt hs) (le_trans ?_ hwall)
    refine le_trans (add_le_add aff_global le_rfl) ?_
    rw [abs_of_pos (by linarith : 0 < P 0)]
    exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_7715_1_823 q p P) (ec95076_7715_1_747 q p P)) fun (h : Not (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_7715_1_823 q p P) (ec95076_7715_1_747 q p P))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 789776) ec95076_7715_1_413 (ec95076_7715_1_879 q p P) (Nat.add ec95076_7715_1_869 ec95076_7715_1_877) (ec95076_7715_1_1325 q p P ec95076_7715_1_869 ec95076_7715_1_877 Bool.true Bool.false (ec95076_7715_1_1325 q p P ec95076_7715_1_791 ec95076_7715_1_855 Bool.true Bool.false (ec95076_7715_1_1325 q p P ec95076_7715_1_720 ec95076_7715_1_705 Bool.false Bool.true (ec95076_7715_1_1221 q p P (ec95076_7715_1_1340 q p P (ec95076_7715_1_496 P) ((ec95076_7715_1_1322 q p P).1 ((ec95076_7715_1_265 q p).1 (ec95076_7715_1_937 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_7715_1_1331 q p P) (ec95076_7715_1_1343 q p P) (ec95076_7715_1_1347 q p P hone) hwall')) (ec95076_7715_1_1023 q p P (ec95076_7715_1_1315 q p P ec95076_7715_1_725 ec95076_7715_1_818 Bool.true Bool.true (ec95076_7715_1_1240 q p P (ec95076_7715_1_1031 q p P (ec95076_7715_1_1309 q p P ec95076_7715_1_562 Bool.true (nat_lit 18446744073709551615) (ec95076_7715_1_910 q p P (ec95076_7715_1_1342 q p P) (ec95076_7715_1_1334 q p P) ec95076_7715_1_389 ec95076_7715_1_417 (ec95076_7715_1_900 q p P ec95076_7715_1_212 (ec95076_7715_1_1342 q p P) (ec95076_7715_1_863 q p P) (ec95076_7715_1_946 q p P)) (ec95076_7715_1_901 q p P ec95076_7715_1_256 (ec95076_7715_1_1334 q p P) (ec95076_7715_1_874 q p P) (ec95076_7715_1_902 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec95076_7715_1_1334 q p P) (ec95076_7715_1_1342 q p P) h))))) (ec95076_7715_1_1244 q p P (ec95076_7715_1_1315 q p P ec95076_7715_1_530 ec95076_7715_1_575 Bool.true Bool.true (ec95076_7715_1_1309 q p P ec95076_7715_1_513 Bool.true (nat_lit 9223372036854775807) (ec95076_7715_1_1065 q p P (ec95076_7715_1_1316 q p P ec95076_7715_1_101 (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec95076_7715_1_1330 q p P ec95076_7715_1_101) (ec95076_7715_1_1344 q p P) ec95076_7715_1_439 (ec95076_7715_1_64 (ec95076_7715_1_1342 q p P) ec95076_7715_1_66 ((ec95076_7715_1_1322 q p P).1 ((ec95076_7715_1_265 q p).1 (ec95076_7715_1_937 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_7715_1_1331 q p P) (ec95076_7715_1_1343 q p P) (ec95076_7715_1_1347 q p P hone) hwall'))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 272264) ec95076_7715_1_138 (ec95076_7715_1_788 q p P) (Nat.add ec95076_7715_1_508 ec95076_7715_1_516) ec95076_7715_1_439 (ec95076_7715_1_1344 q p P) (Nat.add ec95076_7715_1_248 ec95076_7715_1_312) (ec95076_7715_1_157 ec95076_7715_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec95076_7715_1_1326 q p P) ec95076_7715_1_118 ec95076_7715_1_360 ec95076_7715_1_248 ec95076_7715_1_312 (ec95076_7715_1_1336 q p P ec95076_7715_1_2 ec95076_7715_1_118 ec95076_7715_1_195 (ec95076_7715_1_1339 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec95076_7715_1_1326 q p P) ec95076_7715_1_344 ec95076_7715_1_294 (nat_lit 64) (ec95076_7715_1_1336 q p P ec95076_7715_1_39 ec95076_7715_1_344 ec95076_7715_1_368 (ec95076_7715_1_1341 q p P)))) (ec95076_7715_1_1329 q p P ec95076_7715_1_88 (ec95076_7715_1_1344 q p P) ec95076_7715_1_538 (ec95076_7715_1_1335 q p P)) (nat_lit 0) (@Eq.refl Bool Bool.true) (ec95076_7715_1_1308 q p P ec95076_7715_1_508 ec95076_7715_1_516 Bool.false Bool.true (ec95076_7715_1_1308 q p P ec95076_7715_1_292 ec95076_7715_1_422 Bool.false Bool.false (ec95076_7715_1_1328 q p P ec95076_7715_1_118 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_7715_1_229 (nat_lit 0) (ec95076_7715_1_1329 q p P ec95076_7715_1_2 ec95076_7715_1_118 ec95076_7715_1_195 (ec95076_7715_1_1339 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec95076_7715_1_1326 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec95076_7715_1_118 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_one_rule Bool.true))) (ec95076_7715_1_1318 q p P ec95076_7715_1_397 Bool.false (nat_lit 63) (ec95076_7715_1_1328 q p P ec95076_7715_1_344 ec95076_7715_1_66 ec95076_7715_1_277 ec95076_7715_1_164 (ec95076_7715_1_1329 q p P ec95076_7715_1_39 ec95076_7715_1_344 ec95076_7715_1_368 (ec95076_7715_1_1341 q p P)) (ec95076_7715_1_1338 q p P) ec95076_7715_1_611))) (ec95076_7715_1_1308 q p P ec95076_7715_1_431 ec95076_7715_1_299 Bool.false Bool.true (ec95076_7715_1_1328 q p P ec95076_7715_1_97 (ec95076_7715_1_1344 q p P) ec95076_7715_1_238 ec95076_7715_1_310 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec95076_7715_1_1326 q p P) ec95076_7715_1_66 ec95076_7715_1_199 (nat_lit 68000) (ec95076_7715_1_1329 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 272264)) (ec95076_7715_1_932 q p P))) (ec95076_7715_1_1336 q p P ec95076_7715_1_88 (ec95076_7715_1_1344 q p P) ec95076_7715_1_538 (ec95076_7715_1_1335 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4352192) ec95076_7715_1_128 (ec95076_7715_1_837 q p P) (Nat.add ec95076_7715_1_448 ec95076_7715_1_678) ec95076_7715_1_97 (ec95076_7715_1_1344 q p P) (Nat.mul (nat_lit 68000) ec95076_7715_1_208) (ec95076_7715_1_162 ec95076_7715_1_22) (ec95076_7715_1_1323 q p P ec95076_7715_1_66 ec95076_7715_1_208 (nat_lit 68000) (ec95076_7715_1_1321 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4352192)) (ec95076_7715_1_943 q p P))) (ec95076_7715_1_1345 q p P ec95076_7715_1_22 (ec95076_7715_1_1344 q p P) ec95076_7715_1_183 (ec95076_7715_1_1333 q p P)) (nat_lit 15) (@Eq.refl Bool Bool.true) Bool.false (ec95076_7715_1_1123 q p P (ec95076_7715_1_845 q p P ec95076_7715_1_457 ec95076_7715_1_529 Bool.false Bool.false (ec95076_7715_1_1324 q p P ec95076_7715_1_444 Bool.false (nat_lit 3) (ec95076_7715_1_843 q p P ec95076_7715_1_104 (ec95076_7715_1_1317 q p P) ec95076_7715_1_251 ec95076_7715_1_322 (ec95076_7715_1_849 q p P (nat_lit 6375) (ec95076_7715_1_945 q p P)) (ec95076_7715_1_1323 q p P (ec95076_7715_1_1319 q p P) ec95076_7715_1_308 (nat_lit 4) (ec95076_7715_1_1321 q p P ec95076_7715_1_85 (ec95076_7715_1_1319 q p P) (ec95076_7715_1_1313 q p P) (ec95076_7715_1_1337 q p P))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 25532) ec95076_7715_1_72 (ec95076_7715_1_790 q p P) (Nat.add ec95076_7715_1_392 ec95076_7715_1_409) ec95076_7715_1_104 (ec95076_7715_1_1317 q p P) (Nat.mul (nat_lit 6375) ec95076_7715_1_130) (Nat.mul (nat_lit 4) ec95076_7715_1_202) (ec95076_7715_1_808 q p P ec95076_7715_1_66 ec95076_7715_1_130 (nat_lit 6375) (ec95076_7715_1_1314 q p P (nat_lit 1) ec95076_7715_1_66 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25532)) (ec95076_7715_1_915 q p P))) (ec95076_7715_1_809 q p P (ec95076_7715_1_1319 q p P) ec95076_7715_1_202 (nat_lit 4) (ec95076_7715_1_1311 q p P ec95076_7715_1_21 (ec95076_7715_1_1319 q p P) ec95076_7715_1_172 (ec95076_7715_1_1310 q p P))) (nat_lit 0) (@Eq.refl Bool Bool.true) Bool.false (ec95076_7715_1_1196 q p P hone (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec95076_7715_1_803 q p P) ec95076_7715_1_382 Bool.false (nat_lit 3) (ec95076_7715_1_807 q p P (ec95076_7715_1_1312 q p P) (ec95076_7715_1_1319 q p P) ec95076_7715_1_254 ec95076_7715_1_169 (ec95076_7715_1_1311 q p P ec95076_7715_1_58 (ec95076_7715_1_1312 q p P) (ec95076_7715_1_740 q p P) (ec95076_7715_1_802 q p P)) (ec95076_7715_1_1314 q p P ec95076_7715_1_21 (ec95076_7715_1_1319 q p P) ec95076_7715_1_172 (ec95076_7715_1_1310 q p P)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec95076_7715_1_1331 q p P) (ec95076_7715_1_1343 q p P) hwall' (ec95076_7715_1_1347 q p P hone)))))))) (ec95076_7715_1_1324 q p P ec95076_7715_1_514 Bool.false (nat_lit 15) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec95076_7715_1_1332 q p P) (ec95076_7715_1_746 q p P) (ec95076_7715_1_1344 q p P) ec95076_7715_1_441 ec95076_7715_1_236 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec95076_7715_1_1332 q p P) (ec95076_7715_1_1307 q p) (ec95076_7715_1_1319 q p P) ec95076_7715_1_283 ec95076_7715_1_318 (ec95076_7715_1_1345 q p P ec95076_7715_1_40 (ec95076_7715_1_1307 q p) (ec95076_7715_1_760 q p P) (ec95076_7715_1_913 q p P)) (ec95076_7715_1_1345 q p P ec95076_7715_1_85 (ec95076_7715_1_1319 q p P) (ec95076_7715_1_1313 q p P) (ec95076_7715_1_1337 q p P))) (ec95076_7715_1_1321 q p P ec95076_7715_1_22 (ec95076_7715_1_1344 q p P) ec95076_7715_1_183 (ec95076_7715_1_1333 q p P)) ((ec95076_7715_1_1322 q p P).2.2.2.2.2.2.2.2.2.2.1 ((ec95076_7715_1_1322 q p P).1 ((ec95076_7715_1_265 q p).1 (ec95076_7715_1_937 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_7715_1_1331 q p P) (ec95076_7715_1_1343 q p P) (ec95076_7715_1_1347 q p P hone) hwall'))))))))) (ec95076_7715_1_1318 q p P ec95076_7715_1_260 Bool.true (nat_lit 67935) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec95076_7715_1_1326 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec95076_7715_1_66 (nat_lit 0) ec95076_7715_1_164 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec95076_7715_1_1326 q p P)) (ec95076_7715_1_1338 q p P) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))))))))) (ec95076_7715_1_1309 q p P ec95076_7715_1_554 Bool.true (nat_lit 4611686018427387903) (ec95076_7715_1_1007 q p P (ec95076_7715_1_1316 q p P (ec95076_7715_1_1327 q p P) (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (ec95076_7715_1_1330 q p P (ec95076_7715_1_1327 q p P)) (ec95076_7715_1_1344 q p P) (ec95076_7715_1_786 q p P) (ec95076_7715_1_1340 q p P (ec95076_7715_1_775 q p P) ((ec95076_7715_1_1322 q p P).1 ((ec95076_7715_1_265 q p).1 (ec95076_7715_1_937 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_7715_1_1331 q p P) (ec95076_7715_1_1343 q p P) (ec95076_7715_1_1347 q p P hone) hwall'))) (ec95076_7715_1_1261 q p P (ec95076_7715_1_1297 q p P (ec95076_7715_1_1289 q p P (ec95076_7715_1_929 q p P ec95076_7715_1_831 ec95076_7715_1_826 Bool.false Bool.false (ec95076_7715_1_1185 q p P (ec95076_7715_1_1320 q p P ec95076_7715_1_761 Bool.false (nat_lit 63) (ec95076_7715_1_1223 q p P ((ec95076_7715_1_1322 q p P).2.2.2.2.2.2.2.2.2.2.1 ((ec95076_7715_1_1322 q p P).1 ((ec95076_7715_1_265 q p).1 (ec95076_7715_1_937 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_7715_1_1331 q p P) (ec95076_7715_1_1343 q p P) (ec95076_7715_1_1347 q p P hone) hwall')))))) (ec95076_7715_1_1268 q p P (ec95076_7715_1_1320 q p P ec95076_7715_1_739 Bool.false (nat_lit 63) (ec95076_7715_1_1254 q p P ((ec95076_7715_1_1346 q p P).2.2.2.2.2.2.2.2.2.2.1 ((ec95076_7715_1_1346 q p P).1 (ec95076_7715_1_948 q p) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_7715_1_1331 q p P) (ec95076_7715_1_1343 q p P) (ec95076_7715_1_1347 q p P hone) hwall')))))))))))))))))))) (ec95076_7715_1_1243 q p P)) (ec95076_7715_1_1274 q p P)) (ec95076_7715_1_1253 q p P (ec95076_7715_1_1325 q p P ec95076_7715_1_774 ec95076_7715_1_822 Bool.false Bool.false (ec95076_7715_1_1115 q p P (ec95076_7715_1_1107 q p P (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec95076_7715_1_1331 q p P) (ec95076_7715_1_1343 q p P) hwall' (ec95076_7715_1_1347 q p P hone)))) (ec95076_7715_1_1225 q p P hone (ec95076_7715_1_1181 q p P ((ec95076_7715_1_1322 q p P).2.2.2.2.2.2.2.2.2.2.1 ((ec95076_7715_1_1322 q p P).1 ((ec95076_7715_1_265 q p).1 (ec95076_7715_1_937 q p)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec95076_7715_1_1331 q p P) (ec95076_7715_1_1343 q p P) (ec95076_7715_1_1347 q p P hone) hwall')))))))) (@Eq.refl Bool Bool.true))
  have htn : 0 ≤ p.kappa * (2 * p.T * P 0 + P 1) :=
    mul_nonneg p.kappa_pos.le (by linarith)
  have htilt := (aff_support (l := l) hi hin').trans hband
  constructor
  · linarith [le_max_left (0 : ℝ) (l.penalty i P)]
  refine ⟨?_, hlo, ?_⟩
  -- Curvature now tightens the band.
  · by_contra! h
    have hgap := l.gap _ hin' h
    have hbad : l.aff i P + p.zeta ≤ i * p.psi (P 0 / i) := by
      have hζ := p.zeta_pos
      have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
      rw [slope_decomp hi]
      linear_combination (i : ℝ) * hgap + p.zeta * hi' + htn
    exact (not_le_of_gt hs) (hbad.trans hband)
  -- The loss due to tilting bounds the slope from above.
  · have hr : P 1 < p.zeta / p.kappa := by
      rw [lt_div_iff₀ p.kappa_pos]
      have : 0 ≤ p.kappa * (2 * p.T * P 0) := by
        have := p.kappa_pos
        have := p.T_pos
        positivity
      linarith
    exact hr.trans_le (by 
                            exact (@Classical.byContradiction (@LE.le Real (@Preorder.toLE Real Real.instPreorder) (ec95076_8674_1_157 q p) (ec95076_8674_1_134 q p P)) (ec95076_8674_1_451 q p P hone)))

/-! ### The degree-zero controller -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Split
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Local representatives

We use a fixed symbolic split per genuine vector and degree. The local part
`l.rep` obeys the graded bound when the vector is ready (has depth both
at the common wall and at the curved profile on the band). More precisely
it is tight on the zone, by `locate`. The `l.rem` remainder has high depth
on the wider strip.

Additionally, we arrange that both pieces preserve any bin wall bound
(of a particular form; there are only finitely many bins). This is used
in the multiplication argument.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

variable (l) {i : ℕ} {x : Sig n E (ZMod q)}

theorem exists_rep (D : Depth q E) (i : ℕ) (x : Sig n E (ZMod q)) :
    ∃ y, Ready p D i x →
      l.Tight i y (l.zone i) ∧
      High p (lift D x - y) (l.strip i) ∧
      ∀ b : p.Bin, High p (lift D x) (off b) → High p y (off b) := by
  by_cases hx : Ready p D i x
  swap
  · exact ⟨0, fun h => (hx h).elim⟩
  obtain ⟨f, hf, hwall, hband⟩ := hx.profile
  obtain ⟨S, hS, hall⟩ := combine p (lift D x)
  obtain ⟨y, hy, hy'⟩ := split l (hf.sup hS) i
  refine ⟨y, fun _ => ⟨hy.mono fun P => ?_, hy'.high fun P hP => ?_, fun b hb => ?_⟩⟩
  · refine le_trans ?_ (add_le_add (le_max_left ..) le_rfl)
    rcases lt_or_ge (f P + max 0 (l.penalty i P)) (l.aff i P + p.zeta) with h | h
    · obtain ⟨ha, hP⟩ := locate hx.pos hx.le (hwall P) (hband P) h
      exact (ask_on hP).le.trans ha
    · exact ask_le.trans h
  · apply (le_max_of_le_right (strip_penalty hP)).trans
    exact le_add_of_nonneg_left (le_max_of_le_right cap_nonneg)
  · exact hy.high fun P hP =>
      (le_max_of_le_right (cap_on (hall b hb hP)).ge).trans
        (le_add_of_nonneg_right (le_max_left ..))

variable (D)

/-- Local representative (term with a star in Lemma t:loc). -/
@[no_expose] def rep (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  (exists_rep l D i x).choose

/-- Remainder of a signal at this degree. -/
def rem (i : ℕ) (x : Sig n E (ZMod q)) : Vec D n :=
  lift D x - l.rep D i x

variable {D}

/-- Agreement near the tangent. These relations add even if intermediate
partial sums are not themselves known to be ready. -/
structure Models (i : ℕ) (x : Sig n E (ZMod q)) (y : Vec D n) : Prop where
  tight : l.Tight i y (l.zone i)
  high : High p (lift D x - y) (l.zone i)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Action
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.Transcendence.Arith.Adele.instAlgebra _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Controller operations

The permutation action respects congruences. Modulo the graded ideal,
it also commutes with taking representatives: here we match near the
tangent using a buffer to absorb the controller's small horizontal
perturbation.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Action of the genuine controller permutation on formal vectors. -/
def act (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Vec D n ≃+* Vec D n :=
  scrambleOver D.ι.toRingHom π

/-- One column of the permuting matrix. -/
def col (D : Depth q E) (π : E → Equiv.Perm (Fin n)) (j : Fin n) : Vec D n :=
  fun a => D.ι (permEntry (ZMod q) π a j)

/-- Depth bound on controller entries. -/
def PermWall (p : Params q) (D : Depth q E) (π : E → Equiv.Perm (Fin n)) : Prop :=
  ∀ j, Deep p (col D π j) (ctrl p)

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Multiply
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instSetLikePlane _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.instIsFiniteMeasurePlaneAngular _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# The filtered multiplication identity

For a fixed pair of input bins the product of the representatives is
congruent to the sum of representatives over retained packets (the heart
of Lemma t:transfer).

We include even the pairs with an unaccepted input bin. The localization
argument handles all pairs uniformly; a pair of possible shallow points
automatically qualifies for acceptance, and moreover retention of an
output bin at their sum, by the zone fraction geometry.

This gives localization to a region where we can patch in an argument
using the exact genuine-vector identity. There we reason by high depth
rather than just affine depth plus precision. In particular we take
advantage of the wider strips for remainders.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ}

/-- Downward slope set for possible shallowness in the first factor. -/
def down (p : Params q) : Set Plane := {P | slope P ≤ -(2 * p.g)}

/-- Upward slope set for possible shallowness in the second factor. -/
def up (p : Params q) : Set Plane := {P | 2 * p.g ≤ slope P}

/-- Region for patching: in the degree i+1 zone, with slope in at least
one retained closed bin. -/
def routed (l : Tangent p p.psi) (i : ℕ) (b c : p.Bin) : Set Plane :=
  {P ∈ l.zone (i + 1) | ∃ w, b.Retain c w (i + 1) ∧ slope P ∈ w.I}

open Params (Bin)

variable {i : ℕ} {b c w : p.Bin} {P Q : Plane}

@[reducible] noncomputable def ec2407_2229_1_6 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ @OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params.B q p

@[reducible] noncomputable def ec2407_2229_1_15 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_6 q p)

@[reducible] noncomputable def ec2407_2229_1_37 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Nat → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec2407_2229_1_33 (ec2407_2229_1_6 q p)

@[reducible] noncomputable def ec2407_2229_1_43 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec2407_2229_1_37 q p ec2407_2229_1_16

@[reducible] noncomputable def ec2407_2229_1_44 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec2407_2229_1_37 q p ec2407_2229_1_13

@[reducible] noncomputable def ec2407_2229_1_47 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_44 q p)

@[reducible] noncomputable def ec2407_2229_1_48 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_43 q p)

@[reducible] noncomputable def ec2407_2229_1_105 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @HMul.hMul Real Real Real (@instHMul Real Real.instMul) (ec2407_2229_1_44 q p) (ec2407_2229_1_77 P)

@[reducible] noncomputable def ec2407_2229_1_106 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec2407_2229_1_105 q p P)

@[reducible] noncomputable def ec2407_2229_1_130 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_23) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_23 (ec2407_2229_1_106 q p P) ec2407_2229_1_93

@[reducible] noncomputable def ec2407_2229_1_135 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_27) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_27 (ec2407_2229_1_47 q p) (ec2407_2229_1_130 q p P)

@[reducible] noncomputable def ec2407_2229_1_141 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_31) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_31 (ec2407_2229_1_80 P) (ec2407_2229_1_135 q p P)

@[reducible] noncomputable def ec2407_2229_1_142 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_35) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_35 (ec2407_2229_1_48 q p) (ec2407_2229_1_141 q p P)

@[reducible] noncomputable def ec2407_2229_1_143 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_38) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_38 (ec2407_2229_1_15 q p) (ec2407_2229_1_142 q p P)

@[reducible] noncomputable def ec2407_2229_1_144 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_39) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_39 ec2407_2229_1_72 (ec2407_2229_1_143 q p P)

@[reducible] noncomputable def ec2407_2229_1_147 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_40) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_40 ec2407_2229_1_10 (ec2407_2229_1_144 q p P)

@[reducible] noncomputable def ec2407_2229_1_149 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_46) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_46 ec2407_2229_1_8 (ec2407_2229_1_147 q p P)

@[reducible] noncomputable def ec2407_2229_1_150 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_49) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_49 ec2407_2229_1_7 (ec2407_2229_1_149 q p P)

@[reducible] noncomputable def ec2407_2229_1_151 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12330704) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12330704) ec2407_2229_1_51) :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12330704) ec2407_2229_1_51 ec2407_2229_1_9 (ec2407_2229_1_150 q p P)

@[reducible] noncomputable def ec2407_2229_1_156 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12330704) ec2407_2229_1_52 (ec2407_2229_1_151 q p P)

@[reducible] noncomputable def ec2407_2229_1_242 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) ↦ ec2407_2229_1_43 q p

@[reducible] noncomputable def ec2407_2229_1_243 :
    (q : Nat) → OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q → OAI.NumberTheory.Transcendence.Tensor.Plane → Real :=
  fun (q : Nat) (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Params q) (P : OAI.NumberTheory.Transcendence.Tensor.Plane) ↦ ec2407_2229_1_105 q p P

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end

section
-- module Solutions.OAIQ846ER.ExtendedRiemannHypothesis_Resonance_Tangent_Power
attribute [-instance] _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Cell.instLattice _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Momentum.rigid_neBot _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.Profile.instFunLikePlaneReal _root_.OAI.NumberTheory.ExtendedRiemannHypothesis.View.instFiniteSpace _root_.OAI.NumberTheory.Transcendence.Arith.CFT.Hecke.instFunLikeIdeleSubtypeComplexMemIntermediateFieldRatQbar _root_.OAI.NumberTheory.Transcendence.Arith.instSMulCommClassAlgEquivRingOfIntegers_solutions _root_.OAI.NumberTheory.Transcendence.numberField_bot _root_.OAI.NumberTheory.Transcendence.numberField_map _root_.OAI.NumberTheory.Transcendence.numberField_sup _root_.OAI.NumberTheory.Transcendence.zhatFact
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Recovering the power

We apply filtered multiplication to each pair of bins, linearity across
the fans, and controller compatibility across the two branches. Then
cancel the lower packet in the graded quotient: we can even do this
locally, at each stage independently, because the product we compare
to is already made of two upward factors.

Thus in the quotient the pulse computes an ordinary power: the power
of a single representative.
-/

section
noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
open OAI.NumberTheory.Transcendence.Tensor (Plane)

open Probes (Depth)

variable {q : ℕ} {p : Params q} {l : Tangent p p.psi} {E : Type} {D : Depth q E}
  {n : ℕ} {V : View Plane E} {s : Setup p V n (ZMod q)}

/-- Held vectors get their cell support; derived vectors at the relevant
degrees and heights are ready. -/
structure Context (s : Setup p V n (ZMod q)) (D : Depth q E) : Prop where
  cell : ∀ {U : Cell} {x : Sig n E (ZMod q)}, Held V U x → Deep p (lift D x) U.support
  ready : ∀ {i h : ℕ} {x}, Derived s i h x → i ≤ p.k → h ≤ 4 * p.k → Ready p D i x

end OAI.NumberTheory.ExtendedRiemannHypothesis.Resonance.Tangent
end
end
end


