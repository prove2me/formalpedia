-- Prove2me | Definitions.hex_f2.hex_1d.Def_OAIQ846ER011
-- name    : OAIQ846ER011
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T14:29:23.894642+00:00
-- url     : https://prove2.me/theorems/f21d1676-e04f-5411-afd0-244dc4f56047
-- title:
--   Definitions bundle OAIQ846ER011 of the split of OpenAI, The extended Riemann hypothesis for Dedekind zeta functions
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_heckeLFunction`, `OAI.NumberTheory.ExtendedRiemannHypothesis.exists_artinLFunction` and `OAI.NumberTheory.ERH.extended_riemann_hypothesis`, carved from OpenAI's openai/math development (OpenAI, *The extended Riemann hypothesis for Dedekind zeta functions*, OpenAI Math Release, December 11, 2026, result family 384, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 2296 declarations of OpenAI's Lean: 2296 definitions. The definitions and types are `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_11`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_12`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_14`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_15`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_16`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_17`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_29`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_31`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_65`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2327_1_90`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_125`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_135`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_140`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_142`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_18`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_19`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_20`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_22`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_36`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_37`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_41`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_44`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_57`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_59`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_73`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_2954_1_83`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_122`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_132`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_133`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_14`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_17`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_18`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_20`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_37`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_38`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_42`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_48`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_67`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3238_1_81`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Bits.Build.ec8799_3341_1_107` and 2256 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`ExtendedRiemannHypothesis_Clock_Bits_Expansion`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Expansion.lean), [`ExtendedRiemannHypothesis_Clock_Bits_Result`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Bits/Result.lean), [`ExtendedRiemannHypothesis_Clock_Formula_Assemble`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/Clock/Formula/Assemble.lean).
--
--   **Imports.** It imports the bundles `OAIQ846ER000`, `OAIQ846ER001` and `OAIQ846ER002` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ846ER018` and `OAIQ846ER019`; the statements `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.ec7940_1180_1_1508_q846`, `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.leaves_bound_q846` and `OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.mass_bound_q846`.
-- source:
--   OpenAI, The extended Riemann hypothesis for Dedekind zeta functions, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 384; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Pi
import Mathlib.Algebra.Ring.Subring.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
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
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basis
import Mathlib.Data.Matrix.Mul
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
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Mathlib.Topology.Order.WithTop
import Definitions.hex_2a.hex_6c.Def_OAIQ846ER000
import Definitions.hex_5a.hex_23.Def_OAIQ846ER001
import Definitions.hex_27.hex_ee.Def_OAIQ846ER002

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

@[reducible] noncomputable def ec55528_3449_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec55528_3449_1_63

@[reducible] noncomputable def ec55528_3449_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec55528_3449_1_63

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

@[reducible] noncomputable def ec8799_2327_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec8799_2327_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec8799_2327_1_12

@[reducible] noncomputable def ec8799_2327_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2327_1_12

@[reducible] noncomputable def ec8799_2327_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_2327_1_51

@[reducible] noncomputable def ec8799_2327_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_2327_1_84

@[reducible] noncomputable def ec8799_2954_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec8799_2954_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2954_1_18

@[reducible] noncomputable def ec8799_2954_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_2954_1_19

@[reducible] noncomputable def ec8799_2954_1_41 :
    Nat → Real :=
  fun (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_21 u)

@[reducible] noncomputable def ec8799_2954_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_2954_1_19

@[reducible] noncomputable def ec8799_2954_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec8799_2954_1_39

@[reducible] noncomputable def ec8799_2954_1_59 :
    Nat → Real :=
  fun (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec8799_2954_1_41 u)

@[reducible] noncomputable def ec8799_2954_1_73 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_2954_1_61

@[reducible] noncomputable def ec8799_2954_1_83 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_2954_1_36 ec8799_2954_1_20

@[reducible] noncomputable def ec8799_2954_1_125 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec8799_2954_1_135 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec8799_2954_1_125

@[reducible] noncomputable def ec8799_2954_1_140 :
    Nat → Real :=
  fun (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_2954_1_124 u)

@[reducible] noncomputable def ec8799_2954_1_142 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_2954_1_125

@[reducible] noncomputable def ec8799_3238_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec8799_3238_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec8799_3238_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec8799_3238_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec8799_3238_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3238_1_18

@[reducible] noncomputable def ec8799_3238_1_38 :
    Nat → Real :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_16 n)

@[reducible] noncomputable def ec8799_3238_1_42 :
    Nat → Real :=
  fun (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_19 u)

@[reducible] noncomputable def ec8799_3238_1_48 :
    Nat → Real → Real :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3238_1_38 n)

@[reducible] noncomputable def ec8799_3238_1_67 :
    (Bit : Type) → Fintype Bit → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_46 Bit ec_h1)

@[reducible] noncomputable def ec8799_3238_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_3238_1_68

@[reducible] noncomputable def ec8799_3238_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_3238_1_117

@[reducible] noncomputable def ec8799_3238_1_132 :
    Nat → Real :=
  fun (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_123 u)

@[reducible] noncomputable def ec8799_3238_1_133 :
    Nat → Real :=
  fun (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3238_1_125 u)

@[reducible] noncomputable def ec8799_3341_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec8799_3341_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec8799_3341_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec8799_3341_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec8799_3341_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3341_1_18

@[reducible] noncomputable def ec8799_3341_1_53 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3341_1_16

@[reducible] noncomputable def ec8799_3341_1_54 :
    Nat → Real :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_17 n)

@[reducible] noncomputable def ec8799_3341_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_3341_1_18

@[reducible] noncomputable def ec8799_3341_1_67 :
    Nat → Real → Real :=
  fun (n : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec8799_3341_1_54 n)

@[reducible] noncomputable def ec8799_3341_1_86 :
    (X : Type) → Fintype X → Real :=
  fun (X : Type) (ec_h0 : Fintype X) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_38 X ec_h0)

@[reducible] noncomputable def ec8799_3341_1_89 :
    (Bit : Type) → Fintype Bit → Real :=
  fun (Bit : Type) (ec_h1 : Fintype Bit) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3341_1_51 Bit ec_h1)

@[reducible] noncomputable def ec8799_3341_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_3341_1_82

@[reducible] noncomputable def ec8799_3341_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_3341_1_53 ec8799_3341_1_19

@[reducible] noncomputable def ec8799_3341_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec8799_3341_1_34 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec8799_3341_1_186 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_3341_1_179

@[reducible] noncomputable def ec8799_3394_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec8799_3394_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec8799_3394_1_17

@[reducible] noncomputable def ec8799_3394_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3394_1_17

@[reducible] noncomputable def ec8799_3394_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000000) ec8799_3394_1_42

@[reducible] noncomputable def ec8799_3394_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec8799_3394_1_42

@[reducible] noncomputable def ec8799_3394_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_3394_1_72

@[reducible] noncomputable def ec8799_3394_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec8799_3394_1_34 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec8799_3454_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec8799_3454_1_34 :
    Nat → Real :=
  fun (u : Nat) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec8799_3454_1_17 u)

@[reducible] noncomputable def ec8799_3454_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3454_1_18

@[reducible] noncomputable def ec8799_3454_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_3454_1_19

@[reducible] noncomputable def ec8799_3454_1_47 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_3454_1_19

@[reducible] noncomputable def ec8799_3454_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_3454_1_65

@[reducible] noncomputable def ec8799_3454_1_100 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_3454_1_37 ec8799_3454_1_15

@[reducible] noncomputable def ec8799_3454_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec8799_3454_1_30 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec8799_3454_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_3454_1_140

/-! ### Pad tensor -/

variable {K : Type} [Field K] [NumberField K]

/-! ### Width-cost estimates -/

variable {p : Params} {Q : DigitPrime K}

@[reducible] noncomputable def ec8799_5671_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_30 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_31 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec8799_5671_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec8799_5671_1_29

@[reducible] noncomputable def ec8799_5671_1_64 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec8799_5671_1_30

@[reducible] noncomputable def ec8799_5671_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_5671_1_29

@[reducible] noncomputable def ec8799_5671_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_5671_1_31

@[reducible] noncomputable def ec8799_5671_1_68 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec8799_5671_1_31

@[reducible] noncomputable def ec8799_5671_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_5671_1_31

@[reducible] noncomputable def ec8799_5671_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_5671_1_32

@[reducible] noncomputable def ec8799_5671_1_101 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 549755813888) ec8799_5671_1_72

@[reducible] noncomputable def ec8799_5671_1_103 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec8799_5671_1_72

@[reducible] noncomputable def ec8799_5671_1_111 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec8799_5671_1_72

@[reducible] noncomputable def ec8799_5671_1_113 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec8799_5671_1_72

@[reducible] noncomputable def ec8799_5671_1_115 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec8799_5671_1_72

@[reducible] noncomputable def ec8799_5671_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec8799_5671_1_72

@[reducible] noncomputable def ec8799_5671_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec8799_5671_1_72

@[reducible] noncomputable def ec8799_5671_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec8799_5671_1_72

@[reducible] noncomputable def ec8799_5671_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec8799_5671_1_107

@[reducible] noncomputable def ec8799_5671_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_5671_1_65 ec8799_5671_1_30

@[reducible] noncomputable def ec8799_5671_1_209 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_5671_1_164

@[reducible] noncomputable def ec8799_5671_1_314 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec8799_5671_1_330 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_5671_1_314

@[reducible] noncomputable def ec8799_5671_1_331 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec8799_5671_1_314

@[reducible] noncomputable def ec8799_5671_1_335 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec8799_5671_1_314

@[reducible] noncomputable def ec8799_5671_1_341 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec8799_5671_1_314

@[reducible] noncomputable def ec8799_5671_1_343 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec8799_5671_1_314

@[reducible] noncomputable def ec8799_5671_1_344 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 39) ec8799_5671_1_314

@[reducible] noncomputable def ec8799_5671_1_483 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_5671_1_115 ec8799_5671_1_344

@[reducible] noncomputable def ec8799_5872_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec8799_5872_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec8799_5872_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec8799_5872_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec8799_5872_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) ec8799_5872_1_19

@[reducible] noncomputable def ec8799_5872_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec8799_5872_1_21

@[reducible] noncomputable def ec8799_5872_1_46 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_5872_1_22

@[reducible] noncomputable def ec8799_5872_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec8799_5872_1_20

@[reducible] noncomputable def ec8799_5872_1_49 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_5872_1_19

@[reducible] noncomputable def ec8799_5872_1_55 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_5872_1_19

@[reducible] noncomputable def ec8799_5872_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 549755813888) ec8799_5872_1_43

@[reducible] noncomputable def ec8799_5872_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 891) ec8799_5872_1_43

@[reducible] noncomputable def ec8799_5872_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1275) ec8799_5872_1_43

@[reducible] noncomputable def ec8799_5872_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec8799_5872_1_43

@[reducible] noncomputable def ec8799_5872_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_5872_1_43

@[reducible] noncomputable def ec8799_5872_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_5872_1_78

@[reducible] noncomputable def ec8799_5872_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_5872_1_46 ec8799_5872_1_21

@[reducible] noncomputable def ec8799_5872_1_160 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec8799_5872_1_123

@[reducible] noncomputable def ec8799_5872_1_245 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec8799_5872_1_252 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 39) ec8799_5872_1_245

@[reducible] noncomputable def ec8799_5872_1_253 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec8799_5872_1_245

@[reducible] noncomputable def ec8799_5872_1_257 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_5872_1_245

@[reducible] noncomputable def ec8799_5872_1_316 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_5872_1_89 ec8799_5872_1_252

@[reducible] noncomputable def ec8799_6142_1_23 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec8799_6142_1_24 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec8799_6142_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec8799_6142_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.true (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec8799_6142_1_56 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec8799_6142_1_23

@[reducible] noncomputable def ec8799_6142_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_6142_1_23

@[reducible] noncomputable def ec8799_6142_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec8799_6142_1_25

@[reducible] noncomputable def ec8799_6142_1_114 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec8799_6142_1_93

@[reducible] noncomputable def ec8799_6142_1_116 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec8799_6142_1_61 ec8799_6142_1_24

@[reducible] noncomputable def ec8799_6142_1_180 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc ec8799_6142_1_32))))

@[reducible] noncomputable def ec8799_6142_1_197 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec8799_6142_1_180

@[reducible] noncomputable def ec8799_6142_1_199 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec8799_6142_1_180

end Bits.Build

/-! ### Construction -/

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock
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

@[reducible] noncomputable def ec7940_839_1_1 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_5 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_839_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_11 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_839_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_14 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_839_1_17 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_22 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec7940_839_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_13

@[reducible] noncomputable def ec7940_839_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_3

@[reducible] noncomputable def ec7940_839_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_839_1_12

@[reducible] noncomputable def ec7940_839_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec7940_839_1_2

@[reducible] noncomputable def ec7940_839_1_32 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_839_1_12 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_839_1_12) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec7940_839_1_12

@[reducible] noncomputable def ec7940_839_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec7940_839_1_8

@[reducible] noncomputable def ec7940_839_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_839_1_7

@[reducible] noncomputable def ec7940_839_1_39 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_0 (ec7940_839_1_5 p)

@[reducible] noncomputable def ec7940_839_1_42 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_0 (ec7940_839_1_14 p)

@[reducible] noncomputable def ec7940_839_1_45 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_0 (ec7940_839_1_11 p)

@[reducible] noncomputable def ec7940_839_1_51 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_839_1_28 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_839_1_28

@[reducible] noncomputable def ec7940_839_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_25

@[reducible] noncomputable def ec7940_839_1_65 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_839_1_42 p)

@[reducible] noncomputable def ec7940_839_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_24

@[reducible] noncomputable def ec7940_839_1_70 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_45 p)

@[reducible] noncomputable def ec7940_839_1_71 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_42 p)

@[reducible] noncomputable def ec7940_839_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_839_1_46

@[reducible] noncomputable def ec7940_839_1_78 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_39 p)

@[reducible] noncomputable def ec7940_839_1_82 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_62

@[reducible] noncomputable def ec7940_839_1_84 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_65 p)

@[reducible] noncomputable def ec7940_839_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_67

@[reducible] noncomputable def ec7940_839_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_839_1_75

@[reducible] noncomputable def ec7940_839_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec7940_839_1_99 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

@[reducible] noncomputable def ec7940_839_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_82

@[reducible] noncomputable def ec7940_839_1_101 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1352))

@[reducible] noncomputable def ec7940_839_1_103 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_89

@[reducible] noncomputable def ec7940_839_1_104 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  ec7940_839_1_1 ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec7940_839_1_106 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) (nat_lit 1) ec7940_839_1_46 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1397708))

@[reducible] noncomputable def ec7940_839_1_115 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_100

@[reducible] noncomputable def ec7940_839_1_116 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_103

@[reducible] noncomputable def ec7940_839_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_116

@[reducible] noncomputable def ec7940_839_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_115

@[reducible] noncomputable def ec7940_839_1_119 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_109 (ec7940_839_1_14 p)

@[reducible] noncomputable def ec7940_839_1_120 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_63 ec7940_839_1_29 (ec7940_839_1_5 p)

@[reducible] noncomputable def ec7940_839_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_117

@[reducible] noncomputable def ec7940_839_1_123 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_118

@[reducible] noncomputable def ec7940_839_1_124 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_108 (ec7940_839_1_42 p)

@[reducible] noncomputable def ec7940_839_1_125 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_0 (ec7940_839_1_120 p)

@[reducible] noncomputable def ec7940_839_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_122

@[reducible] noncomputable def ec7940_839_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_123

@[reducible] noncomputable def ec7940_839_1_133 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_119 p ec7940_839_1_27

@[reducible] noncomputable def ec7940_839_1_134 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_125 p)

@[reducible] noncomputable def ec7940_839_1_135 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_119 p ec7940_839_1_30

@[reducible] noncomputable def ec7940_839_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_839_1_129

@[reducible] noncomputable def ec7940_839_1_138 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_59 ec7940_839_1_74 (ec7940_839_1_39 p)

@[reducible] noncomputable def ec7940_839_1_139 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_131

@[reducible] noncomputable def ec7940_839_1_141 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_127

@[reducible] noncomputable def ec7940_839_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_839_1_137

@[reducible] noncomputable def ec7940_839_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_141

@[reducible] noncomputable def ec7940_839_1_146 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_138 p)

@[reducible] noncomputable def ec7940_839_1_147 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_139

@[reducible] noncomputable def ec7940_839_1_149 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_0 (ec7940_839_1_135 p)

@[reducible] noncomputable def ec7940_839_1_150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_0 (ec7940_839_1_133 p)

@[reducible] noncomputable def ec7940_839_1_151 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_124 p ec7940_839_1_27

@[reducible] noncomputable def ec7940_839_1_153 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_124 p ec7940_839_1_30

@[reducible] noncomputable def ec7940_839_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_839_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec7940_839_1_7 ec7940_839_1_75 ec7940_839_1_98

@[reducible] noncomputable def ec7940_839_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_13 ec7940_839_1_76 ec7940_839_1_106

@[reducible] noncomputable def ec7940_839_1_160 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_153 p)

@[reducible] noncomputable def ec7940_839_1_161 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) (nat_lit 1) (ec7940_839_1_134 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19660890054200))

@[reducible] noncomputable def ec7940_839_1_162 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_147

@[reducible] noncomputable def ec7940_839_1_163 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_63 (ec7940_839_1_120 p) (ec7940_839_1_14 p)

@[reducible] noncomputable def ec7940_839_1_164 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_144

@[reducible] noncomputable def ec7940_839_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_164

@[reducible] noncomputable def ec7940_839_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_162

@[reducible] noncomputable def ec7940_839_1_168 :
    Real → Real :=
  ec7940_839_1_59 ec7940_839_1_137

@[reducible] noncomputable def ec7940_839_1_169 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_0 (ec7940_839_1_163 p)

@[reducible] noncomputable def ec7940_839_1_170 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_167

@[reducible] noncomputable def ec7940_839_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_166

@[reducible] noncomputable def ec7940_839_1_173 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_59 (ec7940_839_1_149 p)

@[reducible] noncomputable def ec7940_839_1_174 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_169 p)

@[reducible] noncomputable def ec7940_839_1_178 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_839_1_34 ec7940_839_1_154

@[reducible] noncomputable def ec7940_839_1_179 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_59 (ec7940_839_1_125 p) (ec7940_839_1_42 p)

@[reducible] noncomputable def ec7940_839_1_180 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_170

@[reducible] noncomputable def ec7940_839_1_187 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_179 p)

@[reducible] noncomputable def ec7940_839_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_180

@[reducible] noncomputable def ec7940_839_1_194 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_191

@[reducible] noncomputable def ec7940_839_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_839_1_12) :=
  ec7940_839_1_32 ec7940_839_1_129 ec7940_839_1_104

@[reducible] noncomputable def ec7940_839_1_199 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_3 ec7940_839_1_46 (ec7940_839_1_161 p)

@[reducible] noncomputable def ec7940_839_1_200 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_173 p ec7940_839_1_46

@[reducible] noncomputable def ec7940_839_1_203 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) ec7940_839_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) ec7940_839_1_8 ec7940_839_1_137 ec7940_839_1_99

@[reducible] noncomputable def ec7940_839_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1352) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1352) ec7940_839_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1352) ec7940_839_1_2 ec7940_839_1_137 ec7940_839_1_101

@[reducible] noncomputable def ec7940_839_1_206 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_194

@[reducible] noncomputable def ec7940_839_1_210 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_109 ec7940_839_1_30 (ec7940_839_1_135 p)

@[reducible] noncomputable def ec7940_839_1_211 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_63 ec7940_839_1_30 (ec7940_839_1_163 p)

@[reducible] noncomputable def ec7940_839_1_214 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_206

@[reducible] noncomputable def ec7940_839_1_216 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_0 (ec7940_839_1_211 p)

@[reducible] noncomputable def ec7940_839_1_218 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_173 p (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_839_1_69)

@[reducible] noncomputable def ec7940_839_1_220 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_108 ec7940_839_1_69 (ec7940_839_1_135 p)

@[reducible] noncomputable def ec7940_839_1_221 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_0 (ec7940_839_1_210 p)

@[reducible] noncomputable def ec7940_839_1_227 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_218 p)

@[reducible] noncomputable def ec7940_839_1_228 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_216 p)

@[reducible] noncomputable def ec7940_839_1_229 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec7940_839_1_51 ec7940_839_1_197

@[reducible] noncomputable def ec7940_839_1_231 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_220 p)

@[reducible] noncomputable def ec7940_839_1_233 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_221 p)

@[reducible] noncomputable def ec7940_839_1_238 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_59 ec7940_839_1_69 (ec7940_839_1_169 p)

@[reducible] noncomputable def ec7940_839_1_240 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1352) ec7940_839_1_31 ec7940_839_1_204

@[reducible] noncomputable def ec7940_839_1_243 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 676) ec7940_839_1_33 ec7940_839_1_203

@[reducible] noncomputable def ec7940_839_1_257 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_238 p)

@[reducible] noncomputable def ec7940_839_1_269 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_1 (ec7940_839_1_238 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec7940_839_1_276 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_168 (ec7940_839_1_153 p)

@[reducible] noncomputable def ec7940_839_1_279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_24 ec7940_839_1_137 ec7940_839_1_159

@[reducible] noncomputable def ec7940_839_1_284 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_839_1_276 p)

@[reducible] noncomputable def ec7940_839_1_302 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_25) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_25 ec7940_839_1_137 (ec7940_839_1_199 p)

@[reducible] noncomputable def ec7940_839_1_303 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_168 (ec7940_839_1_200 p)

@[reducible] noncomputable def ec7940_839_1_323 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_839_1_12) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_32 (ec7940_839_1_169 p) (ec7940_839_1_269 p)

@[reducible] noncomputable def ec7940_839_1_324 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_62) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_62 ec7940_839_1_75 (ec7940_839_1_302 p)

@[reducible] noncomputable def ec7940_839_1_333 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_839_1_51 (ec7940_839_1_323 p)

@[reducible] noncomputable def ec7940_839_1_351 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_82) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_82 (ec7940_839_1_45 p) (ec7940_839_1_324 p)

@[reducible] noncomputable def ec7940_839_1_365 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_67 (ec7940_839_1_284 p) ec7940_839_1_279

@[reducible] noncomputable def ec7940_839_1_367 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_100) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_100 (ec7940_839_1_42 p) (ec7940_839_1_351 p)

@[reducible] noncomputable def ec7940_839_1_378 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_89) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_89 ec7940_839_1_17 (ec7940_839_1_365 p)

@[reducible] noncomputable def ec7940_839_1_394 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_103) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_103 ec7940_839_1_96 (ec7940_839_1_378 p)

@[reducible] noncomputable def ec7940_839_1_397 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_115) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_115 (ec7940_839_1_146 p) (ec7940_839_1_367 p)

@[reducible] noncomputable def ec7940_839_1_404 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_116) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_116 (ec7940_839_1_70 p) (ec7940_839_1_394 p)

@[reducible] noncomputable def ec7940_839_1_406 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_118 (ec7940_839_1_78 p) (ec7940_839_1_397 p)

@[reducible] noncomputable def ec7940_839_1_410 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_117) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_117 (ec7940_839_1_71 p) (ec7940_839_1_404 p)

@[reducible] noncomputable def ec7940_839_1_413 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_123) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_123 ec7940_839_1_19 (ec7940_839_1_406 p)

@[reducible] noncomputable def ec7940_839_1_417 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_122) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_122 ec7940_839_1_20 (ec7940_839_1_410 p)

@[reducible] noncomputable def ec7940_839_1_418 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_131) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_131 ec7940_839_1_17 (ec7940_839_1_413 p)

@[reducible] noncomputable def ec7940_839_1_424 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_139) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_139 (ec7940_839_1_84 p) (ec7940_839_1_418 p)

@[reducible] noncomputable def ec7940_839_1_427 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_127) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_127 (ec7940_839_1_227 p) (ec7940_839_1_417 p)

@[reducible] noncomputable def ec7940_839_1_429 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_141) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_141 ec7940_839_1_22 (ec7940_839_1_427 p)

@[reducible] noncomputable def ec7940_839_1_430 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_147) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_147 (ec7940_839_1_233 p) (ec7940_839_1_424 p)

@[reducible] noncomputable def ec7940_839_1_433 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_144) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_144 ec7940_839_1_143 (ec7940_839_1_429 p)

@[reducible] noncomputable def ec7940_839_1_434 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_164) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_164 ec7940_839_1_21 (ec7940_839_1_433 p)

@[reducible] noncomputable def ec7940_839_1_435 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_162) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_162 (ec7940_839_1_228 p) (ec7940_839_1_430 p)

@[reducible] noncomputable def ec7940_839_1_439 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_167) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_167 (ec7940_839_1_71 p) (ec7940_839_1_435 p)

@[reducible] noncomputable def ec7940_839_1_441 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1397708) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1397708) ec7940_839_1_166) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1397708) ec7940_839_1_166 (ec7940_839_1_160 p) (ec7940_839_1_434 p)

@[reducible] noncomputable def ec7940_839_1_446 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1397708) ec7940_839_1_171 (ec7940_839_1_441 p)

@[reducible] noncomputable def ec7940_839_1_457 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_170) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_170 (ec7940_839_1_257 p) (ec7940_839_1_439 p)

@[reducible] noncomputable def ec7940_839_1_462 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_180) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_180 (ec7940_839_1_231 p) (ec7940_839_1_457 p)

@[reducible] noncomputable def ec7940_839_1_464 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_191) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_191 (ec7940_839_1_174 p) (ec7940_839_1_462 p)

@[reducible] noncomputable def ec7940_839_1_466 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_194) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_194 (ec7940_839_1_218 p) (ec7940_839_1_464 p)

@[reducible] noncomputable def ec7940_839_1_467 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660890054200) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660890054200) ec7940_839_1_206) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660890054200) ec7940_839_1_206 (ec7940_839_1_187 p) (ec7940_839_1_466 p)

@[reducible] noncomputable def ec7940_839_1_470 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660890054200) ec7940_839_1_214 (ec7940_839_1_467 p)

def total : Charge := ⟨2 * p.k, p.d - p.m, p.d, True⟩

@[reducible] noncomputable def ec7940_1121_1_0 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1121_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1179748) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 107375231076) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73015558244) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 138504105361408) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_17 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1121_1_18 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_19 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_20 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_21 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1121_1_1

@[reducible] noncomputable def ec7940_1121_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1121_1_14

@[reducible] noncomputable def ec7940_1121_1_25 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1121_1_3

@[reducible] noncomputable def ec7940_1121_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1179748) ec7940_1121_1_5

@[reducible] noncomputable def ec7940_1121_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1121_1_11

@[reducible] noncomputable def ec7940_1121_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73015558244) ec7940_1121_1_12

@[reducible] noncomputable def ec7940_1121_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1121_1_2

@[reducible] noncomputable def ec7940_1121_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 107375231076) ec7940_1121_1_6

@[reducible] noncomputable def ec7940_1121_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) ec7940_1121_1_16

@[reducible] noncomputable def ec7940_1121_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 138504105361408) ec7940_1121_1_15

@[reducible] noncomputable def ec7940_1121_1_35 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1121_1_4

@[reducible] noncomputable def ec7940_1121_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1121_1_20

@[reducible] noncomputable def ec7940_1121_1_37 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_35

@[reducible] noncomputable def ec7940_1121_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec7940_1121_1_21

@[reducible] noncomputable def ec7940_1121_1_39 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_8 (ec7940_1121_1_17 p)

@[reducible] noncomputable def ec7940_1121_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec7940_1121_1_18

@[reducible] noncomputable def ec7940_1121_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1121_1_19

@[reducible] noncomputable def ec7940_1121_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1121_1_20

@[reducible] noncomputable def ec7940_1121_1_45 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_8 (ec7940_1121_1_0 p)

@[reducible] noncomputable def ec7940_1121_1_46 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_35

@[reducible] noncomputable def ec7940_1121_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73015558244) ec7940_1121_1_29

@[reducible] noncomputable def ec7940_1121_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 138504105361408) ec7940_1121_1_34

@[reducible] noncomputable def ec7940_1121_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1121_1_27

@[reducible] noncomputable def ec7940_1121_1_50 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1121_1_25 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1121_1_25) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec7940_1121_1_25

@[reducible] noncomputable def ec7940_1121_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) ec7940_1121_1_33

@[reducible] noncomputable def ec7940_1121_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1121_1_31

@[reducible] noncomputable def ec7940_1121_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1121_1_24

@[reducible] noncomputable def ec7940_1121_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 107375231076) ec7940_1121_1_32

@[reducible] noncomputable def ec7940_1121_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1121_1_23

@[reducible] noncomputable def ec7940_1121_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1179748) ec7940_1121_1_26

@[reducible] noncomputable def ec7940_1121_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1121_1_25

@[reducible] noncomputable def ec7940_1121_1_58 :
    Nat :=
  ec7940_1121_1_37 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_59 :
    Nat :=
  ec7940_1121_1_46 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_60 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_53

@[reducible] noncomputable def ec7940_1121_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1121_1_41

@[reducible] noncomputable def ec7940_1121_1_63 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_54

@[reducible] noncomputable def ec7940_1121_1_64 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_53

@[reducible] noncomputable def ec7940_1121_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec7940_1121_1_41

@[reducible] noncomputable def ec7940_1121_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec7940_1121_1_41

@[reducible] noncomputable def ec7940_1121_1_67 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_51

@[reducible] noncomputable def ec7940_1121_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_47

@[reducible] noncomputable def ec7940_1121_1_69 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_57

@[reducible] noncomputable def ec7940_1121_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_47

@[reducible] noncomputable def ec7940_1121_1_71 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_55

@[reducible] noncomputable def ec7940_1121_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_54

@[reducible] noncomputable def ec7940_1121_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_52

@[reducible] noncomputable def ec7940_1121_1_74 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_48

@[reducible] noncomputable def ec7940_1121_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec7940_1121_1_41

@[reducible] noncomputable def ec7940_1121_1_76 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1121_1_45 p)

@[reducible] noncomputable def ec7940_1121_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 262169) ec7940_1121_1_41

@[reducible] noncomputable def ec7940_1121_1_78 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_56

@[reducible] noncomputable def ec7940_1121_1_79 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_56

@[reducible] noncomputable def ec7940_1121_1_80 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_51

@[reducible] noncomputable def ec7940_1121_1_81 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1121_1_39 p)

@[reducible] noncomputable def ec7940_1121_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_55

@[reducible] noncomputable def ec7940_1121_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_48

@[reducible] noncomputable def ec7940_1121_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1121_1_41

@[reducible] noncomputable def ec7940_1121_1_85 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_57

@[reducible] noncomputable def ec7940_1121_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec7940_1121_1_41

@[reducible] noncomputable def ec7940_1121_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_52

@[reducible] noncomputable def ec7940_1121_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 17180131353) ec7940_1121_1_41

@[reducible] noncomputable def ec7940_1121_1_89 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1121_1_59

@[reducible] noncomputable def ec7940_1121_1_91 :
    Nat :=
  ec7940_1121_1_79 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_93 :
    Nat :=
  ec7940_1121_1_70 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_94 :
    Nat :=
  ec7940_1121_1_83 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_96 :
    Nat :=
  ec7940_1121_1_87 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_97 :
    Nat :=
  ec7940_1121_1_64 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_98 :
    Nat :=
  ec7940_1121_1_78 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_99 :
    Nat :=
  ec7940_1121_1_73 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_100 :
    Nat :=
  ec7940_1121_1_60 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_101 :
    Nat :=
  ec7940_1121_1_67 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1121_1_49

@[reducible] noncomputable def ec7940_1121_1_104 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec7940_1121_1_58

@[reducible] noncomputable def ec7940_1121_1_105 :
    Nat :=
  ec7940_1121_1_74 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_106 :
    Nat :=
  ec7940_1121_1_85 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_107 :
    Nat :=
  ec7940_1121_1_71 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_108 :
    Nat :=
  ec7940_1121_1_63 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_109 :
    Nat :=
  ec7940_1121_1_80 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_111 :
    Nat :=
  ec7940_1121_1_82 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_112 :
    Nat :=
  ec7940_1121_1_72 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_113 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1121_1_57 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1121_1_57

@[reducible] noncomputable def ec7940_1121_1_114 :
    Nat :=
  ec7940_1121_1_68 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_115 :
    Nat :=
  ec7940_1121_1_46 ec7940_1121_1_4

@[reducible] noncomputable def ec7940_1121_1_116 :
    Nat :=
  ec7940_1121_1_69 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_117 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1121_1_76 p)

@[reducible] noncomputable def ec7940_1121_1_118 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8589934592) (ec7940_1121_1_81 p)

@[reducible] noncomputable def ec7940_1121_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1121_1_62

@[reducible] noncomputable def ec7940_1121_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1121_1_102

@[reducible] noncomputable def ec7940_1121_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1121_1_102

@[reducible] noncomputable def ec7940_1121_1_122 :
    Nat :=
  ec7940_1121_1_120 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_123 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 138504105361408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 138504105361408) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 138504105361408) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 138504105361408))

@[reducible] noncomputable def ec7940_1121_1_124 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec7940_1121_1_125 :
    Nat :=
  ec7940_1121_1_63 ec7940_1121_1_6

@[reducible] noncomputable def ec7940_1121_1_126 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1121_1_97

@[reducible] noncomputable def ec7940_1121_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec7940_1121_1_128 :
    Nat :=
  ec7940_1121_1_79 ec7940_1121_1_5

@[reducible] noncomputable def ec7940_1121_1_129 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec7940_1121_1_130 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec7940_1121_1_101

@[reducible] noncomputable def ec7940_1121_1_131 :
    Nat :=
  ec7940_1121_1_83 ec7940_1121_1_15

@[reducible] noncomputable def ec7940_1121_1_132 :
    Nat :=
  Nat.mul (nat_lit 262169) ec7940_1121_1_93

@[reducible] noncomputable def ec7940_1121_1_133 :
    Nat :=
  ec7940_1121_1_78 ec7940_1121_1_5

@[reducible] noncomputable def ec7940_1121_1_134 :
    Nat :=
  ec7940_1121_1_80 ec7940_1121_1_16

@[reducible] noncomputable def ec7940_1121_1_135 :
    Nat :=
  ec7940_1121_1_85 ec7940_1121_1_3

@[reducible] noncomputable def ec7940_1121_1_136 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec7940_1121_1_93

@[reducible] noncomputable def ec7940_1121_1_137 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1121_1_94

@[reducible] noncomputable def ec7940_1121_1_138 :
    Nat :=
  ec7940_1121_1_60 ec7940_1121_1_14

@[reducible] noncomputable def ec7940_1121_1_139 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec7940_1121_1_140 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 107375231076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 107375231076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 107375231076) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 107375231076))

@[reducible] noncomputable def ec7940_1121_1_141 :
    Nat :=
  ec7940_1121_1_73 ec7940_1121_1_2

@[reducible] noncomputable def ec7940_1121_1_142 :
    Nat :=
  ec7940_1121_1_69 ec7940_1121_1_3

@[reducible] noncomputable def ec7940_1121_1_143 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4456852))

@[reducible] noncomputable def ec7940_1121_1_144 :
    Nat :=
  ec7940_1121_1_72 ec7940_1121_1_6

@[reducible] noncomputable def ec7940_1121_1_145 :
    Nat :=
  ec7940_1121_1_121 (nat_lit 1)

@[reducible] noncomputable def ec7940_1121_1_146 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1121_1_106

@[reducible] noncomputable def ec7940_1121_1_147 :
    Nat :=
  ec7940_1121_1_71 ec7940_1121_1_1

@[reducible] noncomputable def ec7940_1121_1_148 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73015558244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73015558244) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73015558244) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73015558244))

@[reducible] noncomputable def ec7940_1121_1_149 :
    Nat :=
  ec7940_1121_1_74 ec7940_1121_1_15

@[reducible] noncomputable def ec7940_1121_1_150 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec7940_1121_1_151 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1121_1_116

@[reducible] noncomputable def ec7940_1121_1_152 :
    Nat :=
  ec7940_1121_1_64 ec7940_1121_1_14

@[reducible] noncomputable def ec7940_1121_1_153 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1121_1_101

@[reducible] noncomputable def ec7940_1121_1_154 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1121_1_105

@[reducible] noncomputable def ec7940_1121_1_155 :
    Nat :=
  Nat.mul (nat_lit 20493) ec7940_1121_1_96

@[reducible] noncomputable def ec7940_1121_1_156 :
    Nat :=
  ec7940_1121_1_87 ec7940_1121_1_2

@[reducible] noncomputable def ec7940_1121_1_157 :
    Nat :=
  ec7940_1121_1_82 ec7940_1121_1_1

@[reducible] noncomputable def ec7940_1121_1_158 :
    Nat :=
  ec7940_1121_1_67 ec7940_1121_1_16

@[reducible] noncomputable def ec7940_1121_1_159 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec7940_1121_1_160 :
    Nat :=
  Nat.mul (nat_lit 262169) ec7940_1121_1_91

@[reducible] noncomputable def ec7940_1121_1_161 :
    Nat :=
  Nat.mul (nat_lit 17180131353) ec7940_1121_1_112

@[reducible] noncomputable def ec7940_1121_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1179748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1179748) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1179748) (nat_lit 1) ec7940_1121_1_41 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1179748))

@[reducible] noncomputable def ec7940_1121_1_163 :
    Nat :=
  ec7940_1121_1_68 ec7940_1121_1_12

@[reducible] noncomputable def ec7940_1121_1_164 :
    Nat :=
  Nat.mul (nat_lit 17180131353) ec7940_1121_1_94

@[reducible] noncomputable def ec7940_1121_1_165 :
    Nat :=
  ec7940_1121_1_70 ec7940_1121_1_12

@[reducible] noncomputable def ec7940_1121_1_166 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1121_1_111

@[reducible] noncomputable def ec7940_1121_1_167 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1121_1_119

@[reducible] noncomputable def ec7940_1121_1_168 :
    Nat → Nat :=
  Nat.add ec7940_1121_1_151

@[reducible] noncomputable def ec7940_1121_1_169 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec7940_1121_1_89

@[reducible] noncomputable def ec7940_1121_1_171 :
    Nat :=
  Nat.mul (nat_lit 12800) ec7940_1121_1_141

@[reducible] noncomputable def ec7940_1121_1_172 :
    Nat :=
  ec7940_1121_1_82 ec7940_1121_1_23

@[reducible] noncomputable def ec7940_1121_1_173 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1121_1_147

@[reducible] noncomputable def ec7940_1121_1_174 :
    Nat :=
  ec7940_1121_1_78 ec7940_1121_1_26

@[reducible] noncomputable def ec7940_1121_1_175 :
    Nat :=
  ec7940_1121_1_121 ec7940_1121_1_11

@[reducible] noncomputable def ec7940_1121_1_176 :
    Nat :=
  Nat.mul (nat_lit 61479) ec7940_1121_1_145

@[reducible] noncomputable def ec7940_1121_1_177 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1121_1_145

@[reducible] noncomputable def ec7940_1121_1_178 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1121_1_156

@[reducible] noncomputable def ec7940_1121_1_179 :
    Nat :=
  ec7940_1121_1_83 ec7940_1121_1_34

@[reducible] noncomputable def ec7940_1121_1_180 :
    Nat :=
  Nat.mul (nat_lit 8589934592) ec7940_1121_1_149

@[reducible] noncomputable def ec7940_1121_1_181 :
    Nat :=
  ec7940_1121_1_69 ec7940_1121_1_25

@[reducible] noncomputable def ec7940_1121_1_182 :
    Nat :=
  ec7940_1121_1_71 ec7940_1121_1_23

@[reducible] noncomputable def ec7940_1121_1_183 :
    Nat :=
  ec7940_1121_1_60 ec7940_1121_1_24

@[reducible] noncomputable def ec7940_1121_1_184 :
    Nat :=
  ec7940_1121_1_72 ec7940_1121_1_32

@[reducible] noncomputable def ec7940_1121_1_185 :
    Nat :=
  Nat.mul (nat_lit 16384) ec7940_1121_1_133

@[reducible] noncomputable def ec7940_1121_1_186 :
    Nat :=
  ec7940_1121_1_74 ec7940_1121_1_34

@[reducible] noncomputable def ec7940_1121_1_187 :
    Nat :=
  ec7940_1121_1_67 ec7940_1121_1_33

@[reducible] noncomputable def ec7940_1121_1_188 :
    Nat :=
  ec7940_1121_1_120 ec7940_1121_1_11

@[reducible] noncomputable def ec7940_1121_1_189 :
    Nat :=
  Nat.mul (nat_lit 8) ec7940_1121_1_125

@[reducible] noncomputable def ec7940_1121_1_190 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1121_1_138

@[reducible] noncomputable def ec7940_1121_1_191 :
    Nat :=
  Nat.mul (nat_lit 65536) ec7940_1121_1_163

@[reducible] noncomputable def ec7940_1121_1_192 :
    Nat :=
  ec7940_1121_1_64 ec7940_1121_1_24

@[reducible] noncomputable def ec7940_1121_1_193 :
    Nat :=
  ec7940_1121_1_70 ec7940_1121_1_29

@[reducible] noncomputable def ec7940_1121_1_194 :
    Nat :=
  ec7940_1121_1_87 ec7940_1121_1_31

@[reducible] noncomputable def ec7940_1121_1_195 :
    Nat :=
  ec7940_1121_1_73 ec7940_1121_1_31

@[reducible] noncomputable def ec7940_1121_1_196 :
    Nat :=
  ec7940_1121_1_63 ec7940_1121_1_32

@[reducible] noncomputable def ec7940_1121_1_197 :
    Nat :=
  ec7940_1121_1_80 ec7940_1121_1_33

@[reducible] noncomputable def ec7940_1121_1_198 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1121_1_135

@[reducible] noncomputable def ec7940_1121_1_199 :
    Nat :=
  ec7940_1121_1_68 ec7940_1121_1_29

@[reducible] noncomputable def ec7940_1121_1_200 :
    Nat :=
  ec7940_1121_1_85 ec7940_1121_1_25

@[reducible] noncomputable def ec7940_1121_1_201 :
    Nat :=
  ec7940_1121_1_79 ec7940_1121_1_26

@[reducible] noncomputable def ec7940_1121_1_202 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 25829866202879)) ec7940_1121_1_137

@[reducible] noncomputable def ec7940_1121_1_203 :
    Nat :=
  Nat.mul (nat_lit 65536) ec7940_1121_1_197

@[reducible] noncomputable def ec7940_1121_1_204 :
    Nat :=
  Nat.mul (nat_lit 594) ec7940_1121_1_172

@[reducible] noncomputable def ec7940_1121_1_205 :
    Nat :=
  ec7940_1121_1_121 ec7940_1121_1_27

@[reducible] noncomputable def ec7940_1121_1_206 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1121_1_179

@[reducible] noncomputable def ec7940_1121_1_207 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1121_1_182

@[reducible] noncomputable def ec7940_1121_1_208 :
    Nat :=
  Nat.mul (nat_lit 16384) ec7940_1121_1_199

@[reducible] noncomputable def ec7940_1121_1_209 :
    Nat :=
  ec7940_1121_1_120 ec7940_1121_1_27

@[reducible] noncomputable def ec7940_1121_1_210 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1121_1_200

@[reducible] noncomputable def ec7940_1121_1_211 :
    Nat :=
  Nat.mul (nat_lit 1073741824) ec7940_1121_1_196

@[reducible] noncomputable def ec7940_1121_1_213 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1121_1_205

@[reducible] noncomputable def ec7940_1121_1_214 :
    Nat :=
  ec7940_1121_1_120 ec7940_1121_1_49

@[reducible] noncomputable def ec7940_1121_1_215 :
    Nat :=
  ec7940_1121_1_121 ec7940_1121_1_49

@[reducible] noncomputable def ec7940_1121_1_216 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1121_1_209

@[reducible] noncomputable def ec7940_1121_1_217 :
    Nat :=
  Nat.add ec7940_1121_1_104 ec7940_1121_1_115

@[reducible] noncomputable def ec7940_1121_1_218 :
    Nat :=
  Nat.mul (nat_lit 6400) ec7940_1121_1_214

@[reducible] noncomputable def ec7940_1121_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1121_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec7940_1121_1_1 ec7940_1121_1_18 ec7940_1121_1_129

@[reducible] noncomputable def ec7940_1121_1_220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1121_1_11) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1121_1_11 ec7940_1121_1_19 ec7940_1121_1_159

@[reducible] noncomputable def ec7940_1121_1_221 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1121_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec7940_1121_1_2 ec7940_1121_1_18 ec7940_1121_1_124

@[reducible] noncomputable def ec7940_1121_1_222 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec7940_1121_1_223 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1121_1_222

@[reducible] noncomputable def ec7940_1121_1_224 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @HPow.hPow Real Nat Real (@instHPow Real Nat (@NPow.toPow Real (@Monoid.toNPow Real Real.instMonoid))) (ec7940_1121_1_39 p) ec7940_1121_1_28

@[reducible] noncomputable def ec7940_1121_1_225 :
    Nat :=
  Nat.add ec7940_1121_1_134 ec7940_1121_1_153

@[reducible] noncomputable def ec7940_1121_1_226 :
    Nat :=
  Nat.add ec7940_1121_1_158 ec7940_1121_1_130

@[reducible] noncomputable def ec7940_1121_1_227 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 138504105361408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 138504105361408) ec7940_1121_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 138504105361408) ec7940_1121_1_15 (ec7940_1121_1_81 p) ec7940_1121_1_123

@[reducible] noncomputable def ec7940_1121_1_228 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1121_1_224 p)

@[reducible] noncomputable def ec7940_1121_1_230 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1121_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec7940_1121_1_4 ec7940_1121_1_62 ec7940_1121_1_127

@[reducible] noncomputable def ec7940_1121_1_231 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 107375231076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 107375231076) ec7940_1121_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 107375231076) ec7940_1121_1_6 (ec7940_1121_1_81 p) ec7940_1121_1_140

@[reducible] noncomputable def ec7940_1121_1_232 :
    Nat :=
  Nat.add ec7940_1121_1_126 ec7940_1121_1_190

@[reducible] noncomputable def ec7940_1121_1_233 :
    Nat :=
  Nat.add ec7940_1121_1_181 ec7940_1121_1_135

@[reducible] noncomputable def ec7940_1121_1_234 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1121_1_224 p)

@[reducible] noncomputable def ec7940_1121_1_235 :
    Nat :=
  Nat.add ec7940_1121_1_193 ec7940_1121_1_136

@[reducible] noncomputable def ec7940_1121_1_236 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec7940_1121_1_224 p)

@[reducible] noncomputable def ec7940_1121_1_237 :
    Nat :=
  ec7940_1121_1_168 ec7940_1121_1_198

@[reducible] noncomputable def ec7940_1121_1_238 :
    Nat :=
  Nat.add ec7940_1121_1_180 ec7940_1121_1_164

@[reducible] noncomputable def ec7940_1121_1_239 :
    Nat :=
  Nat.add ec7940_1121_1_155 ec7940_1121_1_171

@[reducible] noncomputable def ec7940_1121_1_240 :
    Nat :=
  Nat.add ec7940_1121_1_152 ec7940_1121_1_183

@[reducible] noncomputable def ec7940_1121_1_241 :
    Nat :=
  Nat.add ec7940_1121_1_185 ec7940_1121_1_160

@[reducible] noncomputable def ec7940_1121_1_242 :
    Nat :=
  Nat.add ec7940_1121_1_186 ec7940_1121_1_131

@[reducible] noncomputable def ec7940_1121_1_243 :
    Nat :=
  Nat.add ec7940_1121_1_142 ec7940_1121_1_200

@[reducible] noncomputable def ec7940_1121_1_244 :
    Nat :=
  Nat.add ec7940_1121_1_174 ec7940_1121_1_128

@[reducible] noncomputable def ec7940_1121_1_245 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1121_1_228 p)

@[reducible] noncomputable def ec7940_1121_1_246 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1121_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec7940_1121_1_3 ec7940_1121_1_119 ec7940_1121_1_139

@[reducible] noncomputable def ec7940_1121_1_247 :
    Nat :=
  Nat.add ec7940_1121_1_211 ec7940_1121_1_161

@[reducible] noncomputable def ec7940_1121_1_248 :
    Nat :=
  Nat.add ec7940_1121_1_178 ec7940_1121_1_195

@[reducible] noncomputable def ec7940_1121_1_249 :
    Nat :=
  Nat.add ec7940_1121_1_189 ec7940_1121_1_184

@[reducible] noncomputable def ec7940_1121_1_250 :
    Nat :=
  Nat.add ec7940_1121_1_208 ec7940_1121_1_132

@[reducible] noncomputable def ec7940_1121_1_251 :
    Nat :=
  Nat.add ec7940_1121_1_166 ec7940_1121_1_207

@[reducible] noncomputable def ec7940_1121_1_252 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1073741824) (ec7940_1121_1_234 p)

@[reducible] noncomputable def ec7940_1121_1_253 :
    Nat :=
  Nat.add ec7940_1121_1_154 ec7940_1121_1_206

@[reducible] noncomputable def ec7940_1121_1_254 :
    Nat :=
  ec7940_1121_1_168 ec7940_1121_1_210

@[reducible] noncomputable def ec7940_1121_1_255 :
    Nat :=
  ec7940_1121_1_9 ec7940_1121_1_240

@[reducible] noncomputable def ec7940_1121_1_256 :
    Nat :=
  ec7940_1121_1_7 ec7940_1121_1_244

@[reducible] noncomputable def ec7940_1121_1_257 :
    Nat :=
  ec7940_1121_1_13 ec7940_1121_1_243

@[reducible] noncomputable def ec7940_1121_1_258 :
    Nat :=
  ec7940_1121_1_13 ec7940_1121_1_238

@[reducible] noncomputable def ec7940_1121_1_259 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2199023255551)) ec7940_1121_1_242

@[reducible] noncomputable def ec7940_1121_1_260 :
    Nat :=
  ec7940_1121_1_13 ec7940_1121_1_233

@[reducible] noncomputable def ec7940_1121_1_261 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16384) (ec7940_1121_1_245 p)

@[reducible] noncomputable def ec7940_1121_1_262 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec7940_1121_1_239

@[reducible] noncomputable def ec7940_1121_1_263 :
    Nat :=
  Nat.add ec7940_1121_1_204 ec7940_1121_1_173

@[reducible] noncomputable def ec7940_1121_1_264 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec7940_1121_1_251

@[reducible] noncomputable def ec7940_1121_1_265 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec7940_1121_1_248

@[reducible] noncomputable def ec7940_1121_1_266 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 8589934591)) ec7940_1121_1_253

@[reducible] noncomputable def ec7940_1121_1_267 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1073741823)) ec7940_1121_1_249

@[reducible] noncomputable def ec7940_1121_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1121_1_31) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec7940_1121_1_31 ec7940_1121_1_21 ec7940_1121_1_221

@[reducible] noncomputable def ec7940_1121_1_270 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1121_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1121_1_27 ec7940_1121_1_20 ec7940_1121_1_220

@[reducible] noncomputable def ec7940_1121_1_271 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1121_1_35 ec7940_1121_1_230

@[reducible] noncomputable def ec7940_1121_1_274 :
    Nat :=
  Nat.add ec7940_1121_1_177 ec7940_1121_1_216

@[reducible] noncomputable def ec7940_1121_1_275 :
    Nat :=
  ec7940_1121_1_9 ec7940_1121_1_263

@[reducible] noncomputable def ec7940_1121_1_276 :
    Nat :=
  Nat.add ec7940_1121_1_176 ec7940_1121_1_218

@[reducible] noncomputable def ec7940_1121_1_277 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec7940_1121_1_274

@[reducible] noncomputable def ec7940_1121_1_278 :
    Nat :=
  Nat.add ec7940_1121_1_213 ec7940_1121_1_215

@[reducible] noncomputable def ec7940_1121_1_279 :
    Nat :=
  ec7940_1121_1_9 ec7940_1121_1_276

@[reducible] noncomputable def ec7940_1121_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1121_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec7940_1121_1_14 ec7940_1121_1_222 ec7940_1121_1_150

@[reducible] noncomputable def ec7940_1121_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1121_1_25) :=
  ec7940_1121_1_50 ec7940_1121_1_19 ec7940_1121_1_246

@[reducible] noncomputable def ec7940_1121_1_282 :
    Nat :=
  Nat.add ec7940_1121_1_191 ec7940_1121_1_235

@[reducible] noncomputable def ec7940_1121_1_283 :
    Nat :=
  Nat.add ec7940_1121_1_203 ec7940_1121_1_226

@[reducible] noncomputable def ec7940_1121_1_284 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 138504105361408) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 138504105361408) ec7940_1121_1_34) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 138504105361408) ec7940_1121_1_34 (ec7940_1121_1_76 p) (ec7940_1121_1_227 p)

@[reducible] noncomputable def ec7940_1121_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1121_1_52 ec7940_1121_1_268

@[reducible] noncomputable def ec7940_1121_1_290 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) ec7940_1121_1_16) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) ec7940_1121_1_16 (ec7940_1121_1_228 p) ec7940_1121_1_143

@[reducible] noncomputable def ec7940_1121_1_292 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1121_1_25) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_50 (ec7940_1121_1_76 p) ec7940_1121_1_246

@[reducible] noncomputable def ec7940_1121_1_294 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73015558244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73015558244) ec7940_1121_1_12) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73015558244) ec7940_1121_1_12 (ec7940_1121_1_234 p) ec7940_1121_1_148

@[reducible] noncomputable def ec7940_1121_1_296 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1179748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1179748) ec7940_1121_1_5) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1179748) ec7940_1121_1_5 (ec7940_1121_1_245 p) ec7940_1121_1_162

@[reducible] noncomputable def ec7940_1121_1_297 :
    Nat :=
  ec7940_1121_1_7 ec7940_1121_1_282

@[reducible] noncomputable def ec7940_1121_1_298 :
    Nat :=
  Nat.add ec7940_1121_1_202 ec7940_1121_1_259

@[reducible] noncomputable def ec7940_1121_1_299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1121_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1121_1_49 ec7940_1121_1_21 ec7940_1121_1_270

@[reducible] noncomputable def ec7940_1121_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec7940_1121_1_113 ec7940_1121_1_281

@[reducible] noncomputable def ec7940_1121_1_307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1121_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec7940_1121_1_23 ec7940_1121_1_222 ec7940_1121_1_219

@[reducible] noncomputable def ec7940_1121_1_310 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 138504105361408) ec7940_1121_1_48 (ec7940_1121_1_284 p)

@[reducible] noncomputable def ec7940_1121_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1121_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec7940_1121_1_24 ec7940_1121_1_20 ec7940_1121_1_280

@[reducible] noncomputable def ec7940_1121_1_315 :
    Nat :=
  Nat.add ec7940_1121_1_278 ec7940_1121_1_188

@[reducible] noncomputable def ec7940_1121_1_323 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1121_1_113 (ec7940_1121_1_292 p)

@[reducible] noncomputable def ec7940_1121_1_327 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec7940_1121_1_315

@[reducible] noncomputable def ec7940_1121_1_331 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1121_1_102 ec7940_1121_1_299

@[reducible] noncomputable def ec7940_1121_1_336 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 107375231076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 107375231076) ec7940_1121_1_32) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 107375231076) ec7940_1121_1_32 (ec7940_1121_1_234 p) (ec7940_1121_1_231 p)

@[reducible] noncomputable def ec7940_1121_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1121_1_55 ec7940_1121_1_307

@[reducible] noncomputable def ec7940_1121_1_342 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1121_1_53 ec7940_1121_1_313

@[reducible] noncomputable def ec7940_1121_1_354 :
    Nat :=
  Nat.add ec7940_1121_1_258 ec7940_1121_1_266

@[reducible] noncomputable def ec7940_1121_1_358 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 107375231076) ec7940_1121_1_54 (ec7940_1121_1_336 p)

@[reducible] noncomputable def ec7940_1121_1_362 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73015558244) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73015558244) ec7940_1121_1_29) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73015558244) ec7940_1121_1_29 (ec7940_1121_1_224 p) (ec7940_1121_1_294 p)

@[reducible] noncomputable def ec7940_1121_1_363 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1179748) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1179748) ec7940_1121_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1179748) ec7940_1121_1_26 (ec7940_1121_1_224 p) (ec7940_1121_1_296 p)

@[reducible] noncomputable def ec7940_1121_1_364 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4456852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4456852) ec7940_1121_1_33) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4456852) ec7940_1121_1_33 (ec7940_1121_1_245 p) (ec7940_1121_1_290 p)

@[reducible] noncomputable def ec7940_1121_1_369 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73015558244) ec7940_1121_1_47 (ec7940_1121_1_362 p)

@[reducible] noncomputable def ec7940_1121_1_373 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1179748) ec7940_1121_1_56 (ec7940_1121_1_363 p)

@[reducible] noncomputable def ec7940_1121_1_385 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4456852) ec7940_1121_1_51 (ec7940_1121_1_364 p)

@[reducible] noncomputable def ec7940_1121_1_390 :
    Nat :=
  Nat.add ec7940_1121_1_279 ec7940_1121_1_327

@[reducible] noncomputable def ec7940_1147_1_3 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1147_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_8 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1147_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_10 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_12 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_7

@[reducible] noncomputable def ec7940_1147_1_17 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @Fintype.card (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.C p) (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.finite p)

@[reducible] noncomputable def ec7940_1147_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_9

@[reducible] noncomputable def ec7940_1147_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1147_1_5

@[reducible] noncomputable def ec7940_1147_1_22 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1147_1_21

@[reducible] noncomputable def ec7940_1147_1_23 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_6 (ec7940_1147_1_8 p)

@[reducible] noncomputable def ec7940_1147_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1147_1_10

@[reducible] noncomputable def ec7940_1147_1_27 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1147_1_21

@[reducible] noncomputable def ec7940_1147_1_28 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_6 (ec7940_1147_1_3 p)

@[reducible] noncomputable def ec7940_1147_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_18

@[reducible] noncomputable def ec7940_1147_1_30 :
    Nat :=
  ec7940_1147_1_27 (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_31 :
    Nat :=
  ec7940_1147_1_22 (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_14

@[reducible] noncomputable def ec7940_1147_1_35 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_23 p)

@[reducible] noncomputable def ec7940_1147_1_36 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_28 p)

@[reducible] noncomputable def ec7940_1147_1_37 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_6 (ec7940_1147_1_17 p)

@[reducible] noncomputable def ec7940_1147_1_38 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1147_1_30

@[reducible] noncomputable def ec7940_1147_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_32

@[reducible] noncomputable def ec7940_1147_1_40 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec7940_1147_1_31

@[reducible] noncomputable def ec7940_1147_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_29

@[reducible] noncomputable def ec7940_1147_1_42 :
    Nat :=
  ec7940_1147_1_27 ec7940_1147_1_5

@[reducible] noncomputable def ec7940_1147_1_43 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_37 p)

@[reducible] noncomputable def ec7940_1147_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1147_1_33

@[reducible] noncomputable def ec7940_1147_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_41

@[reducible] noncomputable def ec7940_1147_1_46 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec7940_1147_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec7940_1147_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_39

@[reducible] noncomputable def ec7940_1147_1_50 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) (nat_lit 1) ec7940_1147_1_24 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1331084))

@[reducible] noncomputable def ec7940_1147_1_51 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec7940_1147_1_38

@[reducible] noncomputable def ec7940_1147_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_47

@[reducible] noncomputable def ec7940_1147_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_45

@[reducible] noncomputable def ec7940_1147_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_54

@[reducible] noncomputable def ec7940_1147_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_55

@[reducible] noncomputable def ec7940_1147_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1147_1_57

@[reducible] noncomputable def ec7940_1147_1_59 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1147_1_57

@[reducible] noncomputable def ec7940_1147_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_56

@[reducible] noncomputable def ec7940_1147_1_62 :
    Nat :=
  ec7940_1147_1_59 (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_63 :
    Nat :=
  ec7940_1147_1_58 (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_64 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_52 (ec7940_1147_1_23 p)

@[reducible] noncomputable def ec7940_1147_1_65 :
    Nat :=
  Nat.add ec7940_1147_1_40 ec7940_1147_1_42

@[reducible] noncomputable def ec7940_1147_1_66 :
    Nat :=
  ec7940_1147_1_58 ec7940_1147_1_9

@[reducible] noncomputable def ec7940_1147_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_61

@[reducible] noncomputable def ec7940_1147_1_68 :
    Nat :=
  ec7940_1147_1_59 ec7940_1147_1_9

@[reducible] noncomputable def ec7940_1147_1_70 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_7 ec7940_1147_1_12 ec7940_1147_1_50

@[reducible] noncomputable def ec7940_1147_1_71 :
    Nat :=
  ec7940_1147_1_58 ec7940_1147_1_18

@[reducible] noncomputable def ec7940_1147_1_72 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec7940_1147_1_73 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_67

@[reducible] noncomputable def ec7940_1147_1_74 :
    Nat :=
  ec7940_1147_1_59 ec7940_1147_1_18

@[reducible] noncomputable def ec7940_1147_1_75 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_1147_1_72

@[reducible] noncomputable def ec7940_1147_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_73

@[reducible] noncomputable def ec7940_1147_1_77 :
    Nat :=
  ec7940_1147_1_58 ec7940_1147_1_29

@[reducible] noncomputable def ec7940_1147_1_78 :
    Nat :=
  ec7940_1147_1_59 ec7940_1147_1_29

@[reducible] noncomputable def ec7940_1147_1_79 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_64 p ec7940_1147_1_16

@[reducible] noncomputable def ec7940_1147_1_80 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_64 p ec7940_1147_1_19

@[reducible] noncomputable def ec7940_1147_1_81 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1147_1_80 p)

@[reducible] noncomputable def ec7940_1147_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1147_1_76

@[reducible] noncomputable def ec7940_1147_1_83 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1147_1_76

@[reducible] noncomputable def ec7940_1147_1_84 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1147_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec7940_1147_1_5 ec7940_1147_1_33 ec7940_1147_1_46

@[reducible] noncomputable def ec7940_1147_1_86 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1147_1_79 p)

@[reducible] noncomputable def ec7940_1147_1_88 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1147_1_52 (ec7940_1147_1_37 p) ec7940_1147_1_20

@[reducible] noncomputable def ec7940_1147_1_89 :
    Nat :=
  ec7940_1147_1_59 ec7940_1147_1_41

@[reducible] noncomputable def ec7940_1147_1_90 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_80 p)

@[reducible] noncomputable def ec7940_1147_1_91 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_79 p)

@[reducible] noncomputable def ec7940_1147_1_92 :
    Nat :=
  ec7940_1147_1_82 (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_93 :
    Nat :=
  ec7940_1147_1_83 (nat_lit 1)

@[reducible] noncomputable def ec7940_1147_1_94 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_86 p)

@[reducible] noncomputable def ec7940_1147_1_95 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_81 p)

@[reducible] noncomputable def ec7940_1147_1_96 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1147_1_93

@[reducible] noncomputable def ec7940_1147_1_97 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_7

@[reducible] noncomputable def ec7940_1147_1_98 :
    Nat :=
  ec7940_1147_1_59 ec7940_1147_1_45

@[reducible] noncomputable def ec7940_1147_1_99 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_7

@[reducible] noncomputable def ec7940_1147_1_100 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1147_1_92

@[reducible] noncomputable def ec7940_1147_1_101 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_88 p)

@[reducible] noncomputable def ec7940_1147_1_102 :
    Nat :=
  ec7940_1147_1_58 ec7940_1147_1_45

@[reducible] noncomputable def ec7940_1147_1_103 :
    Nat :=
  ec7940_1147_1_58 ec7940_1147_1_55

@[reducible] noncomputable def ec7940_1147_1_104 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_14

@[reducible] noncomputable def ec7940_1147_1_105 :
    Nat :=
  ec7940_1147_1_59 ec7940_1147_1_55

@[reducible] noncomputable def ec7940_1147_1_106 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_14

@[reducible] noncomputable def ec7940_1147_1_107 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 86870)) ec7940_1147_1_96

@[reducible] noncomputable def ec7940_1147_1_108 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) (nat_lit 1) (ec7940_1147_1_94 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40))

@[reducible] noncomputable def ec7940_1147_1_110 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_32

@[reducible] noncomputable def ec7940_1147_1_111 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_32

@[reducible] noncomputable def ec7940_1147_1_112 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1147_1_21 ec7940_1147_1_84

@[reducible] noncomputable def ec7940_1147_1_113 :
    Nat :=
  Nat.mul (nat_lit 594) ec7940_1147_1_104

@[reducible] noncomputable def ec7940_1147_1_114 :
    Nat :=
  Nat.mul (nat_lit 1) ec7940_1147_1_106

@[reducible] noncomputable def ec7940_1147_1_116 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1147_1_106

@[reducible] noncomputable def ec7940_1147_1_117 :
    Nat :=
  Nat.mul (nat_lit 2) ec7940_1147_1_103

@[reducible] noncomputable def ec7940_1147_1_119 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddCommMonoidWithOne.toAddMonoidWithOne Real (@NonAssocSemiring.toAddCommMonoidWithOne Real (@Semiring.toNonAssocSemiring Real Real.semiring)))) (@HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@NPow.toPow Nat (@Monoid.toNPow Nat Nat.instMonoid))) (ec7940_1147_1_17 p) ec7940_1147_1_20)

@[reducible] noncomputable def ec7940_1147_1_120 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1147_1_110

@[reducible] noncomputable def ec7940_1147_1_121 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_39

@[reducible] noncomputable def ec7940_1147_1_122 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_39

@[reducible] noncomputable def ec7940_1147_1_123 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1147_1_119 p)

@[reducible] noncomputable def ec7940_1147_1_124 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_47

@[reducible] noncomputable def ec7940_1147_1_125 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_47

@[reducible] noncomputable def ec7940_1147_1_126 :
    Nat :=
  Nat.mul (nat_lit 8) ec7940_1147_1_124

@[reducible] noncomputable def ec7940_1147_1_127 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_54

@[reducible] noncomputable def ec7940_1147_1_128 :
    Nat :=
  Nat.mul (nat_lit 4) ec7940_1147_1_125

@[reducible] noncomputable def ec7940_1147_1_129 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_54

@[reducible] noncomputable def ec7940_1147_1_130 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_56

@[reducible] noncomputable def ec7940_1147_1_131 :
    Nat :=
  Nat.add ec7940_1147_1_62 ec7940_1147_1_71

@[reducible] noncomputable def ec7940_1147_1_132 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_56

@[reducible] noncomputable def ec7940_1147_1_133 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1147_1_130

@[reducible] noncomputable def ec7940_1147_1_134 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_61

@[reducible] noncomputable def ec7940_1147_1_135 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_61

@[reducible] noncomputable def ec7940_1147_1_136 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1147_1_132

@[reducible] noncomputable def ec7940_1147_1_137 :
    Nat :=
  ec7940_1147_1_4 ec7940_1147_1_131

@[reducible] noncomputable def ec7940_1147_1_138 :
    Nat :=
  Nat.add ec7940_1147_1_78 ec7940_1147_1_66

@[reducible] noncomputable def ec7940_1147_1_139 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_67

@[reducible] noncomputable def ec7940_1147_1_140 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_67

@[reducible] noncomputable def ec7940_1147_1_141 :
    Nat :=
  ec7940_1147_1_83 ec7940_1147_1_73

@[reducible] noncomputable def ec7940_1147_1_142 :
    Nat :=
  ec7940_1147_1_82 ec7940_1147_1_73

@[reducible] noncomputable def ec7940_1147_1_143 :
    Nat :=
  Nat.add ec7940_1147_1_105 ec7940_1147_1_63

@[reducible] noncomputable def ec7940_1147_1_144 :
    Nat :=
  Nat.add ec7940_1147_1_68 ec7940_1147_1_102

@[reducible] noncomputable def ec7940_1147_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_14 ec7940_1147_1_72 ec7940_1147_1_70

@[reducible] noncomputable def ec7940_1147_1_146 :
    Nat :=
  Nat.add ec7940_1147_1_89 ec7940_1147_1_77

@[reducible] noncomputable def ec7940_1147_1_147 :
    Nat :=
  ec7940_1147_1_4 ec7940_1147_1_143

@[reducible] noncomputable def ec7940_1147_1_148 :
    Nat :=
  Nat.add ec7940_1147_1_100 ec7940_1147_1_116

@[reducible] noncomputable def ec7940_1147_1_149 :
    Nat :=
  Nat.add ec7940_1147_1_98 ec7940_1147_1_117

@[reducible] noncomputable def ec7940_1147_1_150 :
    Nat :=
  Nat.add ec7940_1147_1_104 ec7940_1147_1_111

@[reducible] noncomputable def ec7940_1147_1_151 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_32 ec7940_1147_1_10 ec7940_1147_1_145

@[reducible] noncomputable def ec7940_1147_1_152 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1258)) ec7940_1147_1_148

@[reducible] noncomputable def ec7940_1147_1_153 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec7940_1147_1_150

@[reducible] noncomputable def ec7940_1147_1_154 :
    Nat :=
  Nat.add ec7940_1147_1_120 ec7940_1147_1_121

@[reducible] noncomputable def ec7940_1147_1_155 :
    Nat :=
  Nat.add ec7940_1147_1_129 ec7940_1147_1_114

@[reducible] noncomputable def ec7940_1147_1_156 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_9) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec7940_1147_1_9 (ec7940_1147_1_123 p) (ec7940_1147_1_108 p)

@[reducible] noncomputable def ec7940_1147_1_157 :
    Nat :=
  Nat.add ec7940_1147_1_99 ec7940_1147_1_140

@[reducible] noncomputable def ec7940_1147_1_158 :
    Nat :=
  Nat.add ec7940_1147_1_113 ec7940_1147_1_133

@[reducible] noncomputable def ec7940_1147_1_159 :
    Nat :=
  ec7940_1147_1_0 ec7940_1147_1_157

@[reducible] noncomputable def ec7940_1147_1_160 :
    Nat :=
  Nat.add ec7940_1147_1_127 ec7940_1147_1_128

@[reducible] noncomputable def ec7940_1147_1_161 :
    Nat :=
  Nat.add ec7940_1147_1_136 ec7940_1147_1_122

@[reducible] noncomputable def ec7940_1147_1_162 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_39) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_39 ec7940_1147_1_11 ec7940_1147_1_151

@[reducible] noncomputable def ec7940_1147_1_163 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 149)) ec7940_1147_1_158

@[reducible] noncomputable def ec7940_1147_1_164 :
    Nat :=
  ec7940_1147_1_0 ec7940_1147_1_161

@[reducible] noncomputable def ec7940_1147_1_165 :
    Nat :=
  ec7940_1147_1_2 ec7940_1147_1_160

@[reducible] noncomputable def ec7940_1147_1_166 :
    Nat :=
  Nat.add ec7940_1147_1_126 ec7940_1147_1_135

@[reducible] noncomputable def ec7940_1147_1_167 :
    Nat :=
  Nat.add ec7940_1147_1_142 ec7940_1147_1_125

@[reducible] noncomputable def ec7940_1147_1_168 :
    Nat :=
  ec7940_1147_1_2 ec7940_1147_1_166

@[reducible] noncomputable def ec7940_1147_1_169 :
    Nat :=
  ec7940_1147_1_0 ec7940_1147_1_167

@[reducible] noncomputable def ec7940_1147_1_171 :
    Nat :=
  Nat.add ec7940_1147_1_139 ec7940_1147_1_141

@[reducible] noncomputable def ec7940_1147_1_172 :
    Nat :=
  Nat.add ec7940_1147_1_137 ec7940_1147_1_146

@[reducible] noncomputable def ec7940_1147_1_173 :
    Nat :=
  ec7940_1147_1_0 ec7940_1147_1_171

@[reducible] noncomputable def ec7940_1147_1_174 :
    Nat :=
  Nat.add ec7940_1147_1_107 ec7940_1147_1_152

@[reducible] noncomputable def ec7940_1147_1_175 :
    Nat :=
  Nat.add ec7940_1147_1_154 ec7940_1147_1_97

@[reducible] noncomputable def ec7940_1147_1_176 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_47) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_47 (ec7940_1147_1_35 p) ec7940_1147_1_162

@[reducible] noncomputable def ec7940_1147_1_177 :
    Nat :=
  ec7940_1147_1_0 ec7940_1147_1_175

@[reducible] noncomputable def ec7940_1147_1_178 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_18) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec7940_1147_1_18 (ec7940_1147_1_79 p) (ec7940_1147_1_156 p)

@[reducible] noncomputable def ec7940_1147_1_179 :
    Nat :=
  Nat.add ec7940_1147_1_149 ec7940_1147_1_138

@[reducible] noncomputable def ec7940_1147_1_180 :
    Nat :=
  Nat.add ec7940_1147_1_134 ec7940_1147_1_155

@[reducible] noncomputable def ec7940_1147_1_181 :
    Nat :=
  ec7940_1147_1_2 ec7940_1147_1_180

@[reducible] noncomputable def ec7940_1147_1_182 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_29) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec7940_1147_1_29 (ec7940_1147_1_95 p) (ec7940_1147_1_178 p)

@[reducible] noncomputable def ec7940_1147_1_183 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_54) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_54 (ec7940_1147_1_91 p) (ec7940_1147_1_176 p)

@[reducible] noncomputable def ec7940_1147_1_184 :
    Nat :=
  Nat.add ec7940_1147_1_153 ec7940_1147_1_164

@[reducible] noncomputable def ec7940_1147_1_185 :
    Nat :=
  Nat.add ec7940_1147_1_147 ec7940_1147_1_172

@[reducible] noncomputable def ec7940_1147_1_186 :
    Nat :=
  Nat.add ec7940_1147_1_144 ec7940_1147_1_179

@[reducible] noncomputable def ec7940_1147_1_187 :
    Nat :=
  Nat.add ec7940_1147_1_168 ec7940_1147_1_159

@[reducible] noncomputable def ec7940_1147_1_188 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_56) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_56 ec7940_1147_1_13 (ec7940_1147_1_183 p)

@[reducible] noncomputable def ec7940_1147_1_189 :
    Nat :=
  Nat.add ec7940_1147_1_163 ec7940_1147_1_174

@[reducible] noncomputable def ec7940_1147_1_190 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_41) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec7940_1147_1_41 (ec7940_1147_1_80 p) (ec7940_1147_1_182 p)

@[reducible] noncomputable def ec7940_1147_1_191 :
    Nat :=
  Nat.add ec7940_1147_1_169 ec7940_1147_1_181

@[reducible] noncomputable def ec7940_1147_1_192 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_61) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_61 (ec7940_1147_1_90 p) (ec7940_1147_1_188 p)

@[reducible] noncomputable def ec7940_1147_1_193 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_45) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec7940_1147_1_45 (ec7940_1147_1_101 p) (ec7940_1147_1_190 p)

@[reducible] noncomputable def ec7940_1147_1_194 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_67) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_67 ec7940_1147_1_44 (ec7940_1147_1_192 p)

@[reducible] noncomputable def ec7940_1147_1_195 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) ec7940_1147_1_55) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) ec7940_1147_1_55 (ec7940_1147_1_43 p) (ec7940_1147_1_193 p)

@[reducible] noncomputable def ec7940_1147_1_196 :
    Nat :=
  Nat.add ec7940_1147_1_165 ec7940_1147_1_187

@[reducible] noncomputable def ec7940_1147_1_197 :
    Nat :=
  Nat.add ec7940_1147_1_177 ec7940_1147_1_184

@[reducible] noncomputable def ec7940_1147_1_198 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec7940_1147_1_57 (ec7940_1147_1_195 p)

@[reducible] noncomputable def ec7940_1147_1_206 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1331084) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1331084) ec7940_1147_1_73) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1331084) ec7940_1147_1_73 (ec7940_1147_1_36 p) (ec7940_1147_1_194 p)

@[reducible] noncomputable def ec7940_1147_1_207 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1331084) ec7940_1147_1_76 (ec7940_1147_1_206 p)

@[reducible] noncomputable def ec7940_1147_1_219 :
    Nat :=
  Nat.add ec7940_1147_1_173 ec7940_1147_1_191

@[reducible] noncomputable def ec7940_1147_1_221 :
    Nat :=
  Nat.add ec7940_1147_1_189 ec7940_1147_1_196

@[reducible] noncomputable def ec7940_1147_1_222 :
    Nat :=
  Nat.add ec7940_1147_1_197 ec7940_1147_1_219

@[reducible] noncomputable def ec7940_1180_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000012) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_4 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462231962624) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7551024) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_8 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_10 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1180_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097224) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7204548628) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097228) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_20 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_21 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_26 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_30 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_31 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000008) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_34 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1180_1_36 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1180_1_39 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_26

@[reducible] noncomputable def ec7940_1180_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1180_1_4

@[reducible] noncomputable def ec7940_1180_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097228) ec7940_1180_1_17

@[reducible] noncomputable def ec7940_1180_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_24

@[reducible] noncomputable def ec7940_1180_1_51 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462231962624) ec7940_1180_1_5

@[reducible] noncomputable def ec7940_1180_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1180_1_20

@[reducible] noncomputable def ec7940_1180_1_53 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000008) ec7940_1180_1_33

@[reducible] noncomputable def ec7940_1180_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_29

@[reducible] noncomputable def ec7940_1180_1_55 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec7940_1180_1_13 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1180_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec7940_1180_1_13

@[reducible] noncomputable def ec7940_1180_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1180_1_13

@[reducible] noncomputable def ec7940_1180_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1180_1_19

@[reducible] noncomputable def ec7940_1180_1_59 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) ec7940_1180_1_9

@[reducible] noncomputable def ec7940_1180_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7204548628) ec7940_1180_1_16

@[reducible] noncomputable def ec7940_1180_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1180_1_30

@[reducible] noncomputable def ec7940_1180_1_63 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) ec7940_1180_1_9 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) ec7940_1180_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) ec7940_1180_1_9

@[reducible] noncomputable def ec7940_1180_1_64 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec7940_1180_1_29 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_29) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec7940_1180_1_29

@[reducible] noncomputable def ec7940_1180_1_65 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1180_1_18

@[reducible] noncomputable def ec7940_1180_1_66 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000012) ec7940_1180_1_2

@[reducible] noncomputable def ec7940_1180_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_22

@[reducible] noncomputable def ec7940_1180_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1180_1_32

@[reducible] noncomputable def ec7940_1180_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7551024) ec7940_1180_1_6

@[reducible] noncomputable def ec7940_1180_1_71 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097224) ec7940_1180_1_12

@[reducible] noncomputable def ec7940_1180_1_72 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1180_1_22 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_22) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec7940_1180_1_22

@[reducible] noncomputable def ec7940_1180_1_75 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1180_1_32 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1180_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec7940_1180_1_32

@[reducible] noncomputable def ec7940_1180_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) ec7940_1180_1_23

@[reducible] noncomputable def ec7940_1180_1_77 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_46

@[reducible] noncomputable def ec7940_1180_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1180_1_39

@[reducible] noncomputable def ec7940_1180_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1180_1_40

@[reducible] noncomputable def ec7940_1180_1_81 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_46

@[reducible] noncomputable def ec7940_1180_1_82 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_54

@[reducible] noncomputable def ec7940_1180_1_84 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_10 p)

@[reducible] noncomputable def ec7940_1180_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1180_1_39

@[reducible] noncomputable def ec7940_1180_1_87 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_36 p)

@[reducible] noncomputable def ec7940_1180_1_89 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_34 p)

@[reducible] noncomputable def ec7940_1180_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec7940_1180_1_40

@[reducible] noncomputable def ec7940_1180_1_92 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec7940_1180_1_43

@[reducible] noncomputable def ec7940_1180_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1180_1_42

@[reducible] noncomputable def ec7940_1180_1_94 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_54

@[reducible] noncomputable def ec7940_1180_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1180_1_40

@[reducible] noncomputable def ec7940_1180_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000008) ec7940_1180_1_53

@[reducible] noncomputable def ec7940_1180_1_99 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1180_1_69 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1180_1_69) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec7940_1180_1_69

@[reducible] noncomputable def ec7940_1180_1_100 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1180_1_87 p)

@[reducible] noncomputable def ec7940_1180_1_101 :
    Nat :=
  ec7940_1180_1_94 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_102 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_68

@[reducible] noncomputable def ec7940_1180_1_103 :
    Nat :=
  ec7940_1180_1_77 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462231962624) ec7940_1180_1_51

@[reducible] noncomputable def ec7940_1180_1_105 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097224) ec7940_1180_1_71

@[reducible] noncomputable def ec7940_1180_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7551024) ec7940_1180_1_70

@[reducible] noncomputable def ec7940_1180_1_108 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000012) ec7940_1180_1_66

@[reducible] noncomputable def ec7940_1180_1_109 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097228) ec7940_1180_1_47

@[reducible] noncomputable def ec7940_1180_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1180_1_52

@[reducible] noncomputable def ec7940_1180_1_111 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) ec7940_1180_1_76

@[reducible] noncomputable def ec7940_1180_1_114 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1180_1_69

@[reducible] noncomputable def ec7940_1180_1_115 :
    Nat :=
  ec7940_1180_1_82 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_116 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1180_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec7940_1180_1_68

@[reducible] noncomputable def ec7940_1180_1_117 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1180_1_62

@[reducible] noncomputable def ec7940_1180_1_118 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_54

@[reducible] noncomputable def ec7940_1180_1_120 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1180_1_65

@[reducible] noncomputable def ec7940_1180_1_121 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_45

@[reducible] noncomputable def ec7940_1180_1_122 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1180_1_58

@[reducible] noncomputable def ec7940_1180_1_123 :
    Nat :=
  ec7940_1180_1_81 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_125 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1180_1_56

@[reducible] noncomputable def ec7940_1180_1_127 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) ec7940_1180_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_54

@[reducible] noncomputable def ec7940_1180_1_128 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec7940_1180_1_56 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1180_1_56) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec7940_1180_1_56

@[reducible] noncomputable def ec7940_1180_1_129 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_48

@[reducible] noncomputable def ec7940_1180_1_131 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) ec7940_1180_1_59

@[reducible] noncomputable def ec7940_1180_1_133 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7204548628) ec7940_1180_1_61

@[reducible] noncomputable def ec7940_1180_1_135 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_104

@[reducible] noncomputable def ec7940_1180_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2000000) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_138 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_104

@[reducible] noncomputable def ec7940_1180_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_141 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_131

@[reducible] noncomputable def ec7940_1180_1_142 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_122

@[reducible] noncomputable def ec7940_1180_1_143 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1763019) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_144 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 439875) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_145 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_105

@[reducible] noncomputable def ec7940_1180_1_146 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_114

@[reducible] noncomputable def ec7940_1180_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_148 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_109

@[reducible] noncomputable def ec7940_1180_1_150 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_84 p)

@[reducible] noncomputable def ec7940_1180_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3602274304) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_153 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_120

@[reducible] noncomputable def ec7940_1180_1_154 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_110

@[reducible] noncomputable def ec7940_1180_1_155 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_114

@[reducible] noncomputable def ec7940_1180_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_157 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 450284288) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_158 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_108

@[reducible] noncomputable def ec7940_1180_1_159 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_89 p)

@[reducible] noncomputable def ec7940_1180_1_161 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_125

@[reducible] noncomputable def ec7940_1180_1_162 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_106

@[reducible] noncomputable def ec7940_1180_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_131

@[reducible] noncomputable def ec7940_1180_1_164 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_120

@[reducible] noncomputable def ec7940_1180_1_165 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_125

@[reducible] noncomputable def ec7940_1180_1_166 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_97

@[reducible] noncomputable def ec7940_1180_1_168 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_110

@[reducible] noncomputable def ec7940_1180_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_108

@[reducible] noncomputable def ec7940_1180_1_170 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_102

@[reducible] noncomputable def ec7940_1180_1_171 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_97

@[reducible] noncomputable def ec7940_1180_1_172 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_109

@[reducible] noncomputable def ec7940_1180_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_102

@[reducible] noncomputable def ec7940_1180_1_174 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_106

@[reducible] noncomputable def ec7940_1180_1_175 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_87 p)

@[reducible] noncomputable def ec7940_1180_1_176 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_122

@[reducible] noncomputable def ec7940_1180_1_177 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_178 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1000000) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_179 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1801137152) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_180 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_133

@[reducible] noncomputable def ec7940_1180_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_133

@[reducible] noncomputable def ec7940_1180_1_183 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1180_1_84 p)

@[reducible] noncomputable def ec7940_1180_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_105

@[reducible] noncomputable def ec7940_1180_1_185 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_187 :
    Nat :=
  ec7940_1180_1_94 ec7940_1180_1_29

@[reducible] noncomputable def ec7940_1180_1_189 :
    Nat :=
  ec7940_1180_1_182 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_191 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_118

@[reducible] noncomputable def ec7940_1180_1_192 :
    Nat :=
  ec7940_1180_1_184 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_194 :
    Nat :=
  ec7940_1180_1_176 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_195 :
    Nat :=
  ec7940_1180_1_153 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_197 :
    Nat :=
  ec7940_1180_1_173 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_198 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_121

@[reducible] noncomputable def ec7940_1180_1_199 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) ec7940_1180_1_111

@[reducible] noncomputable def ec7940_1180_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) ec7940_1180_1_131 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1760012) ec7940_1180_1_131

@[reducible] noncomputable def ec7940_1180_1_202 :
    Nat :=
  ec7940_1180_1_145 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_203 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_175 p)

@[reducible] noncomputable def ec7940_1180_1_204 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1180_1_114 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1180_1_114

@[reducible] noncomputable def ec7940_1180_1_205 :
    Nat :=
  ec7940_1180_1_166 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_206 :
    Nat :=
  ec7940_1180_1_148 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_207 :
    Nat :=
  ec7940_1180_1_82 ec7940_1180_1_29

@[reducible] noncomputable def ec7940_1180_1_208 :
    Nat :=
  ec7940_1180_1_158 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_209 :
    Nat :=
  ec7940_1180_1_172 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_213 :
    Nat :=
  ec7940_1180_1_168 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_214 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1180_1_101

@[reducible] noncomputable def ec7940_1180_1_217 :
    Nat :=
  ec7940_1180_1_146 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_218 :
    Nat :=
  ec7940_1180_1_165 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_221 :
    Nat :=
  ec7940_1180_1_154 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_222 :
    Nat :=
  ec7940_1180_1_180 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_223 :
    Nat :=
  ec7940_1180_1_174 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_225 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1180_1_103

@[reducible] noncomputable def ec7940_1180_1_226 :
    Nat :=
  ec7940_1180_1_142 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_227 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec7940_1180_1_123

@[reducible] noncomputable def ec7940_1180_1_228 :
    Nat :=
  ec7940_1180_1_155 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_229 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_100 p)

@[reducible] noncomputable def ec7940_1180_1_231 :
    Nat :=
  ec7940_1180_1_163 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_232 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1180_1_117

@[reducible] noncomputable def ec7940_1180_1_234 :
    Nat :=
  ec7940_1180_1_170 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_235 :
    Nat :=
  ec7940_1180_1_162 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_236 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) ec7940_1180_1_125 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1180_1_125

@[reducible] noncomputable def ec7940_1180_1_240 :
    Nat :=
  ec7940_1180_1_161 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_242 :
    Nat :=
  Nat.mul (nat_lit 4) ec7940_1180_1_115

@[reducible] noncomputable def ec7940_1180_1_243 :
    Nat :=
  ec7940_1180_1_135 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_244 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_129

@[reducible] noncomputable def ec7940_1180_1_245 :
    Nat :=
  ec7940_1180_1_138 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_246 :
    Nat :=
  ec7940_1180_1_164 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_247 :
    Nat :=
  ec7940_1180_1_141 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_249 :
    Nat :=
  ec7940_1180_1_169 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_251 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1180_1_102 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1180_1_102

@[reducible] noncomputable def ec7940_1180_1_256 :
    Nat :=
  ec7940_1180_1_77 ec7940_1180_1_4

@[reducible] noncomputable def ec7940_1180_1_258 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_232

@[reducible] noncomputable def ec7940_1180_1_259 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1180_1_175 p)

@[reducible] noncomputable def ec7940_1180_1_260 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_199

@[reducible] noncomputable def ec7940_1180_1_261 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_199

@[reducible] noncomputable def ec7940_1180_1_262 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1180_1_152

@[reducible] noncomputable def ec7940_1180_1_263 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec7940_1180_1_150 p)

@[reducible] noncomputable def ec7940_1180_1_264 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_232

@[reducible] noncomputable def ec7940_1180_1_265 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1180_1_159 p)

@[reducible] noncomputable def ec7940_1180_1_266 :
    Nat :=
  ec7940_1180_1_158 ec7940_1180_1_2

@[reducible] noncomputable def ec7940_1180_1_267 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7551024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7551024) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7551024) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7551024))

@[reducible] noncomputable def ec7940_1180_1_268 :
    Nat :=
  Nat.mul (nat_lit 439875) ec7940_1180_1_231

@[reducible] noncomputable def ec7940_1180_1_269 :
    Nat :=
  ec7940_1180_1_180 ec7940_1180_1_16

@[reducible] noncomputable def ec7940_1180_1_270 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec7940_1180_1_243

@[reducible] noncomputable def ec7940_1180_1_271 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1180_1_197

@[reducible] noncomputable def ec7940_1180_1_272 :
    Nat :=
  ec7940_1180_1_154 ec7940_1180_1_20

@[reducible] noncomputable def ec7940_1180_1_273 :
    Nat :=
  Nat.mul (nat_lit 450284288) ec7940_1180_1_189

@[reducible] noncomputable def ec7940_1180_1_274 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_198

@[reducible] noncomputable def ec7940_1180_1_275 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1180_1_235

@[reducible] noncomputable def ec7940_1180_1_276 :
    Nat :=
  Nat.mul (nat_lit 439875) ec7940_1180_1_247

@[reducible] noncomputable def ec7940_1180_1_277 :
    Nat :=
  ec7940_1180_1_162 ec7940_1180_1_6

@[reducible] noncomputable def ec7940_1180_1_278 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097224) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14409097224))

@[reducible] noncomputable def ec7940_1180_1_279 :
    Nat :=
  ec7940_1180_1_168 ec7940_1180_1_20

@[reducible] noncomputable def ec7940_1180_1_280 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097228) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097228) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 14409097228))

@[reducible] noncomputable def ec7940_1180_1_281 :
    Nat :=
  ec7940_1180_1_165 ec7940_1180_1_13

@[reducible] noncomputable def ec7940_1180_1_282 :
    Nat :=
  ec7940_1180_1_176 ec7940_1180_1_19

@[reducible] noncomputable def ec7940_1180_1_283 :
    Nat :=
  ec7940_1180_1_146 ec7940_1180_1_32

@[reducible] noncomputable def ec7940_1180_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462231962624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462231962624) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462231962624) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 462231962624))

@[reducible] noncomputable def ec7940_1180_1_285 :
    Nat :=
  Nat.mul (nat_lit 4) ec7940_1180_1_187

@[reducible] noncomputable def ec7940_1180_1_286 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3945572))

@[reducible] noncomputable def ec7940_1180_1_287 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec7940_1180_1_249

@[reducible] noncomputable def ec7940_1180_1_288 :
    Nat :=
  ec7940_1180_1_174 ec7940_1180_1_6

@[reducible] noncomputable def ec7940_1180_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7204548628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7204548628) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7204548628) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7204548628))

@[reducible] noncomputable def ec7940_1180_1_290 :
    Nat :=
  ec7940_1180_1_164 ec7940_1180_1_18

@[reducible] noncomputable def ec7940_1180_1_291 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1180_1_221

@[reducible] noncomputable def ec7940_1180_1_292 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_244

@[reducible] noncomputable def ec7940_1180_1_293 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1760012))

@[reducible] noncomputable def ec7940_1180_1_294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec7940_1180_1_295 :
    Nat :=
  ec7940_1180_1_173 ec7940_1180_1_22

@[reducible] noncomputable def ec7940_1180_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec7940_1180_1_297 :
    Nat :=
  ec7940_1180_1_260 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19660883500600))

@[reducible] noncomputable def ec7940_1180_1_299 :
    Nat :=
  Nat.mul (nat_lit 20493) ec7940_1180_1_226

@[reducible] noncomputable def ec7940_1180_1_300 :
    Nat :=
  ec7940_1180_1_153 ec7940_1180_1_18

@[reducible] noncomputable def ec7940_1180_1_301 :
    Nat :=
  ec7940_1180_1_170 ec7940_1180_1_22

@[reducible] noncomputable def ec7940_1180_1_302 :
    Nat :=
  ec7940_1180_1_166 ec7940_1180_1_33

@[reducible] noncomputable def ec7940_1180_1_303 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1180_1_228

@[reducible] noncomputable def ec7940_1180_1_304 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1180_1_234

@[reducible] noncomputable def ec7940_1180_1_305 :
    Nat :=
  ec7940_1180_1_155 ec7940_1180_1_32

@[reducible] noncomputable def ec7940_1180_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec7940_1180_1_307 :
    Nat :=
  ec7940_1180_1_135 ec7940_1180_1_5

@[reducible] noncomputable def ec7940_1180_1_308 :
    Nat :=
  ec7940_1180_1_264 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_309 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_8 (ec7940_1180_1_84 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec7940_1180_1_310 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec7940_1180_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451529472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451529472) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 451529472))

@[reducible] noncomputable def ec7940_1180_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec7940_1180_1_313 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec7940_1180_1_314 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1180_1_192

@[reducible] noncomputable def ec7940_1180_1_315 :
    Nat :=
  Nat.mul (nat_lit 3602274304) ec7940_1180_1_202

@[reducible] noncomputable def ec7940_1180_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000012) (nat_lit 1) ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8000012))

@[reducible] noncomputable def ec7940_1180_1_317 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1180_1_85 ec7940_1180_1_43

@[reducible] noncomputable def ec7940_1180_1_318 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1180_1_195

@[reducible] noncomputable def ec7940_1180_1_319 :
    Nat :=
  ec7940_1180_1_172 ec7940_1180_1_17

@[reducible] noncomputable def ec7940_1180_1_320 :
    Nat :=
  ec7940_1180_1_184 ec7940_1180_1_12

@[reducible] noncomputable def ec7940_1180_1_321 :
    Nat :=
  ec7940_1180_1_261 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_322 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  ec7940_1180_1_8 ec7940_1180_1_86 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec7940_1180_1_323 :
    Nat :=
  ec7940_1180_1_171 ec7940_1180_1_33

@[reducible] noncomputable def ec7940_1180_1_324 :
    Nat :=
  Nat.mul (nat_lit 1801137152) ec7940_1180_1_206

@[reducible] noncomputable def ec7940_1180_1_325 :
    Nat :=
  ec7940_1180_1_138 ec7940_1180_1_5

@[reducible] noncomputable def ec7940_1180_1_326 :
    Nat :=
  ec7940_1180_1_142 ec7940_1180_1_19

@[reducible] noncomputable def ec7940_1180_1_327 :
    Nat :=
  ec7940_1180_1_163 ec7940_1180_1_9

@[reducible] noncomputable def ec7940_1180_1_328 :
    Nat :=
  ec7940_1180_1_141 ec7940_1180_1_9

@[reducible] noncomputable def ec7940_1180_1_329 :
    Nat :=
  ec7940_1180_1_161 ec7940_1180_1_13

@[reducible] noncomputable def ec7940_1180_1_330 :
    Nat :=
  Nat.mul (nat_lit 1763019) ec7940_1180_1_245

@[reducible] noncomputable def ec7940_1180_1_331 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_191

@[reducible] noncomputable def ec7940_1180_1_332 :
    Nat :=
  ec7940_1180_1_258 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_334 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_331

@[reducible] noncomputable def ec7940_1180_1_335 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_331

@[reducible] noncomputable def ec7940_1180_1_337 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec7940_1180_1_225

@[reducible] noncomputable def ec7940_1180_1_339 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1180_1_262

@[reducible] noncomputable def ec7940_1180_1_341 :
    Nat :=
  ec7940_1180_1_25 ec7940_1180_1_214

@[reducible] noncomputable def ec7940_1180_1_342 :
    Nat → Nat :=
  Nat.add ec7940_1180_1_271

@[reducible] noncomputable def ec7940_1180_1_344 :
    Nat → Nat :=
  Nat.add ec7940_1180_1_276

@[reducible] noncomputable def ec7940_1180_1_346 :
    Nat :=
  ec7940_1180_1_170 ec7940_1180_1_68

@[reducible] noncomputable def ec7940_1180_1_347 :
    Nat :=
  ec7940_1180_1_173 ec7940_1180_1_68

@[reducible] noncomputable def ec7940_1180_1_348 :
    Nat :=
  ec7940_1180_1_148 ec7940_1180_1_47

@[reducible] noncomputable def ec7940_1180_1_349 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_274

@[reducible] noncomputable def ec7940_1180_1_350 :
    Nat :=
  Nat.mul (nat_lit 4) ec7940_1180_1_302

@[reducible] noncomputable def ec7940_1180_1_351 :
    Nat :=
  ec7940_1180_1_165 ec7940_1180_1_56

@[reducible] noncomputable def ec7940_1180_1_352 :
    Nat :=
  ec7940_1180_1_162 ec7940_1180_1_70

@[reducible] noncomputable def ec7940_1180_1_353 :
    Nat :=
  ec7940_1180_1_335 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_354 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_124 (ec7940_1180_1_87 p)

@[reducible] noncomputable def ec7940_1180_1_355 :
    Nat :=
  Nat.mul (nat_lit 594) ec7940_1180_1_272

@[reducible] noncomputable def ec7940_1180_1_356 :
    Nat :=
  ec7940_1180_1_169 ec7940_1180_1_66

@[reducible] noncomputable def ec7940_1180_1_357 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_292

@[reducible] noncomputable def ec7940_1180_1_358 :
    Nat :=
  Nat.mul (nat_lit 64) ec7940_1180_1_327

@[reducible] noncomputable def ec7940_1180_1_359 :
    Nat :=
  ec7940_1180_1_154 ec7940_1180_1_52

@[reducible] noncomputable def ec7940_1180_1_360 :
    Nat :=
  ec7940_1180_1_145 ec7940_1180_1_71

@[reducible] noncomputable def ec7940_1180_1_361 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1180_1_290

@[reducible] noncomputable def ec7940_1180_1_362 :
    Nat :=
  Nat.mul (nat_lit 65536) ec7940_1180_1_325

@[reducible] noncomputable def ec7940_1180_1_363 :
    Nat :=
  ec7940_1180_1_135 ec7940_1180_1_51

@[reducible] noncomputable def ec7940_1180_1_364 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1180_1_308

@[reducible] noncomputable def ec7940_1180_1_365 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1180_1_321

@[reducible] noncomputable def ec7940_1180_1_366 :
    Nat :=
  ec7940_1180_1_164 ec7940_1180_1_65

@[reducible] noncomputable def ec7940_1180_1_367 :
    Nat :=
  ec7940_1180_1_161 ec7940_1180_1_56

@[reducible] noncomputable def ec7940_1180_1_368 :
    Nat :=
  ec7940_1180_1_258 ec7940_1180_1_30

@[reducible] noncomputable def ec7940_1180_1_369 :
    Nat :=
  ec7940_1180_1_163 ec7940_1180_1_59

@[reducible] noncomputable def ec7940_1180_1_370 :
    Nat :=
  ec7940_1180_1_146 ec7940_1180_1_69

@[reducible] noncomputable def ec7940_1180_1_371 :
    Nat :=
  ec7940_1180_1_155 ec7940_1180_1_69

@[reducible] noncomputable def ec7940_1180_1_372 :
    Nat :=
  Nat.mul (nat_lit 439875) ec7940_1180_1_321

@[reducible] noncomputable def ec7940_1180_1_373 :
    Nat :=
  ec7940_1180_1_171 ec7940_1180_1_53

@[reducible] noncomputable def ec7940_1180_1_374 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1180_1_307

@[reducible] noncomputable def ec7940_1180_1_375 :
    Nat :=
  ec7940_1180_1_153 ec7940_1180_1_65

@[reducible] noncomputable def ec7940_1180_1_376 :
    Nat :=
  ec7940_1180_1_180 ec7940_1180_1_61

@[reducible] noncomputable def ec7940_1180_1_377 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1180_1_301

@[reducible] noncomputable def ec7940_1180_1_378 :
    Nat :=
  ec7940_1180_1_261 ec7940_1180_1_23

@[reducible] noncomputable def ec7940_1180_1_379 :
    Nat :=
  ec7940_1180_1_174 ec7940_1180_1_70

@[reducible] noncomputable def ec7940_1180_1_380 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1180_1_279

@[reducible] noncomputable def ec7940_1180_1_381 :
    Nat :=
  ec7940_1180_1_334 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_382 :
    Nat :=
  Nat.mul (nat_lit 2000000) ec7940_1180_1_323

@[reducible] noncomputable def ec7940_1180_1_383 :
    Nat :=
  ec7940_1180_1_168 ec7940_1180_1_52

@[reducible] noncomputable def ec7940_1180_1_384 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1180_1_302

@[reducible] noncomputable def ec7940_1180_1_385 :
    Nat :=
  ec7940_1180_1_264 ec7940_1180_1_30

@[reducible] noncomputable def ec7940_1180_1_386 :
    Nat :=
  ec7940_1180_1_142 ec7940_1180_1_58

@[reducible] noncomputable def ec7940_1180_1_387 :
    Nat :=
  ec7940_1180_1_182 ec7940_1180_1_61

@[reducible] noncomputable def ec7940_1180_1_389 :
    Nat :=
  ec7940_1180_1_176 ec7940_1180_1_58

@[reducible] noncomputable def ec7940_1180_1_390 :
    Nat :=
  ec7940_1180_1_260 ec7940_1180_1_23

@[reducible] noncomputable def ec7940_1180_1_391 :
    Nat :=
  ec7940_1180_1_158 ec7940_1180_1_66

@[reducible] noncomputable def ec7940_1180_1_392 :
    Nat :=
  Nat.mul (nat_lit 61479) ec7940_1180_1_308

@[reducible] noncomputable def ec7940_1180_1_393 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1180_1_305

@[reducible] noncomputable def ec7940_1180_1_394 :
    Nat :=
  ec7940_1180_1_141 ec7940_1180_1_59

@[reducible] noncomputable def ec7940_1180_1_395 :
    Nat :=
  ec7940_1180_1_172 ec7940_1180_1_47

@[reducible] noncomputable def ec7940_1180_1_396 :
    Nat → Nat :=
  Nat.add ec7940_1180_1_393

@[reducible] noncomputable def ec7940_1180_1_397 :
    Nat → Nat :=
  Nat.add ec7940_1180_1_367

@[reducible] noncomputable def ec7940_1180_1_399 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3602274302)) ec7940_1180_1_314

@[reducible] noncomputable def ec7940_1180_1_400 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_357

@[reducible] noncomputable def ec7940_1180_1_401 :
    Nat :=
  Nat.mul (nat_lit 2) ec7940_1180_1_356

@[reducible] noncomputable def ec7940_1180_1_402 :
    Nat :=
  Nat.mul (nat_lit 4) ec7940_1180_1_387

@[reducible] noncomputable def ec7940_1180_1_403 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1180_1_379

@[reducible] noncomputable def ec7940_1180_1_404 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1180_1_347

@[reducible] noncomputable def ec7940_1180_1_405 :
    Nat :=
  ec7940_1180_1_264 ec7940_1180_1_62

@[reducible] noncomputable def ec7940_1180_1_406 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1180_1_383

@[reducible] noncomputable def ec7940_1180_1_407 :
    Nat :=
  ec7940_1180_1_335 ec7940_1180_1_29

@[reducible] noncomputable def ec7940_1180_1_408 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1180_1_390

@[reducible] noncomputable def ec7940_1180_1_409 :
    Nat :=
  Nat.mul (nat_lit 500) ec7940_1180_1_352

@[reducible] noncomputable def ec7940_1180_1_410 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_107 ec7940_1180_1_50 (ec7940_1180_1_10 p)

@[reducible] noncomputable def ec7940_1180_1_411 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1180_1_371

@[reducible] noncomputable def ec7940_1180_1_412 :
    Nat :=
  ec7940_1180_1_261 ec7940_1180_1_76

@[reducible] noncomputable def ec7940_1180_1_413 :
    Nat :=
  Nat.mul (nat_lit 12800) ec7940_1180_1_389

@[reducible] noncomputable def ec7940_1180_1_414 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_349

@[reducible] noncomputable def ec7940_1180_1_415 :
    Nat :=
  Nat.mul (nat_lit 2) ec7940_1180_1_348

@[reducible] noncomputable def ec7940_1180_1_416 :
    Nat :=
  ec7940_1180_1_258 ec7940_1180_1_62

@[reducible] noncomputable def ec7940_1180_1_417 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1180_1_386

@[reducible] noncomputable def ec7940_1180_1_418 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1180_1_346

@[reducible] noncomputable def ec7940_1180_1_419 :
    Nat :=
  Nat.mul (nat_lit 64) ec7940_1180_1_369

@[reducible] noncomputable def ec7940_1180_1_420 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_338 (ec7940_1180_1_36 p)

@[reducible] noncomputable def ec7940_1180_1_421 :
    Nat :=
  ec7940_1180_1_334 ec7940_1180_1_29

@[reducible] noncomputable def ec7940_1180_1_422 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1180_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_68) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_116 (ec7940_1180_1_159 p)

@[reducible] noncomputable def ec7940_1180_1_424 :
    Nat :=
  ec7940_1180_1_260 ec7940_1180_1_76

@[reducible] noncomputable def ec7940_1180_1_425 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1999995)) ec7940_1180_1_384

@[reducible] noncomputable def ec7940_1180_1_428 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_414

@[reducible] noncomputable def ec7940_1180_1_429 :
    Nat :=
  ec7940_1180_1_261 ec7940_1180_1_111

@[reducible] noncomputable def ec7940_1180_1_430 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1180_1_416

@[reducible] noncomputable def ec7940_1180_1_431 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1180_1_405

@[reducible] noncomputable def ec7940_1180_1_432 :
    Nat :=
  ec7940_1180_1_260 ec7940_1180_1_111

@[reducible] noncomputable def ec7940_1180_1_433 :
    Nat :=
  ec7940_1180_1_334 ec7940_1180_1_54

@[reducible] noncomputable def ec7940_1180_1_434 :
    Nat :=
  ec7940_1180_1_258 ec7940_1180_1_117

@[reducible] noncomputable def ec7940_1180_1_435 :
    Nat :=
  ec7940_1180_1_264 ec7940_1180_1_117

@[reducible] noncomputable def ec7940_1180_1_436 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_400

@[reducible] noncomputable def ec7940_1180_1_437 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_420 p)

@[reducible] noncomputable def ec7940_1180_1_438 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_410 p)

@[reducible] noncomputable def ec7940_1180_1_439 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_336 (ec7940_1180_1_87 p)

@[reducible] noncomputable def ec7940_1180_1_440 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_354 p ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_441 :
    Nat :=
  ec7940_1180_1_334 ec7940_1180_1_118

@[reducible] noncomputable def ec7940_1180_1_442 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_428

@[reducible] noncomputable def ec7940_1180_1_443 :
    Nat :=
  Nat.add ec7940_1180_1_242 ec7940_1180_1_187

@[reducible] noncomputable def ec7940_1180_1_444 :
    Nat :=
  Nat.mul (nat_lit 64) ec7940_1180_1_432

@[reducible] noncomputable def ec7940_1180_1_445 :
    Nat :=
  Nat.add ec7940_1180_1_115 ec7940_1180_1_285

@[reducible] noncomputable def ec7940_1180_1_446 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_436

@[reducible] noncomputable def ec7940_1180_1_448 :
    Nat :=
  Nat.add ec7940_1180_1_227 ec7940_1180_1_256

@[reducible] noncomputable def ec7940_1180_1_449 :
    Nat :=
  Nat.mul (nat_lit 6400) ec7940_1180_1_434

@[reducible] noncomputable def ec7940_1180_1_451 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_354 p (ec7940_1180_1_84 p)

@[reducible] noncomputable def ec7940_1180_1_452 :
    Nat :=
  ec7940_1180_1_335 ec7940_1180_1_118

@[reducible] noncomputable def ec7940_1180_1_454 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_22) :=
  ec7940_1180_1_72 ec7940_1180_1_42 ec7940_1180_1_312

@[reducible] noncomputable def ec7940_1180_1_455 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_343 (ec7940_1180_1_36 p) ec7940_1180_1_57

@[reducible] noncomputable def ec7940_1180_1_456 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1180_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec7940_1180_1_19 ec7940_1180_1_43 ec7940_1180_1_306

@[reducible] noncomputable def ec7940_1180_1_457 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1180_1_30) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1180_1_30 ec7940_1180_1_42 ec7940_1180_1_310

@[reducible] noncomputable def ec7940_1180_1_458 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_437 p)

@[reducible] noncomputable def ec7940_1180_1_459 :
    Nat :=
  Nat.add ec7940_1180_1_329 ec7940_1180_1_218

@[reducible] noncomputable def ec7940_1180_1_460 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_124 ec7940_1180_1_136 (ec7940_1180_1_84 p)

@[reducible] noncomputable def ec7940_1180_1_461 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_423 (ec7940_1180_1_87 p)

@[reducible] noncomputable def ec7940_1180_1_462 :
    Nat :=
  Nat.add ec7940_1180_1_218 ec7940_1180_1_281

@[reducible] noncomputable def ec7940_1180_1_463 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_451 p)

@[reducible] noncomputable def ec7940_1180_1_465 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_446

@[reducible] noncomputable def ec7940_1180_1_466 :
    Nat :=
  Nat.add ec7940_1180_1_217 ec7940_1180_1_283

@[reducible] noncomputable def ec7940_1180_1_467 :
    Nat :=
  ec7940_1180_1_335 ec7940_1180_1_191

@[reducible] noncomputable def ec7940_1180_1_468 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_442

@[reducible] noncomputable def ec7940_1180_1_469 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat ec7940_1180_1_74 (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec7940_1180_1_470 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 4) (ec7940_1180_1_451 p)

@[reducible] noncomputable def ec7940_1180_1_471 :
    Nat :=
  Nat.add ec7940_1180_1_382 ec7940_1180_1_205

@[reducible] noncomputable def ec7940_1180_1_472 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_439 p ec7940_1180_1_73

@[reducible] noncomputable def ec7940_1180_1_473 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_21 (ec7940_1180_1_437 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec7940_1180_1_474 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_460 p)

@[reducible] noncomputable def ec7940_1180_1_475 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_465

@[reducible] noncomputable def ec7940_1180_1_476 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1180_1_469

@[reducible] noncomputable def ec7940_1180_1_477 :
    Nat :=
  Nat.add ec7940_1180_1_315 ec7940_1180_1_320

@[reducible] noncomputable def ec7940_1180_1_478 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_455 p)

@[reducible] noncomputable def ec7940_1180_1_479 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000008) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000008) (nat_lit 1) (ec7940_1180_1_437 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8000008))

@[reducible] noncomputable def ec7940_1180_1_480 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_1180_1_469

@[reducible] noncomputable def ec7940_1180_1_481 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_468

@[reducible] noncomputable def ec7940_1180_1_482 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1180_1_463 p)

@[reducible] noncomputable def ec7940_1180_1_483 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1180_1_469

@[reducible] noncomputable def ec7940_1180_1_484 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_439 p ec7940_1180_1_57

@[reducible] noncomputable def ec7940_1180_1_485 :
    Nat :=
  Nat.add ec7940_1180_1_360 ec7940_1180_1_192

@[reducible] noncomputable def ec7940_1180_1_486 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_31 (ec7940_1180_1_437 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec7940_1180_1_487 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) ec7940_1180_1_469

@[reducible] noncomputable def ec7940_1180_1_488 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_461 p)

@[reducible] noncomputable def ec7940_1180_1_489 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1180_1_472 p)

@[reducible] noncomputable def ec7940_1180_1_490 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_29) :=
  ec7940_1180_1_64 ec7940_1180_1_136 ec7940_1180_1_322

@[reducible] noncomputable def ec7940_1180_1_491 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_22) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_72 (ec7940_1180_1_175 p) ec7940_1180_1_312

@[reducible] noncomputable def ec7940_1180_1_492 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451529472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) ec7940_1180_1_23) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451529472) ec7940_1180_1_23 (ec7940_1180_1_175 p) ec7940_1180_1_311

@[reducible] noncomputable def ec7940_1180_1_495 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1180_1_4) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec7940_1180_1_4 ec7940_1180_1_152 ec7940_1180_1_294

@[reducible] noncomputable def ec7940_1180_1_497 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) ec7940_1180_1_9) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_63 (ec7940_1180_1_150 p) ec7940_1180_1_293

@[reducible] noncomputable def ec7940_1180_1_502 :
    Nat :=
  Nat.add ec7940_1180_1_300 ec7940_1180_1_366

@[reducible] noncomputable def ec7940_1180_1_503 :
    Nat :=
  Nat.add ec7940_1180_1_283 ec7940_1180_1_370

@[reducible] noncomputable def ec7940_1180_1_504 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_124 (ec7940_1180_1_438 p)

@[reducible] noncomputable def ec7940_1180_1_505 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_107 (ec7940_1180_1_410 p) (ec7940_1180_1_36 p)

@[reducible] noncomputable def ec7940_1180_1_506 :
    Nat :=
  Nat.add ec7940_1180_1_324 ec7940_1180_1_395

@[reducible] noncomputable def ec7940_1180_1_507 :
    Nat :=
  Nat.add ec7940_1180_1_347 ec7940_1180_1_301

@[reducible] noncomputable def ec7940_1180_1_508 :
    Nat :=
  ec7940_1180_1_397 ec7940_1180_1_281

@[reducible] noncomputable def ec7940_1180_1_509 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_475

@[reducible] noncomputable def ec7940_1180_1_510 :
    Nat :=
  Nat.add ec7940_1180_1_287 ec7940_1180_1_391

@[reducible] noncomputable def ec7940_1180_1_511 :
    Nat :=
  Nat.add ec7940_1180_1_363 ec7940_1180_1_270

@[reducible] noncomputable def ec7940_1180_1_512 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_472 p)

@[reducible] noncomputable def ec7940_1180_1_513 :
    Nat :=
  ec7940_1180_1_342 ec7940_1180_1_377

@[reducible] noncomputable def ec7940_1180_1_514 :
    Nat :=
  Nat.add ec7940_1180_1_281 ec7940_1180_1_351

@[reducible] noncomputable def ec7940_1180_1_515 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_484 p)

@[reducible] noncomputable def ec7940_1180_1_516 :
    Nat :=
  Nat.add ec7940_1180_1_318 ec7940_1180_1_361

@[reducible] noncomputable def ec7940_1180_1_517 :
    Nat :=
  Nat.add ec7940_1180_1_291 ec7940_1180_1_380

@[reducible] noncomputable def ec7940_1180_1_518 :
    Nat :=
  Nat.add ec7940_1180_1_328 ec7940_1180_1_369

@[reducible] noncomputable def ec7940_1180_1_519 :
    Nat :=
  Nat.add ec7940_1180_1_295 ec7940_1180_1_346

@[reducible] noncomputable def ec7940_1180_1_520 :
    Nat :=
  Nat.add ec7940_1180_1_394 ec7940_1180_1_327

@[reducible] noncomputable def ec7940_1180_1_521 :
    Nat :=
  Nat.add ec7940_1180_1_330 ec7940_1180_1_374

@[reducible] noncomputable def ec7940_1180_1_522 :
    Nat :=
  ec7940_1180_1_344 ec7940_1180_1_358

@[reducible] noncomputable def ec7940_1180_1_523 :
    Nat :=
  Nat.add ec7940_1180_1_273 ec7940_1180_1_376

@[reducible] noncomputable def ec7940_1180_1_524 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_478 p)

@[reducible] noncomputable def ec7940_1180_1_525 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_481

@[reducible] noncomputable def ec7940_1180_1_526 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_489 p)

@[reducible] noncomputable def ec7940_1180_1_527 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_22) :=
  ec7940_1180_1_72 ec7940_1180_1_262 ec7940_1180_1_312

@[reducible] noncomputable def ec7940_1180_1_528 :
    Nat :=
  Nat.add ec7940_1180_1_275 ec7940_1180_1_403

@[reducible] noncomputable def ec7940_1180_1_529 :
    Nat :=
  ec7940_1180_1_342 ec7940_1180_1_418

@[reducible] noncomputable def ec7940_1180_1_530 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec7940_1180_1_515 p)

@[reducible] noncomputable def ec7940_1180_1_531 :
    Nat :=
  Nat.add ec7940_1180_1_402 ec7940_1180_1_269

@[reducible] noncomputable def ec7940_1180_1_532 :
    Nat :=
  Nat.add ec7940_1180_1_299 ec7940_1180_1_413

@[reducible] noncomputable def ec7940_1180_1_533 :
    Nat :=
  Nat.add ec7940_1180_1_401 ec7940_1180_1_266

@[reducible] noncomputable def ec7940_1180_1_534 :
    Nat :=
  Nat.add ec7940_1180_1_417 ec7940_1180_1_282

@[reducible] noncomputable def ec7940_1180_1_535 :
    Nat :=
  Nat.add ec7940_1180_1_415 ec7940_1180_1_319

@[reducible] noncomputable def ec7940_1180_1_536 :
    Nat :=
  Nat.add ec7940_1180_1_409 ec7940_1180_1_288

@[reducible] noncomputable def ec7940_1180_1_537 :
    Nat :=
  ec7940_1180_1_344 ec7940_1180_1_419

@[reducible] noncomputable def ec7940_1180_1_538 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_509

@[reducible] noncomputable def ec7940_1180_1_539 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_437 p) ec7940_1180_1_136

@[reducible] noncomputable def ec7940_1180_1_540 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_130 (ec7940_1180_1_420 p) ec7940_1180_1_50

@[reducible] noncomputable def ec7940_1180_1_541 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_525

@[reducible] noncomputable def ec7940_1180_1_542 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) (ec7940_1180_1_524 p)

@[reducible] noncomputable def ec7940_1180_1_543 :
    Nat :=
  Nat.add ec7940_1180_1_373 ec7940_1180_1_350

@[reducible] noncomputable def ec7940_1180_1_544 :
    Nat :=
  ec7940_1180_1_14 ec7940_1180_1_510

@[reducible] noncomputable def ec7940_1180_1_545 :
    Nat :=
  ec7940_1180_1_37 ec7940_1180_1_507

@[reducible] noncomputable def ec7940_1180_1_546 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec7940_1180_1_517

@[reducible] noncomputable def ec7940_1180_1_547 :
    Nat :=
  ec7940_1180_1_14 ec7940_1180_1_506

@[reducible] noncomputable def ec7940_1180_1_548 :
    Nat :=
  ec7940_1180_1_35 ec7940_1180_1_520

@[reducible] noncomputable def ec7940_1180_1_549 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_505 p)

@[reducible] noncomputable def ec7940_1180_1_550 :
    Nat :=
  ec7940_1180_1_25 ec7940_1180_1_523

@[reducible] noncomputable def ec7940_1180_1_551 :
    Nat :=
  ec7940_1180_1_3 ec7940_1180_1_521

@[reducible] noncomputable def ec7940_1180_1_552 :
    Nat :=
  ec7940_1180_1_35 ec7940_1180_1_518

@[reducible] noncomputable def ec7940_1180_1_553 :
    Nat :=
  ec7940_1180_1_37 ec7940_1180_1_519

@[reducible] noncomputable def ec7940_1180_1_554 :
    Nat :=
  ec7940_1180_1_11 ec7940_1180_1_502

@[reducible] noncomputable def ec7940_1180_1_557 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_541

@[reducible] noncomputable def ec7940_1180_1_558 :
    Nat :=
  Nat.add ec7940_1180_1_421 ec7940_1180_1_353

@[reducible] noncomputable def ec7940_1180_1_559 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_538

@[reducible] noncomputable def ec7940_1180_1_560 :
    Nat :=
  Nat.add ec7940_1180_1_355 ec7940_1180_1_406

@[reducible] noncomputable def ec7940_1180_1_561 :
    Nat :=
  Nat.add ec7940_1180_1_365 ec7940_1180_1_408

@[reducible] noncomputable def ec7940_1180_1_562 :
    Nat :=
  ec7940_1180_1_37 ec7940_1180_1_536

@[reducible] noncomputable def ec7940_1180_1_563 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_549 p)

@[reducible] noncomputable def ec7940_1180_1_564 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec7940_1180_1_534

@[reducible] noncomputable def ec7940_1180_1_565 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_540 p)

@[reducible] noncomputable def ec7940_1180_1_566 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec7940_1180_1_532

@[reducible] noncomputable def ec7940_1180_1_567 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 499)) ec7940_1180_1_528

@[reducible] noncomputable def ec7940_1180_1_568 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1180_1_62) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1180_1_62 ec7940_1180_1_39 ec7940_1180_1_457

@[reducible] noncomputable def ec7940_1180_1_569 :
    Nat :=
  Nat.add ec7940_1180_1_378 ec7940_1180_1_429

@[reducible] noncomputable def ec7940_1180_1_570 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1180_1_58) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec7940_1180_1_58 ec7940_1180_1_40 ec7940_1180_1_456

@[reducible] noncomputable def ec7940_1180_1_571 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_504 p ec7940_1180_1_86

@[reducible] noncomputable def ec7940_1180_1_574 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec7940_1180_1_127 ec7940_1180_1_490

@[reducible] noncomputable def ec7940_1180_1_576 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_557

@[reducible] noncomputable def ec7940_1180_1_578 :
    Nat :=
  Nat.add ec7940_1180_1_364 ec7940_1180_1_430

@[reducible] noncomputable def ec7940_1180_1_579 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1180_1_46 ec7940_1180_1_495

@[reducible] noncomputable def ec7940_1180_1_582 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_504 p (ec7940_1180_1_87 p)

@[reducible] noncomputable def ec7940_1180_1_583 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_559

@[reducible] noncomputable def ec7940_1180_1_585 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) ec7940_1180_1_59 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) ec7940_1180_1_59) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1760012) ec7940_1180_1_59 (ec7940_1180_1_524 p)

@[reducible] noncomputable def ec7940_1180_1_586 :
    Nat :=
  ec7940_1180_1_11 ec7940_1180_1_560

@[reducible] noncomputable def ec7940_1180_1_587 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_583

@[reducible] noncomputable def ec7940_1180_1_588 :
    Nat :=
  ec7940_1180_1_35 ec7940_1180_1_561

@[reducible] noncomputable def ec7940_1180_1_589 :
    Nat :=
  Nat.add ec7940_1180_1_341 ec7940_1180_1_443

@[reducible] noncomputable def ec7940_1180_1_590 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_583

@[reducible] noncomputable def ec7940_1180_1_591 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_565 p)

@[reducible] noncomputable def ec7940_1180_1_592 :
    Nat :=
  Nat.add ec7940_1180_1_372 ec7940_1180_1_444

@[reducible] noncomputable def ec7940_1180_1_593 :
    Nat :=
  Nat.add ec7940_1180_1_392 ec7940_1180_1_449

@[reducible] noncomputable def ec7940_1180_1_594 :
    Nat :=
  Nat.add ec7940_1180_1_381 ec7940_1180_1_452

@[reducible] noncomputable def ec7940_1180_1_595 :
    Nat :=
  Nat.add ec7940_1180_1_433 ec7940_1180_1_407

@[reducible] noncomputable def ec7940_1180_1_596 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_582 p)

@[reducible] noncomputable def ec7940_1180_1_597 :
    Nat :=
  ec7940_1180_1_590 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_598 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_576

@[reducible] noncomputable def ec7940_1180_1_599 :
    Nat :=
  ec7940_1180_1_587 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_600 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec7940_1180_1_578

@[reducible] noncomputable def ec7940_1180_1_601 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000008) ec7940_1180_1_33) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000008) ec7940_1180_1_33 ec7940_1180_1_86 (ec7940_1180_1_479 p)

@[reducible] noncomputable def ec7940_1180_1_602 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_354 p (ec7940_1180_1_460 p)

@[reducible] noncomputable def ec7940_1180_1_603 :
    Nat :=
  Nat.add ec7940_1180_1_240 ec7940_1180_1_514

@[reducible] noncomputable def ec7940_1180_1_604 :
    Nat :=
  ec7940_1180_1_397 ec7940_1180_1_462

@[reducible] noncomputable def ec7940_1180_1_605 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1180_1_597

@[reducible] noncomputable def ec7940_1180_1_606 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_24

@[reducible] noncomputable def ec7940_1180_1_607 :
    Nat :=
  Nat.add ec7940_1180_1_466 ec7940_1180_1_371

@[reducible] noncomputable def ec7940_1180_1_609 :
    Nat :=
  Nat.add ec7940_1180_1_503 ec7940_1180_1_228

@[reducible] noncomputable def ec7940_1180_1_610 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1180_1_599

@[reducible] noncomputable def ec7940_1180_1_611 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_598

@[reducible] noncomputable def ec7940_1180_1_612 :
    Nat :=
  Nat.add ec7940_1180_1_431 ec7940_1180_1_435

@[reducible] noncomputable def ec7940_1180_1_613 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_24

@[reducible] noncomputable def ec7940_1180_1_614 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1180_1_32) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_75 ec7940_1180_1_136 (ec7940_1180_1_486 p)

@[reducible] noncomputable def ec7940_1180_1_615 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1180_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_55 ec7940_1180_1_136 (ec7940_1180_1_473 p)

@[reducible] noncomputable def ec7940_1180_1_616 :
    Nat :=
  ec7940_1180_1_37 ec7940_1180_1_592

@[reducible] noncomputable def ec7940_1180_1_617 :
    Nat :=
  ec7940_1180_1_11 ec7940_1180_1_593

@[reducible] noncomputable def ec7940_1180_1_618 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1180_1_611

@[reducible] noncomputable def ec7940_1180_1_619 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1180_1_611

@[reducible] noncomputable def ec7940_1180_1_620 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_602 p)

@[reducible] noncomputable def ec7940_1180_1_621 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_338 (ec7940_1180_1_505 p)

@[reducible] noncomputable def ec7940_1180_1_622 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_48

@[reducible] noncomputable def ec7940_1180_1_623 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462231962624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462231962624) ec7940_1180_1_5) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462231962624) ec7940_1180_1_5 (ec7940_1180_1_463 p) ec7940_1180_1_284

@[reducible] noncomputable def ec7940_1180_1_624 :
    Nat :=
  Nat.mul (nat_lit 2) ec7940_1180_1_613

@[reducible] noncomputable def ec7940_1180_1_625 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000012) ec7940_1180_1_2) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000012) ec7940_1180_1_2 (ec7940_1180_1_461 p) ec7940_1180_1_316

@[reducible] noncomputable def ec7940_1180_1_626 :
    Nat :=
  ec7940_1180_1_619 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_627 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_48

@[reducible] noncomputable def ec7940_1180_1_628 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1180_1_613

@[reducible] noncomputable def ec7940_1180_1_629 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1180_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec7940_1180_1_18 ec7940_1180_1_469 ec7940_1180_1_313

@[reducible] noncomputable def ec7940_1180_1_630 :
    Nat :=
  Nat.mul (nat_lit 1) ec7940_1180_1_613

@[reducible] noncomputable def ec7940_1180_1_631 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_68) :=
  ec7940_1180_1_116 ec7940_1180_1_262 ec7940_1180_1_454

@[reducible] noncomputable def ec7940_1180_1_632 :
    Nat :=
  ec7940_1180_1_618 (nat_lit 1)

@[reducible] noncomputable def ec7940_1180_1_633 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1180_1_20) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec7940_1180_1_20 ec7940_1180_1_469 ec7940_1180_1_296

@[reducible] noncomputable def ec7940_1180_1_634 :
    Nat :=
  Nat.mul (nat_lit 594) ec7940_1180_1_606

@[reducible] noncomputable def ec7940_1180_1_635 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_29) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_64 (ec7940_1180_1_460 p) (ec7940_1180_1_309 p)

@[reducible] noncomputable def ec7940_1180_1_636 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_24) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_24 ec7940_1180_1_469 ec7940_1180_1_286

@[reducible] noncomputable def ec7940_1180_1_637 :
    Nat :=
  Nat.add ec7940_1180_1_477 ec7940_1180_1_399

@[reducible] noncomputable def ec7940_1180_1_638 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 255092)) ec7940_1180_1_605

@[reducible] noncomputable def ec7940_1180_1_639 :
    Nat :=
  Nat.mul (nat_lit 70) ec7940_1180_1_626

@[reducible] noncomputable def ec7940_1180_1_640 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec7940_1180_1_632

@[reducible] noncomputable def ec7940_1180_1_641 :
    Nat :=
  Nat.add ec7940_1180_1_362 ec7940_1180_1_511

@[reducible] noncomputable def ec7940_1180_1_642 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_129

@[reducible] noncomputable def ec7940_1180_1_643 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_68) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_422 p (ec7940_1180_1_491 p)

@[reducible] noncomputable def ec7940_1180_1_644 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_26

@[reducible] noncomputable def ec7940_1180_1_645 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_8 (ec7940_1180_1_602 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec7940_1180_1_646 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_26

@[reducible] noncomputable def ec7940_1180_1_647 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_129

@[reducible] noncomputable def ec7940_1180_1_648 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec7940_1180_1_626

@[reducible] noncomputable def ec7940_1180_1_649 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1180_1_626

@[reducible] noncomputable def ec7940_1180_1_650 :
    Nat :=
  Nat.add ec7940_1180_1_471 ec7940_1180_1_425

@[reducible] noncomputable def ec7940_1180_1_652 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_621 p)

@[reducible] noncomputable def ec7940_1180_1_655 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1180_1_122 ec7940_1180_1_570

@[reducible] noncomputable def ec7940_1180_1_657 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7551024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7551024) ec7940_1180_1_6) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7551024) ec7940_1180_1_6 (ec7940_1180_1_515 p) ec7940_1180_1_267

@[reducible] noncomputable def ec7940_1180_1_658 :
    Nat :=
  Nat.add ec7940_1180_1_441 ec7940_1180_1_467

@[reducible] noncomputable def ec7940_1180_1_659 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1180_1_68) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_422 p ec7940_1180_1_527

@[reducible] noncomputable def ec7940_1180_1_660 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_45

@[reducible] noncomputable def ec7940_1180_1_661 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) ec7940_1180_1_9) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_63 (ec7940_1180_1_515 p) ec7940_1180_1_293

@[reducible] noncomputable def ec7940_1180_1_663 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_244

@[reducible] noncomputable def ec7940_1180_1_664 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_244

@[reducible] noncomputable def ec7940_1180_1_667 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_45

@[reducible] noncomputable def ec7940_1180_1_668 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_652 p)

@[reducible] noncomputable def ec7940_1180_1_669 :
    Nat :=
  ec7940_1180_1_37 ec7940_1180_1_641

@[reducible] noncomputable def ec7940_1180_1_670 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4915144198079)) ec7940_1180_1_649

@[reducible] noncomputable def ec7940_1180_1_671 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1180_1_664

@[reducible] noncomputable def ec7940_1180_1_672 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_292

@[reducible] noncomputable def ec7940_1180_1_673 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_121

@[reducible] noncomputable def ec7940_1180_1_674 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_121

@[reducible] noncomputable def ec7940_1180_1_675 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_292

@[reducible] noncomputable def ec7940_1180_1_676 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_423 (ec7940_1180_1_549 p)

@[reducible] noncomputable def ec7940_1180_1_677 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1180_1_667

@[reducible] noncomputable def ec7940_1180_1_679 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1180_1_663

@[reducible] noncomputable def ec7940_1180_1_680 :
    Nat :=
  Nat.mul (nat_lit 1) ec7940_1180_1_660

@[reducible] noncomputable def ec7940_1180_1_682 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1180_1_117) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1180_1_117 ec7940_1180_1_43 ec7940_1180_1_568

@[reducible] noncomputable def ec7940_1180_1_683 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_127 (ec7940_1180_1_635 p)

@[reducible] noncomputable def ec7940_1180_1_685 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_354 p (ec7940_1180_1_571 p)

@[reducible] noncomputable def ec7940_1180_1_687 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_198

@[reducible] noncomputable def ec7940_1180_1_688 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_357

@[reducible] noncomputable def ec7940_1180_1_689 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_676 p)

@[reducible] noncomputable def ec7940_1180_1_690 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_357

@[reducible] noncomputable def ec7940_1180_1_691 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_198

@[reducible] noncomputable def ec7940_1180_1_692 :
    Nat → Nat :=
  Nat.add ec7940_1180_1_688

@[reducible] noncomputable def ec7940_1180_1_695 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec7940_1180_1_251 ec7940_1180_1_631

@[reducible] noncomputable def ec7940_1180_1_699 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_400

@[reducible] noncomputable def ec7940_1180_1_700 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_274

@[reducible] noncomputable def ec7940_1180_1_702 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_274

@[reducible] noncomputable def ec7940_1180_1_703 :
    Nat :=
  Nat.mul (nat_lit 8) ec7940_1180_1_690

@[reducible] noncomputable def ec7940_1180_1_704 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_400

@[reducible] noncomputable def ec7940_1180_1_705 :
    Nat :=
  Nat.add ec7940_1180_1_569 ec7940_1180_1_424

@[reducible] noncomputable def ec7940_1180_1_707 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1180_1_52) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec7940_1180_1_52 ec7940_1180_1_40 ec7940_1180_1_633

@[reducible] noncomputable def ec7940_1180_1_708 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_48 ec7940_1180_1_42 ec7940_1180_1_636

@[reducible] noncomputable def ec7940_1180_1_709 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1180_1_65) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec7940_1180_1_65 ec7940_1180_1_39 ec7940_1180_1_629

@[reducible] noncomputable def ec7940_1180_1_710 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_251 (ec7940_1180_1_643 p)

@[reducible] noncomputable def ec7940_1180_1_715 :
    Nat :=
  Nat.add ec7940_1180_1_612 ec7940_1180_1_368

@[reducible] noncomputable def ec7940_1180_1_717 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_130 (ec7940_1180_1_621 p) ec7940_1180_1_74

@[reducible] noncomputable def ec7940_1180_1_718 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000008) ec7940_1180_1_53) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000008) ec7940_1180_1_53 ec7940_1180_1_136 (ec7940_1180_1_601 p)

@[reducible] noncomputable def ec7940_1180_1_719 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1180_1_652 p) ec7940_1180_1_139

@[reducible] noncomputable def ec7940_1180_1_721 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_349

@[reducible] noncomputable def ec7940_1180_1_722 :
    Nat :=
  ec7940_1180_1_396 ec7940_1180_1_607

@[reducible] noncomputable def ec7940_1180_1_723 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_436

@[reducible] noncomputable def ec7940_1180_1_724 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_436

@[reducible] noncomputable def ec7940_1180_1_725 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_349

@[reducible] noncomputable def ec7940_1180_1_726 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7204548628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7204548628) ec7940_1180_1_16) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7204548628) ec7940_1180_1_16 (ec7940_1180_1_602 p) ec7940_1180_1_289

@[reducible] noncomputable def ec7940_1180_1_730 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8000012) ec7940_1180_1_66) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8000012) ec7940_1180_1_66 (ec7940_1180_1_87 p) (ec7940_1180_1_625 p)

@[reducible] noncomputable def ec7940_1180_1_731 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 16383)) ec7940_1180_1_705

@[reducible] noncomputable def ec7940_1180_1_733 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_251 (ec7940_1180_1_659 p)

@[reducible] noncomputable def ec7940_1180_1_734 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_446

@[reducible] noncomputable def ec7940_1180_1_735 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_414

@[reducible] noncomputable def ec7940_1180_1_736 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_414

@[reducible] noncomputable def ec7940_1180_1_737 :
    Nat :=
  Nat.add ec7940_1180_1_411 ec7940_1180_1_609

@[reducible] noncomputable def ec7940_1180_1_739 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_446

@[reducible] noncomputable def ec7940_1180_1_741 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_28 (ec7940_1180_1_717 p)

@[reducible] noncomputable def ec7940_1180_1_742 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451529472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) ec7940_1180_1_76) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451529472) ec7940_1180_1_76 (ec7940_1180_1_463 p) (ec7940_1180_1_492 p)

@[reducible] noncomputable def ec7940_1180_1_743 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec7940_1180_1_715

@[reducible] noncomputable def ec7940_1180_1_744 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_465

@[reducible] noncomputable def ec7940_1180_1_745 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_465

@[reducible] noncomputable def ec7940_1180_1_746 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_428

@[reducible] noncomputable def ec7940_1180_1_747 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_428

@[reducible] noncomputable def ec7940_1180_1_748 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1180_1_734

@[reducible] noncomputable def ec7940_1180_1_749 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_741 p)

@[reducible] noncomputable def ec7940_1180_1_750 :
    Nat :=
  Nat.add ec7940_1180_1_513 ec7940_1180_1_553

@[reducible] noncomputable def ec7940_1180_1_751 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_442

@[reducible] noncomputable def ec7940_1180_1_757 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1180_1_232 ec7940_1180_1_682

@[reducible] noncomputable def ec7940_1180_1_758 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_475

@[reducible] noncomputable def ec7940_1180_1_759 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_475

@[reducible] noncomputable def ec7940_1180_1_760 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_442

@[reducible] noncomputable def ec7940_1180_1_764 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7551024) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7551024) ec7940_1180_1_70) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7551024) ec7940_1180_1_70 (ec7940_1180_1_175 p) (ec7940_1180_1_657 p)

@[reducible] noncomputable def ec7940_1180_1_766 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) ec7940_1180_1_59) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_585 p (ec7940_1180_1_497 p)

@[reducible] noncomputable def ec7940_1180_1_767 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_749 p)

@[reducible] noncomputable def ec7940_1180_1_768 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097224) ec7940_1180_1_12) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097224) ec7940_1180_1_12 (ec7940_1180_1_652 p) ec7940_1180_1_278

@[reducible] noncomputable def ec7940_1180_1_770 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_31 (ec7940_1180_1_741 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec7940_1180_1_772 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_21 (ec7940_1180_1_741 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec7940_1180_1_773 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_468

@[reducible] noncomputable def ec7940_1180_1_774 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1180_1_110 ec7940_1180_1_707

@[reducible] noncomputable def ec7940_1180_1_775 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_509

@[reducible] noncomputable def ec7940_1180_1_776 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_468

@[reducible] noncomputable def ec7940_1180_1_778 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1180_1_120 ec7940_1180_1_709

@[reducible] noncomputable def ec7940_1180_1_781 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_509

@[reducible] noncomputable def ec7940_1180_1_792 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8000008) ec7940_1180_1_97 (ec7940_1180_1_718 p)

@[reducible] noncomputable def ec7940_1180_1_796 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_26) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_26 (ec7940_1180_1_668 p) ec7940_1180_1_298

@[reducible] noncomputable def ec7940_1180_1_797 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_481

@[reducible] noncomputable def ec7940_1180_1_800 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_538

@[reducible] noncomputable def ec7940_1180_1_802 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_481

@[reducible] noncomputable def ec7940_1180_1_805 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097228) ec7940_1180_1_17) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097228) ec7940_1180_1_17 (ec7940_1180_1_676 p) ec7940_1180_1_280

@[reducible] noncomputable def ec7940_1180_1_806 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_538

@[reducible] noncomputable def ec7940_1180_1_808 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8000012) ec7940_1180_1_108 (ec7940_1180_1_730 p)

@[reducible] noncomputable def ec7940_1180_1_810 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_525

@[reducible] noncomputable def ec7940_1180_1_811 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_525

@[reducible] noncomputable def ec7940_1180_1_812 :
    Nat :=
  ec7940_1180_1_590 ec7940_1180_1_559

@[reducible] noncomputable def ec7940_1180_1_813 :
    Nat :=
  ec7940_1180_1_587 ec7940_1180_1_559

@[reducible] noncomputable def ec7940_1180_1_814 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_129) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_129 ec7940_1180_1_43 ec7940_1180_1_708

@[reducible] noncomputable def ec7940_1180_1_815 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_29) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_64 (ec7940_1180_1_451 p) (ec7940_1180_1_645 p)

@[reducible] noncomputable def ec7940_1180_1_816 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 462231962624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 462231962624) ec7940_1180_1_51) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 462231962624) ec7940_1180_1_51 (ec7940_1180_1_451 p) (ec7940_1180_1_623 p)

@[reducible] noncomputable def ec7940_1180_1_817 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_541

@[reducible] noncomputable def ec7940_1180_1_818 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_541

@[reducible] noncomputable def ec7940_1180_1_819 :
    Nat :=
  Nat.mul (nat_lit 65536) ec7940_1180_1_811

@[reducible] noncomputable def ec7940_1180_1_821 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_201 (ec7940_1180_1_766 p)

@[reducible] noncomputable def ec7940_1180_1_825 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_557

@[reducible] noncomputable def ec7940_1180_1_826 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7551024) ec7940_1180_1_106 (ec7940_1180_1_764 p)

@[reducible] noncomputable def ec7940_1180_1_828 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_557

@[reducible] noncomputable def ec7940_1180_1_837 :
    Nat :=
  Nat.add ec7940_1180_1_595 ec7940_1180_1_594

@[reducible] noncomputable def ec7940_1180_1_838 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_576

@[reducible] noncomputable def ec7940_1180_1_839 :
    Nat :=
  ec7940_1180_1_619 ec7940_1180_1_576

@[reducible] noncomputable def ec7940_1180_1_840 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 451529472) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 451529472) ec7940_1180_1_111) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 451529472) ec7940_1180_1_111 (ec7940_1180_1_150 p) (ec7940_1180_1_742 p)

@[reducible] noncomputable def ec7940_1180_1_841 :
    Nat :=
  ec7940_1180_1_618 ec7940_1180_1_598

@[reducible] noncomputable def ec7940_1180_1_842 :
    Nat :=
  Nat.mul (nat_lit 2) ec7940_1180_1_839

@[reducible] noncomputable def ec7940_1180_1_845 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_127 (ec7940_1180_1_815 p)

@[reducible] noncomputable def ec7940_1180_1_847 :
    Nat :=
  Nat.add ec7940_1180_1_658 ec7940_1180_1_558

@[reducible] noncomputable def ec7940_1180_1_848 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097224) ec7940_1180_1_71) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097224) ec7940_1180_1_71 ec7940_1180_1_139 (ec7940_1180_1_768 p)

@[reducible] noncomputable def ec7940_1180_1_849 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 462231962624) ec7940_1180_1_104 (ec7940_1180_1_816 p)

@[reducible] noncomputable def ec7940_1180_1_854 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1760012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1760012) ec7940_1180_1_59) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_585 p (ec7940_1180_1_661 p)

@[reducible] noncomputable def ec7940_1180_1_856 :
    Nat :=
  Nat.add ec7940_1180_1_610 ec7940_1180_1_628

@[reducible] noncomputable def ec7940_1180_1_858 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1180_1_56) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_128 (ec7940_1180_1_565 p) (ec7940_1180_1_615 p)

@[reducible] noncomputable def ec7940_1180_1_862 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1180_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_99 (ec7940_1180_1_565 p) (ec7940_1180_1_614 p)

@[reducible] noncomputable def ec7940_1180_1_863 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_244) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_244 ec7940_1180_1_40 ec7940_1180_1_814

@[reducible] noncomputable def ec7940_1180_1_864 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7204548628) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7204548628) ec7940_1180_1_61) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7204548628) ec7940_1180_1_61 (ec7940_1180_1_451 p) (ec7940_1180_1_726 p)

@[reducible] noncomputable def ec7940_1180_1_865 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3696)) ec7940_1180_1_856

@[reducible] noncomputable def ec7940_1180_1_873 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 451529472) ec7940_1180_1_199 (ec7940_1180_1_840 p)

@[reducible] noncomputable def ec7940_1180_1_874 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14409097224) ec7940_1180_1_105 (ec7940_1180_1_848 p)

@[reducible] noncomputable def ec7940_1180_1_879 :
    Nat :=
  Nat.add ec7940_1180_1_672 ec7940_1180_1_630

@[reducible] noncomputable def ec7940_1180_1_881 :
    Nat :=
  Nat.add ec7940_1180_1_634 ec7940_1180_1_671

@[reducible] noncomputable def ec7940_1180_1_886 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_204 (ec7940_1180_1_862 p)

@[reducible] noncomputable def ec7940_1180_1_891 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_201 (ec7940_1180_1_854 p)

@[reducible] noncomputable def ec7940_1180_1_900 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_236 (ec7940_1180_1_858 p)

@[reducible] noncomputable def ec7940_1180_1_903 :
    Nat :=
  Nat.add ec7940_1180_1_679 ec7940_1180_1_647

@[reducible] noncomputable def ec7940_1180_1_904 :
    Nat :=
  Nat.add ec7940_1180_1_677 ec7940_1180_1_639

@[reducible] noncomputable def ec7940_1180_1_906 :
    Nat :=
  ec7940_1180_1_692 ec7940_1180_1_624

@[reducible] noncomputable def ec7940_1180_1_908 :
    Nat :=
  Nat.add ec7940_1180_1_646 ec7940_1180_1_680

@[reducible] noncomputable def ec7940_1180_1_909 :
    Nat :=
  Nat.add ec7940_1180_1_640 ec7940_1180_1_674

@[reducible] noncomputable def ec7940_1180_1_911 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 449)) ec7940_1180_1_881

@[reducible] noncomputable def ec7940_1180_1_917 :
    Nat :=
  Nat.add ec7940_1180_1_644 ec7940_1180_1_691

@[reducible] noncomputable def ec7940_1180_1_919 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 7204548628) ec7940_1180_1_133 (ec7940_1180_1_864 p)

@[reducible] noncomputable def ec7940_1180_1_920 :
    Nat :=
  ec7940_1180_1_27 ec7940_1180_1_903

@[reducible] noncomputable def ec7940_1180_1_921 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_45) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_45 ec7940_1180_1_469 (ec7940_1180_1_796 p)

@[reducible] noncomputable def ec7940_1180_1_923 :
    Nat :=
  ec7940_1180_1_1 ec7940_1180_1_909

@[reducible] noncomputable def ec7940_1180_1_924 :
    Nat :=
  ec7940_1180_1_3 ec7940_1180_1_904

@[reducible] noncomputable def ec7940_1180_1_925 :
    Nat :=
  Nat.add ec7940_1180_1_616 ec7940_1180_1_731

@[reducible] noncomputable def ec7940_1180_1_926 :
    Nat :=
  Nat.add ec7940_1180_1_606 ec7940_1180_1_739

@[reducible] noncomputable def ec7940_1180_1_928 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_917

@[reducible] noncomputable def ec7940_1180_1_930 :
    Nat :=
  Nat.add ec7940_1180_1_617 ec7940_1180_1_743

@[reducible] noncomputable def ec7940_1180_1_931 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 111999)) ec7940_1180_1_926

@[reducible] noncomputable def ec7940_1180_1_932 :
    Nat :=
  Nat.add ec7940_1180_1_673 ec7940_1180_1_702

@[reducible] noncomputable def ec7940_1180_1_933 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_336 (ec7940_1180_1_741 p) (ec7940_1180_1_540 p)

@[reducible] noncomputable def ec7940_1180_1_934 :
    Nat :=
  Nat.add ec7940_1180_1_736 ec7940_1180_1_648

@[reducible] noncomputable def ec7940_1180_1_935 :
    Nat :=
  Nat.add ec7940_1180_1_627 ec7940_1180_1_745

@[reducible] noncomputable def ec7940_1180_1_936 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_124 (ec7940_1180_1_565 p) (ec7940_1180_1_749 p)

@[reducible] noncomputable def ec7940_1180_1_937 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_933 p)

@[reducible] noncomputable def ec7940_1180_1_938 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_936 p)

@[reducible] noncomputable def ec7940_1180_1_939 :
    Nat :=
  Nat.add ec7940_1180_1_748 ec7940_1180_1_642

@[reducible] noncomputable def ec7940_1180_1_940 :
    Nat :=
  Nat.add ec7940_1180_1_675 ec7940_1180_1_724

@[reducible] noncomputable def ec7940_1180_1_941 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 14409097228) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 14409097228) ec7940_1180_1_47) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 14409097228) ec7940_1180_1_47 (ec7940_1180_1_549 p) (ec7940_1180_1_805 p)

@[reducible] noncomputable def ec7940_1180_1_942 :
    Nat :=
  ec7940_1180_1_1 ec7940_1180_1_932

@[reducible] noncomputable def ec7940_1180_1_943 :
    Nat :=
  ec7940_1180_1_27 ec7940_1180_1_935

@[reducible] noncomputable def ec7940_1180_1_944 :
    Nat :=
  Nat.add ec7940_1180_1_703 ec7940_1180_1_704

@[reducible] noncomputable def ec7940_1180_1_945 :
    Nat :=
  ec7940_1180_1_7 ec7940_1180_1_940

@[reducible] noncomputable def ec7940_1180_1_946 :
    Nat :=
  ec7940_1180_1_692 ec7940_1180_1_739

@[reducible] noncomputable def ec7940_1180_1_948 :
    Nat :=
  ec7940_1180_1_7 ec7940_1180_1_944

@[reducible] noncomputable def ec7940_1180_1_949 :
    Nat :=
  Nat.add ec7940_1180_1_700 ec7940_1180_1_736

@[reducible] noncomputable def ec7940_1180_1_950 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @Nat.cast Real (@AddMonoidWithOne.toNatCast Real (@AddCommMonoidWithOne.toAddMonoidWithOne Real (@NonAssocSemiring.toAddCommMonoidWithOne Real (@Semiring.toNonAssocSemiring Real Real.semiring)))) (ec7940_1180_1_343 (ec7940_1180_1_717 p) (ec7940_1180_1_540 p))

@[reducible] noncomputable def ec7940_1180_1_951 :
    Nat :=
  Nat.add ec7940_1180_1_758 ec7940_1180_1_688

@[reducible] noncomputable def ec7940_1180_1_952 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1180_1_950 p)

@[reducible] noncomputable def ec7940_1180_1_953 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1180_1_32) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_75 (ec7940_1180_1_652 p) (ec7940_1180_1_770 p)

@[reducible] noncomputable def ec7940_1180_1_954 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1180_1_13) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_55 (ec7940_1180_1_652 p) (ec7940_1180_1_772 p)

@[reducible] noncomputable def ec7940_1180_1_955 :
    Nat :=
  ec7940_1180_1_1 ec7940_1180_1_949

@[reducible] noncomputable def ec7940_1180_1_958 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 14409097228) ec7940_1180_1_109 (ec7940_1180_1_941 p)

@[reducible] noncomputable def ec7940_1180_1_960 :
    Nat :=
  Nat.add ec7940_1180_1_721 ec7940_1180_1_747

@[reducible] noncomputable def ec7940_1180_1_962 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_121) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_121 ec7940_1180_1_152 (ec7940_1180_1_921 p)

@[reducible] noncomputable def ec7940_1180_1_963 :
    Nat :=
  ec7940_1180_1_27 ec7940_1180_1_951

@[reducible] noncomputable def ec7940_1180_1_965 :
    Nat :=
  Nat.add ec7940_1180_1_699 ec7940_1180_1_775

@[reducible] noncomputable def ec7940_1180_1_966 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_960

@[reducible] noncomputable def ec7940_1180_1_967 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_8 (ec7940_1180_1_952 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec7940_1180_1_968 :
    Nat :=
  Nat.add ec7940_1180_1_760 ec7940_1180_1_736

@[reducible] noncomputable def ec7940_1180_1_969 :
    Nat :=
  ec7940_1180_1_7 ec7940_1180_1_965

@[reducible] noncomputable def ec7940_1180_1_971 :
    Nat :=
  Nat.add ec7940_1180_1_744 ec7940_1180_1_759

@[reducible] noncomputable def ec7940_1180_1_972 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_292) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_292 (ec7940_1180_1_458 p) ec7940_1180_1_863

@[reducible] noncomputable def ec7940_1180_1_973 :
    Nat :=
  Nat.add ec7940_1180_1_838 ec7940_1180_1_660

@[reducible] noncomputable def ec7940_1180_1_974 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_968

@[reducible] noncomputable def ec7940_1180_1_975 :
    Nat :=
  Nat.add ec7940_1180_1_746 ec7940_1180_1_773

@[reducible] noncomputable def ec7940_1180_1_976 :
    Nat :=
  ec7940_1180_1_27 ec7940_1180_1_971

@[reducible] noncomputable def ec7940_1180_1_977 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 4915199)) ec7940_1180_1_973

@[reducible] noncomputable def ec7940_1180_1_978 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_975

@[reducible] noncomputable def ec7940_1180_1_979 :
    Nat :=
  Nat.add ec7940_1180_1_725 ec7940_1180_1_839

@[reducible] noncomputable def ec7940_1180_1_980 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1180_1_69) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_99 ec7940_1180_1_139 (ec7940_1180_1_953 p)

@[reducible] noncomputable def ec7940_1180_1_981 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1180_1_56) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_128 ec7940_1180_1_139 (ec7940_1180_1_954 p)

@[reducible] noncomputable def ec7940_1180_1_982 :
    Nat :=
  Nat.add ec7940_1180_1_817 ec7940_1180_1_751

@[reducible] noncomputable def ec7940_1180_1_983 :
    Nat :=
  Nat.add ec7940_1180_1_800 ec7940_1180_1_812

@[reducible] noncomputable def ec7940_1180_1_984 :
    Nat :=
  Nat.add ec7940_1180_1_810 ec7940_1180_1_797

@[reducible] noncomputable def ec7940_1180_1_985 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_982

@[reducible] noncomputable def ec7940_1180_1_987 :
    Nat :=
  Nat.add ec7940_1180_1_911 ec7940_1180_1_638

@[reducible] noncomputable def ec7940_1180_1_989 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_236 (ec7940_1180_1_981 p)

@[reducible] noncomputable def ec7940_1180_1_994 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_204 (ec7940_1180_1_980 p)

@[reducible] noncomputable def ec7940_1180_1_1001 :
    Nat :=
  Nat.add ec7940_1180_1_818 ec7940_1180_1_828

@[reducible] noncomputable def ec7940_1180_1_1002 :
    Nat :=
  Nat.add ec7940_1180_1_939 ec7940_1180_1_622

@[reducible] noncomputable def ec7940_1180_1_1003 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_357) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_357 (ec7940_1180_1_175 p) (ec7940_1180_1_972 p)

@[reducible] noncomputable def ec7940_1180_1_1005 :
    Nat :=
  ec7940_1180_1_27 ec7940_1180_1_1002

@[reducible] noncomputable def ec7940_1180_1_1006 :
    Nat :=
  Nat.add ec7940_1180_1_825 ec7940_1180_1_842

@[reducible] noncomputable def ec7940_1180_1_1007 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_29) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1180_1_64 (ec7940_1180_1_526 p) (ec7940_1180_1_967 p)

@[reducible] noncomputable def ec7940_1180_1_1008 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_1006

@[reducible] noncomputable def ec7940_1180_1_1010 :
    Nat :=
  Nat.add ec7940_1180_1_806 ec7940_1180_1_879

@[reducible] noncomputable def ec7940_1180_1_1011 :
    Nat :=
  ec7940_1180_1_7 ec7940_1180_1_1010

@[reducible] noncomputable def ec7940_1180_1_1012 :
    Nat :=
  Nat.add ec7940_1180_1_813 ec7940_1180_1_906

@[reducible] noncomputable def ec7940_1180_1_1013 :
    Nat :=
  Nat.add ec7940_1180_1_723 ec7940_1180_1_946

@[reducible] noncomputable def ec7940_1180_1_1014 :
    Nat :=
  ec7940_1180_1_7 ec7940_1180_1_1012

@[reducible] noncomputable def ec7940_1180_1_1015 :
    Nat :=
  ec7940_1180_1_7 ec7940_1180_1_1013

@[reducible] noncomputable def ec7940_1180_1_1017 :
    Nat :=
  Nat.add ec7940_1180_1_841 ec7940_1180_1_908

@[reducible] noncomputable def ec7940_1180_1_1018 :
    Nat :=
  Nat.add ec7940_1180_1_819 ec7940_1180_1_934

@[reducible] noncomputable def ec7940_1180_1_1019 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_1017

@[reducible] noncomputable def ec7940_1180_1_1020 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 24)) ec7940_1180_1_1018

@[reducible] noncomputable def ec7940_1180_1_1021 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_198) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_198 (ec7940_1180_1_689 p) (ec7940_1180_1_962 p)

@[reducible] noncomputable def ec7940_1180_1_1024 :
    Nat :=
  Nat.add ec7940_1180_1_687 ec7940_1180_1_979

@[reducible] noncomputable def ec7940_1180_1_1026 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_1024

@[reducible] noncomputable def ec7940_1180_1_1029 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_54) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec7940_1180_1_54 (ec7940_1180_1_472 p) (ec7940_1180_1_1007 p)

@[reducible] noncomputable def ec7940_1180_1_1030 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_400) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_400 (ec7940_1180_1_512 p) (ec7940_1180_1_1003 p)

@[reducible] noncomputable def ec7940_1180_1_1031 :
    Nat :=
  Nat.add ec7940_1180_1_865 ec7940_1180_1_948

@[reducible] noncomputable def ec7940_1180_1_1032 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_274) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_274 (ec7940_1180_1_89 p) (ec7940_1180_1_1021 p)

@[reducible] noncomputable def ec7940_1180_1_1033 :
    Nat :=
  Nat.add ec7940_1180_1_776 ec7940_1180_1_984

@[reducible] noncomputable def ec7940_1180_1_1034 :
    Nat :=
  Nat.add ec7940_1180_1_781 ec7940_1180_1_983

@[reducible] noncomputable def ec7940_1180_1_1035 :
    Nat :=
  Nat.add ec7940_1180_1_924 ec7940_1180_1_942

@[reducible] noncomputable def ec7940_1180_1_1036 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_1033

@[reducible] noncomputable def ec7940_1180_1_1037 :
    Nat :=
  ec7940_1180_1_7 ec7940_1180_1_1034

@[reducible] noncomputable def ec7940_1180_1_1040 :
    Nat :=
  Nat.add ec7940_1180_1_945 ec7940_1180_1_931

@[reducible] noncomputable def ec7940_1180_1_1041 :
    Nat :=
  Nat.add ec7940_1180_1_955 ec7940_1180_1_923

@[reducible] noncomputable def ec7940_1180_1_1042 :
    Nat :=
  Nat.add ec7940_1180_1_802 ec7940_1180_1_1001

@[reducible] noncomputable def ec7940_1180_1_1044 :
    Nat :=
  ec7940_1180_1_0 ec7940_1180_1_1042

@[reducible] noncomputable def ec7940_1180_1_1045 :
    Nat :=
  Nat.add ec7940_1180_1_920 ec7940_1180_1_976

@[reducible] noncomputable def ec7940_1180_1_1046 :
    Nat :=
  Nat.add ec7940_1180_1_974 ec7940_1180_1_928

@[reducible] noncomputable def ec7940_1180_1_1048 :
    Nat :=
  Nat.add ec7940_1180_1_1020 ec7940_1180_1_670

@[reducible] noncomputable def ec7940_1180_1_1052 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_436) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_436 (ec7940_1180_1_488 p) (ec7940_1180_1_1030 p)

@[reducible] noncomputable def ec7940_1180_1_1053 :
    Nat :=
  Nat.add ec7940_1180_1_966 ec7940_1180_1_978

@[reducible] noncomputable def ec7940_1180_1_1054 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_349) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_349 (ec7940_1180_1_563 p) (ec7940_1180_1_1032 p)

@[reducible] noncomputable def ec7940_1180_1_1057 :
    Nat :=
  Nat.add ec7940_1180_1_943 ec7940_1180_1_1005

@[reducible] noncomputable def ec7940_1180_1_1063 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_446) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_446 ec7940_1180_1_39 (ec7940_1180_1_1052 p)

@[reducible] noncomputable def ec7940_1180_1_1065 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_414) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_414 (ec7940_1180_1_87 p) (ec7940_1180_1_1054 p)

@[reducible] noncomputable def ec7940_1180_1_1066 :
    Nat :=
  Nat.add ec7940_1180_1_1008 ec7940_1180_1_977

@[reducible] noncomputable def ec7940_1180_1_1071 :
    Nat :=
  Nat.add ec7940_1180_1_963 ec7940_1180_1_1015

@[reducible] noncomputable def ec7940_1180_1_1072 :
    Nat :=
  Nat.add ec7940_1180_1_969 ec7940_1180_1_1014

@[reducible] noncomputable def ec7940_1180_1_1074 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_118) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec7940_1180_1_118 (ec7940_1180_1_937 p) (ec7940_1180_1_1029 p)

@[reducible] noncomputable def ec7940_1180_1_1077 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_465) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_465 ec7940_1180_1_262 (ec7940_1180_1_1063 p)

@[reducible] noncomputable def ec7940_1180_1_1079 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_428) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_428 (ec7940_1180_1_596 p) (ec7940_1180_1_1065 p)

@[reducible] noncomputable def ec7940_1180_1_1081 :
    Nat :=
  Nat.add ec7940_1180_1_987 ec7940_1180_1_1031

@[reducible] noncomputable def ec7940_1180_1_1082 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_475) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_475 (ec7940_1180_1_159 p) (ec7940_1180_1_1077 p)

@[reducible] noncomputable def ec7940_1180_1_1085 :
    Nat :=
  Nat.add ec7940_1180_1_985 ec7940_1180_1_1044

@[reducible] noncomputable def ec7940_1180_1_1086 :
    Nat :=
  Nat.add ec7940_1180_1_1026 ec7940_1180_1_1019

@[reducible] noncomputable def ec7940_1180_1_1087 :
    Nat :=
  Nat.add ec7940_1180_1_1037 ec7940_1180_1_1011

@[reducible] noncomputable def ec7940_1180_1_1088 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_442) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_442 (ec7940_1180_1_229 p) (ec7940_1180_1_1079 p)

@[reducible] noncomputable def ec7940_1180_1_1096 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1180_1_191) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec7940_1180_1_191 (ec7940_1180_1_936 p) (ec7940_1180_1_1074 p)

@[reducible] noncomputable def ec7940_1180_1_1099 :
    Nat :=
  Nat.add ec7940_1180_1_1048 ec7940_1180_1_1035

@[reducible] noncomputable def ec7940_1180_1_1100 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1180_1_331 (ec7940_1180_1_1096 p)

@[reducible] noncomputable def ec7940_1180_1_1107 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_468) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_468 (ec7940_1180_1_620 p) (ec7940_1180_1_1088 p)

@[reducible] noncomputable def ec7940_1180_1_1108 :
    Nat :=
  Nat.add ec7940_1180_1_1041 ec7940_1180_1_1046

@[reducible] noncomputable def ec7940_1180_1_1110 :
    Nat :=
  Nat.add ec7940_1180_1_1040 ec7940_1180_1_1057

@[reducible] noncomputable def ec7940_1180_1_1111 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_509) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_509 (ec7940_1180_1_938 p) (ec7940_1180_1_1082 p)

@[reducible] noncomputable def ec7940_1180_1_1112 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_481) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_481 (ec7940_1180_1_474 p) (ec7940_1180_1_1107 p)

@[reducible] noncomputable def ec7940_1180_1_1115 :
    Nat :=
  Nat.add ec7940_1180_1_1045 ec7940_1180_1_1071

@[reducible] noncomputable def ec7940_1180_1_1118 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_525) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_525 (ec7940_1180_1_175 p) (ec7940_1180_1_1112 p)

@[reducible] noncomputable def ec7940_1180_1_1119 :
    Nat :=
  Nat.add ec7940_1180_1_1053 ec7940_1180_1_1066

@[reducible] noncomputable def ec7940_1180_1_1120 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_538) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_538 (ec7940_1180_1_591 p) (ec7940_1180_1_1111 p)

@[reducible] noncomputable def ec7940_1180_1_1121 :
    Nat :=
  Nat.add ec7940_1180_1_1036 ec7940_1180_1_1086

@[reducible] noncomputable def ec7940_1180_1_1122 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_541) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_541 (ec7940_1180_1_150 p) (ec7940_1180_1_1118 p)

@[reducible] noncomputable def ec7940_1180_1_1123 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_557) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_557 ec7940_1180_1_41 (ec7940_1180_1_1122 p)

@[reducible] noncomputable def ec7940_1180_1_1125 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 3945572) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 3945572) ec7940_1180_1_559) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 3945572) ec7940_1180_1_559 (ec7940_1180_1_767 p) (ec7940_1180_1_1120 p)

@[reducible] noncomputable def ec7940_1180_1_1126 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_576) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_576 ec7940_1180_1_39 (ec7940_1180_1_1123 p)

@[reducible] noncomputable def ec7940_1180_1_1127 :
    Nat :=
  Nat.add ec7940_1180_1_1087 ec7940_1180_1_1072

@[reducible] noncomputable def ec7940_1180_1_1131 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3945572) ec7940_1180_1_583 (ec7940_1180_1_1125 p)

@[reducible] noncomputable def ec7940_1180_1_1147 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19660883500600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19660883500600) ec7940_1180_1_598) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19660883500600) ec7940_1180_1_598 (ec7940_1180_1_749 p) (ec7940_1180_1_1126 p)

@[reducible] noncomputable def ec7940_1180_1_1151 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 19660883500600) ec7940_1180_1_611 (ec7940_1180_1_1147 p)

@[reducible] noncomputable def ec7940_1180_1_1161 :
    Nat :=
  Nat.add ec7940_1180_1_1081 ec7940_1180_1_1110

@[reducible] noncomputable def ec7940_1180_1_1164 :
    Nat :=
  Nat.add ec7940_1180_1_1099 ec7940_1180_1_1108

@[reducible] noncomputable def ec7940_1180_1_1165 :
    Nat :=
  Nat.add ec7940_1180_1_1085 ec7940_1180_1_1121

@[reducible] noncomputable def ec7940_1180_1_1172 :
    Nat :=
  Nat.add ec7940_1180_1_1115 ec7940_1180_1_1127

@[reducible] noncomputable def ec7940_1180_1_1175 :
    Nat :=
  Nat.add ec7940_1180_1_1119 ec7940_1180_1_1165

@[reducible] noncomputable def ec7940_1335_1_0 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1335_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_2 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088264) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_5 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_6 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1335_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_9 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_11 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_13 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_15 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088288) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_20 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956039680) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_25 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_26 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_27 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_28 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 7) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_29 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_31 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1335_1_18

@[reducible] noncomputable def ec7940_1335_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec7940_1335_1_9

@[reducible] noncomputable def ec7940_1335_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1335_1_7

@[reducible] noncomputable def ec7940_1335_1_34 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1335_1_1

@[reducible] noncomputable def ec7940_1335_1_35 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_17 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base p)

@[reducible] noncomputable def ec7940_1335_1_37 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088288) ec7940_1335_1_16

@[reducible] noncomputable def ec7940_1335_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_8

@[reducible] noncomputable def ec7940_1335_1_40 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956039680) ec7940_1335_1_22

@[reducible] noncomputable def ec7940_1335_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1335_1_2

@[reducible] noncomputable def ec7940_1335_1_42 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088264) ec7940_1335_1_3

@[reducible] noncomputable def ec7940_1335_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec7940_1335_1_5

@[reducible] noncomputable def ec7940_1335_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1335_1_13

@[reducible] noncomputable def ec7940_1335_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1335_1_10

@[reducible] noncomputable def ec7940_1335_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1335_1_15

@[reducible] noncomputable def ec7940_1335_1_49 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1335_1_19

@[reducible] noncomputable def ec7940_1335_1_50 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1335_1_23

@[reducible] noncomputable def ec7940_1335_1_53 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1335_1_15 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1335_1_15) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec7940_1335_1_15

@[reducible] noncomputable def ec7940_1335_1_54 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1335_1_19 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1335_1_19) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec7940_1335_1_19

@[reducible] noncomputable def ec7940_1335_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) ec7940_1335_1_11

@[reducible] noncomputable def ec7940_1335_1_57 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1335_1_29

@[reducible] noncomputable def ec7940_1335_1_58 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_32

@[reducible] noncomputable def ec7940_1335_1_59 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) ec7940_1335_1_25

@[reducible] noncomputable def ec7940_1335_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_41

@[reducible] noncomputable def ec7940_1335_1_63 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_17 (ec7940_1335_1_0 p)

@[reducible] noncomputable def ec7940_1335_1_65 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6400) ec7940_1335_1_27

@[reducible] noncomputable def ec7940_1335_1_66 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1335_1_29

@[reducible] noncomputable def ec7940_1335_1_67 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec7940_1335_1_29

@[reducible] noncomputable def ec7940_1335_1_68 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_41

@[reducible] noncomputable def ec7940_1335_1_69 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1335_1_25

@[reducible] noncomputable def ec7940_1335_1_70 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_44

@[reducible] noncomputable def ec7940_1335_1_71 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1335_1_26

@[reducible] noncomputable def ec7940_1335_1_72 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_44

@[reducible] noncomputable def ec7940_1335_1_73 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_32

@[reducible] noncomputable def ec7940_1335_1_74 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_17 (ec7940_1335_1_6 p)

@[reducible] noncomputable def ec7940_1335_1_75 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1335_1_49 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1335_1_49) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec7940_1335_1_49

@[reducible] noncomputable def ec7940_1335_1_76 :
    Nat :=
  ec7940_1335_1_58 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_77 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_35 p)

@[reducible] noncomputable def ec7940_1335_1_78 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1335_1_48 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1335_1_48) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec7940_1335_1_48

@[reducible] noncomputable def ec7940_1335_1_79 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1335_1_31

@[reducible] noncomputable def ec7940_1335_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088264) ec7940_1335_1_42

@[reducible] noncomputable def ec7940_1335_1_81 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_38

@[reducible] noncomputable def ec7940_1335_1_82 :
    Nat :=
  ec7940_1335_1_61 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1335_1_46

@[reducible] noncomputable def ec7940_1335_1_84 :
    Nat :=
  ec7940_1335_1_72 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1335_1_49

@[reducible] noncomputable def ec7940_1335_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1335_1_34

@[reducible] noncomputable def ec7940_1335_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1335_1_48

@[reducible] noncomputable def ec7940_1335_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1335_1_33

@[reducible] noncomputable def ec7940_1335_1_90 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088288) ec7940_1335_1_37

@[reducible] noncomputable def ec7940_1335_1_92 :
    Nat :=
  ec7940_1335_1_68 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956039680) ec7940_1335_1_40

@[reducible] noncomputable def ec7940_1335_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1335_1_50

@[reducible] noncomputable def ec7940_1335_1_95 :
    Nat :=
  ec7940_1335_1_73 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_96 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1335_1_45

@[reducible] noncomputable def ec7940_1335_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) ec7940_1335_1_56

@[reducible] noncomputable def ec7940_1335_1_98 :
    Nat :=
  ec7940_1335_1_70 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_99 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec7940_1335_1_60

@[reducible] noncomputable def ec7940_1335_1_100 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_83

@[reducible] noncomputable def ec7940_1335_1_102 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_80

@[reducible] noncomputable def ec7940_1335_1_103 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_74 p)

@[reducible] noncomputable def ec7940_1335_1_104 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec7940_1335_1_60

@[reducible] noncomputable def ec7940_1335_1_105 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_83

@[reducible] noncomputable def ec7940_1335_1_106 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_63 p)

@[reducible] noncomputable def ec7940_1335_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_85

@[reducible] noncomputable def ec7940_1335_1_109 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_96

@[reducible] noncomputable def ec7940_1335_1_110 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 61479) ec7940_1335_1_60

@[reducible] noncomputable def ec7940_1335_1_111 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_88

@[reducible] noncomputable def ec7940_1335_1_112 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_89

@[reducible] noncomputable def ec7940_1335_1_114 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_85

@[reducible] noncomputable def ec7940_1335_1_115 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_93

@[reducible] noncomputable def ec7940_1335_1_117 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 13) ec7940_1335_1_60

@[reducible] noncomputable def ec7940_1335_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5272064) ec7940_1335_1_60

@[reducible] noncomputable def ec7940_1335_1_119 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 753152) ec7940_1335_1_60

@[reducible] noncomputable def ec7940_1335_1_120 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_90

@[reducible] noncomputable def ec7940_1335_1_121 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_87

@[reducible] noncomputable def ec7940_1335_1_122 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_90

@[reducible] noncomputable def ec7940_1335_1_123 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3519) ec7940_1335_1_60

@[reducible] noncomputable def ec7940_1335_1_124 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_96

@[reducible] noncomputable def ec7940_1335_1_125 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_97

@[reducible] noncomputable def ec7940_1335_1_127 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_89

@[reducible] noncomputable def ec7940_1335_1_129 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_97

@[reducible] noncomputable def ec7940_1335_1_130 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec7940_1335_1_60

@[reducible] noncomputable def ec7940_1335_1_131 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_88

@[reducible] noncomputable def ec7940_1335_1_132 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_93

@[reducible] noncomputable def ec7940_1335_1_133 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_80

@[reducible] noncomputable def ec7940_1335_1_134 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_87

@[reducible] noncomputable def ec7940_1335_1_136 :
    Nat :=
  ec7940_1335_1_107 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_137 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1335_1_84

@[reducible] noncomputable def ec7940_1335_1_138 :
    Nat :=
  ec7940_1335_1_109 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_139 :
    Nat :=
  ec7940_1335_1_70 ec7940_1335_1_5

@[reducible] noncomputable def ec7940_1335_1_141 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1335_1_82

@[reducible] noncomputable def ec7940_1335_1_142 :
    Nat :=
  ec7940_1335_1_102 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_143 :
    Nat :=
  ec7940_1335_1_131 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_144 :
    Nat :=
  Nat.mul (nat_lit 1000000) ec7940_1335_1_92

@[reducible] noncomputable def ec7940_1335_1_145 :
    Nat :=
  ec7940_1335_1_114 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_146 :
    Nat :=
  ec7940_1335_1_127 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_147 :
    Nat :=
  ec7940_1335_1_100 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_149 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1335_1_95

@[reducible] noncomputable def ec7940_1335_1_150 :
    Nat :=
  ec7940_1335_1_132 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_151 :
    Nat :=
  ec7940_1335_1_105 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_152 :
    Nat :=
  ec7940_1335_1_115 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_153 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1335_1_88 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1335_1_88

@[reducible] noncomputable def ec7940_1335_1_154 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) ec7940_1335_1_85 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec7940_1335_1_85

@[reducible] noncomputable def ec7940_1335_1_156 :
    Nat :=
  ec7940_1335_1_73 ec7940_1335_1_9

@[reducible] noncomputable def ec7940_1335_1_158 :
    Nat :=
  ec7940_1335_1_124 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_159 :
    Nat :=
  ec7940_1335_1_112 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_162 :
    Nat :=
  ec7940_1335_1_125 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_163 :
    Nat :=
  ec7940_1335_1_120 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_164 :
    Nat :=
  ec7940_1335_1_122 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_165 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_77 p)

@[reducible] noncomputable def ec7940_1335_1_166 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1335_1_94

@[reducible] noncomputable def ec7940_1335_1_167 :
    Nat :=
  ec7940_1335_1_134 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_168 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_81

@[reducible] noncomputable def ec7940_1335_1_169 :
    Nat :=
  ec7940_1335_1_111 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_170 :
    Nat :=
  ec7940_1335_1_121 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_171 :
    Nat :=
  Nat.mul (nat_lit 13) ec7940_1335_1_76

@[reducible] noncomputable def ec7940_1335_1_173 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1335_1_79

@[reducible] noncomputable def ec7940_1335_1_174 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1335_1_98

@[reducible] noncomputable def ec7940_1335_1_177 :
    Nat :=
  ec7940_1335_1_133 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_178 :
    Nat :=
  ec7940_1335_1_61 ec7940_1335_1_2

@[reducible] noncomputable def ec7940_1335_1_179 :
    Nat :=
  ec7940_1335_1_129 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_180 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1335_1_106 p)

@[reducible] noncomputable def ec7940_1335_1_181 :
    Nat → Nat :=
  Nat.add ec7940_1335_1_136

@[reducible] noncomputable def ec7940_1335_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_166

@[reducible] noncomputable def ec7940_1335_1_183 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_166

@[reducible] noncomputable def ec7940_1335_1_184 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1335_1_103 p)

@[reducible] noncomputable def ec7940_1335_1_185 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1335_1_101

@[reducible] noncomputable def ec7940_1335_1_186 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1335_1_106 p)

@[reducible] noncomputable def ec7940_1335_1_187 :
    Nat :=
  ec7940_1335_1_115 ec7940_1335_1_22

@[reducible] noncomputable def ec7940_1335_1_188 :
    Nat :=
  Nat.mul (nat_lit 5272064) ec7940_1335_1_177

@[reducible] noncomputable def ec7940_1335_1_189 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31224))

@[reducible] noncomputable def ec7940_1335_1_190 :
    Nat :=
  ec7940_1335_1_102 ec7940_1335_1_3

@[reducible] noncomputable def ec7940_1335_1_191 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1335_1_145

@[reducible] noncomputable def ec7940_1335_1_193 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1335_1_150

@[reducible] noncomputable def ec7940_1335_1_194 :
    Nat :=
  ec7940_1335_1_124 ec7940_1335_1_13

@[reducible] noncomputable def ec7940_1335_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956039680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956039680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956039680) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 956039680))

@[reducible] noncomputable def ec7940_1335_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088288) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088288) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21088288))

@[reducible] noncomputable def ec7940_1335_1_197 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1335_1_142

@[reducible] noncomputable def ec7940_1335_1_198 :
    Nat :=
  ec7940_1335_1_100 ec7940_1335_1_10

@[reducible] noncomputable def ec7940_1335_1_199 :
    Nat :=
  Nat.mul (nat_lit 753152) ec7940_1335_1_164

@[reducible] noncomputable def ec7940_1335_1_200 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088264) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088264) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 21088264))

@[reducible] noncomputable def ec7940_1335_1_201 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

@[reducible] noncomputable def ec7940_1335_1_202 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1335_1_138

@[reducible] noncomputable def ec7940_1335_1_203 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1335_1_143

@[reducible] noncomputable def ec7940_1335_1_204 :
    Nat :=
  ec7940_1335_1_107 ec7940_1335_1_19

@[reducible] noncomputable def ec7940_1335_1_205 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec7940_1335_1_206 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec7940_1335_1_207 :
    Nat :=
  ec7940_1335_1_120 ec7940_1335_1_16

@[reducible] noncomputable def ec7940_1335_1_208 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec7940_1335_1_152

@[reducible] noncomputable def ec7940_1335_1_209 :
    Nat :=
  ec7940_1335_1_129 ec7940_1335_1_11

@[reducible] noncomputable def ec7940_1335_1_210 :
    Nat :=
  ec7940_1335_1_111 ec7940_1335_1_15

@[reducible] noncomputable def ec7940_1335_1_211 :
    Nat :=
  ec7940_1335_1_112 ec7940_1335_1_7

@[reducible] noncomputable def ec7940_1335_1_212 :
    Nat :=
  Nat.mul (nat_lit 20493) ec7940_1335_1_167

@[reducible] noncomputable def ec7940_1335_1_213 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec7940_1335_1_214 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec7940_1335_1_215 :
    Nat :=
  ec7940_1335_1_105 ec7940_1335_1_10

@[reducible] noncomputable def ec7940_1335_1_216 :
    Nat :=
  ec7940_1335_1_182 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_217 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 56))

@[reducible] noncomputable def ec7940_1335_1_218 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1335_1_169

@[reducible] noncomputable def ec7940_1335_1_219 :
    Nat :=
  ec7940_1335_1_125 ec7940_1335_1_11

@[reducible] noncomputable def ec7940_1335_1_220 :
    Nat :=
  Nat.mul (nat_lit 3519) ec7940_1335_1_179

@[reducible] noncomputable def ec7940_1335_1_221 :
    Nat :=
  Nat.mul (nat_lit 13) ec7940_1335_1_142

@[reducible] noncomputable def ec7940_1335_1_222 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec7940_1335_1_223 :
    Nat :=
  ec7940_1335_1_114 ec7940_1335_1_19

@[reducible] noncomputable def ec7940_1335_1_224 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1335_1_151

@[reducible] noncomputable def ec7940_1335_1_225 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec7940_1335_1_59 ec7940_1335_1_27

@[reducible] noncomputable def ec7940_1335_1_226 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec7940_1335_1_60 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec7940_1335_1_227 :
    Nat :=
  ec7940_1335_1_134 ec7940_1335_1_1

@[reducible] noncomputable def ec7940_1335_1_228 :
    Nat :=
  ec7940_1335_1_109 ec7940_1335_1_13

@[reducible] noncomputable def ec7940_1335_1_229 :
    Nat :=
  ec7940_1335_1_131 ec7940_1335_1_15

@[reducible] noncomputable def ec7940_1335_1_230 :
    Nat :=
  ec7940_1335_1_121 ec7940_1335_1_1

@[reducible] noncomputable def ec7940_1335_1_231 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_168

@[reducible] noncomputable def ec7940_1335_1_232 :
    Nat :=
  ec7940_1335_1_127 ec7940_1335_1_7

@[reducible] noncomputable def ec7940_1335_1_233 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1335_1_173

@[reducible] noncomputable def ec7940_1335_1_234 :
    Nat :=
  ec7940_1335_1_183 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_235 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 999999)) ec7940_1335_1_141

@[reducible] noncomputable def ec7940_1335_1_236 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec7940_1335_1_185

@[reducible] noncomputable def ec7940_1335_1_237 :
    Nat :=
  ec7940_1335_1_4 ec7940_1335_1_174

@[reducible] noncomputable def ec7940_1335_1_238 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_233

@[reducible] noncomputable def ec7940_1335_1_239 :
    Nat → Nat :=
  Nat.add ec7940_1335_1_203

@[reducible] noncomputable def ec7940_1335_1_240 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_233

@[reducible] noncomputable def ec7940_1335_1_241 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12)) ec7940_1335_1_149

@[reducible] noncomputable def ec7940_1335_1_247 :
    Nat :=
  ec7940_1335_1_111 ec7940_1335_1_48

@[reducible] noncomputable def ec7940_1335_1_248 :
    Nat :=
  ec7940_1335_1_129 ec7940_1335_1_56

@[reducible] noncomputable def ec7940_1335_1_249 :
    Nat :=
  ec7940_1335_1_109 ec7940_1335_1_45

@[reducible] noncomputable def ec7940_1335_1_250 :
    Nat :=
  ec7940_1335_1_127 ec7940_1335_1_33

@[reducible] noncomputable def ec7940_1335_1_251 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_231

@[reducible] noncomputable def ec7940_1335_1_252 :
    Nat :=
  ec7940_1335_1_107 ec7940_1335_1_49

@[reducible] noncomputable def ec7940_1335_1_253 :
    Nat :=
  Nat.mul (nat_lit 594) ec7940_1335_1_228

@[reducible] noncomputable def ec7940_1335_1_254 :
    Nat :=
  ec7940_1335_1_105 ec7940_1335_1_46

@[reducible] noncomputable def ec7940_1335_1_255 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1335_1_210

@[reducible] noncomputable def ec7940_1335_1_256 :
    Nat :=
  ec7940_1335_1_131 ec7940_1335_1_48

@[reducible] noncomputable def ec7940_1335_1_257 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1335_1_194

@[reducible] noncomputable def ec7940_1335_1_258 :
    Nat :=
  ec7940_1335_1_114 ec7940_1335_1_49

@[reducible] noncomputable def ec7940_1335_1_259 :
    Nat :=
  ec7940_1335_1_133 ec7940_1335_1_42

@[reducible] noncomputable def ec7940_1335_1_260 :
    Nat :=
  ec7940_1335_1_120 ec7940_1335_1_37

@[reducible] noncomputable def ec7940_1335_1_261 :
    Nat :=
  ec7940_1335_1_124 ec7940_1335_1_45

@[reducible] noncomputable def ec7940_1335_1_262 :
    Nat :=
  ec7940_1335_1_134 ec7940_1335_1_34

@[reducible] noncomputable def ec7940_1335_1_263 :
    Nat :=
  ec7940_1335_1_240 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_264 :
    Nat :=
  ec7940_1335_1_125 ec7940_1335_1_56

@[reducible] noncomputable def ec7940_1335_1_265 :
    Nat :=
  ec7940_1335_1_121 ec7940_1335_1_34

@[reducible] noncomputable def ec7940_1335_1_266 :
    Nat :=
  ec7940_1335_1_122 ec7940_1335_1_37

@[reducible] noncomputable def ec7940_1335_1_267 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1335_1_216

@[reducible] noncomputable def ec7940_1335_1_268 :
    Nat :=
  ec7940_1335_1_100 ec7940_1335_1_46

@[reducible] noncomputable def ec7940_1335_1_269 :
    Nat :=
  Nat.mul (nat_lit 61479) ec7940_1335_1_216

@[reducible] noncomputable def ec7940_1335_1_270 :
    Nat :=
  ec7940_1335_1_182 ec7940_1335_1_23

@[reducible] noncomputable def ec7940_1335_1_271 :
    Nat :=
  ec7940_1335_1_183 ec7940_1335_1_23

@[reducible] noncomputable def ec7940_1335_1_272 :
    Nat :=
  ec7940_1335_1_132 ec7940_1335_1_40

@[reducible] noncomputable def ec7940_1335_1_273 :
    Nat :=
  ec7940_1335_1_238 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_274 :
    Nat :=
  ec7940_1335_1_115 ec7940_1335_1_40

@[reducible] noncomputable def ec7940_1335_1_275 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1335_1_223

@[reducible] noncomputable def ec7940_1335_1_276 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) (nat_lit 1) (ec7940_1335_1_165 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1316372))

@[reducible] noncomputable def ec7940_1335_1_277 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5272050)) ec7940_1335_1_197

@[reducible] noncomputable def ec7940_1335_1_278 :
    Nat :=
  Nat.mul (nat_lit 128) ec7940_1335_1_274

@[reducible] noncomputable def ec7940_1335_1_279 :
    Nat :=
  Nat.mul (nat_lit 7) ec7940_1335_1_266

@[reducible] noncomputable def ec7940_1335_1_280 :
    Nat :=
  ec7940_1335_1_238 ec7940_1335_1_18

@[reducible] noncomputable def ec7940_1335_1_281 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1335_1_261

@[reducible] noncomputable def ec7940_1335_1_282 :
    Nat :=
  Nat.mul (nat_lit 2) ec7940_1335_1_248

@[reducible] noncomputable def ec7940_1335_1_283 :
    Nat :=
  Nat.mul (nat_lit 12800) ec7940_1335_1_265

@[reducible] noncomputable def ec7940_1335_1_284 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1335_1_264

@[reducible] noncomputable def ec7940_1335_1_285 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1335_1_270

@[reducible] noncomputable def ec7940_1335_1_286 :
    Nat :=
  ec7940_1335_1_182 ec7940_1335_1_50

@[reducible] noncomputable def ec7940_1335_1_287 :
    Nat :=
  ec7940_1335_1_183 ec7940_1335_1_50

@[reducible] noncomputable def ec7940_1335_1_288 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1335_1_271

@[reducible] noncomputable def ec7940_1335_1_289 :
    Nat :=
  Nat.mul (nat_lit 65536) ec7940_1335_1_272

@[reducible] noncomputable def ec7940_1335_1_290 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1335_1_247

@[reducible] noncomputable def ec7940_1335_1_291 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1335_1_256

@[reducible] noncomputable def ec7940_1335_1_292 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1335_1_268

@[reducible] noncomputable def ec7940_1335_1_293 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1335_1_262

@[reducible] noncomputable def ec7940_1335_1_294 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_251

@[reducible] noncomputable def ec7940_1335_1_297 :
    Nat :=
  ec7940_1335_1_183 ec7940_1335_1_94

@[reducible] noncomputable def ec7940_1335_1_298 :
    Nat :=
  ec7940_1335_1_182 ec7940_1335_1_94

@[reducible] noncomputable def ec7940_1335_1_299 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_294

@[reducible] noncomputable def ec7940_1335_1_300 :
    Nat :=
  Nat.mul (nat_lit 6400) ec7940_1335_1_287

@[reducible] noncomputable def ec7940_1335_1_301 :
    Nat :=
  ec7940_1335_1_238 ec7940_1335_1_31

@[reducible] noncomputable def ec7940_1335_1_302 :
    Nat :=
  ec7940_1335_1_240 ec7940_1335_1_31

@[reducible] noncomputable def ec7940_1335_1_304 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_242 (ec7940_1335_1_63 p)

@[reducible] noncomputable def ec7940_1335_1_305 :
    Nat :=
  ec7940_1335_1_240 ec7940_1335_1_79

@[reducible] noncomputable def ec7940_1335_1_306 :
    Nat :=
  Nat.add ec7940_1335_1_137 ec7940_1335_1_139

@[reducible] noncomputable def ec7940_1335_1_307 :
    Nat :=
  Nat.add ec7940_1335_1_171 ec7940_1335_1_156

@[reducible] noncomputable def ec7940_1335_1_308 :
    Nat :=
  Nat.add ec7940_1335_1_144 ec7940_1335_1_178

@[reducible] noncomputable def ec7940_1335_1_309 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_299

@[reducible] noncomputable def ec7940_1335_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1335_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec7940_1335_1_1 ec7940_1335_1_27 ec7940_1335_1_226

@[reducible] noncomputable def ec7940_1335_1_312 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1335_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1335_1_23 ec7940_1335_1_25 ec7940_1335_1_222

@[reducible] noncomputable def ec7940_1335_1_313 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_243 (ec7940_1335_1_0 p) ec7940_1335_1_36

@[reducible] noncomputable def ec7940_1335_1_314 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1335_1_10) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec7940_1335_1_10 ec7940_1335_1_25 ec7940_1335_1_214

@[reducible] noncomputable def ec7940_1335_1_315 :
    Nat :=
  ec7940_1335_1_238 ec7940_1335_1_173

@[reducible] noncomputable def ec7940_1335_1_316 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_309

@[reducible] noncomputable def ec7940_1335_1_317 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec7940_1335_1_318 :
    Nat :=
  ec7940_1335_1_240 ec7940_1335_1_173

@[reducible] noncomputable def ec7940_1335_1_319 :
    Nat :=
  ec7940_1335_1_181 ec7940_1335_1_204

@[reducible] noncomputable def ec7940_1335_1_320 :
    Nat :=
  Nat.add ec7940_1335_1_159 ec7940_1335_1_211

@[reducible] noncomputable def ec7940_1335_1_321 :
    Nat :=
  Nat.add ec7940_1335_1_232 ec7940_1335_1_159

@[reducible] noncomputable def ec7940_1335_1_322 :
    Nat :=
  ec7940_1335_1_181 ec7940_1335_1_223

@[reducible] noncomputable def ec7940_1335_1_323 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec7940_1335_1_317

@[reducible] noncomputable def ec7940_1335_1_324 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec7940_1335_1_317

@[reducible] noncomputable def ec7940_1335_1_325 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_304 p ec7940_1335_1_51

@[reducible] noncomputable def ec7940_1335_1_326 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_304 p ec7940_1335_1_30

@[reducible] noncomputable def ec7940_1335_1_327 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_17 (ec7940_1335_1_313 p)

@[reducible] noncomputable def ec7940_1335_1_328 :
    Nat :=
  Nat.add ec7940_1335_1_187 ec7940_1335_1_208

@[reducible] noncomputable def ec7940_1335_1_329 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_1335_1_317

@[reducible] noncomputable def ec7940_1335_1_330 :
    Nat :=
  Nat.add ec7940_1335_1_252 ec7940_1335_1_145

@[reducible] noncomputable def ec7940_1335_1_331 :
    Nat :=
  Nat.add ec7940_1335_1_188 ec7940_1335_1_190

@[reducible] noncomputable def ec7940_1335_1_332 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_316

@[reducible] noncomputable def ec7940_1335_1_333 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_304 p ec7940_1335_1_36

@[reducible] noncomputable def ec7940_1335_1_334 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1335_1_15) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_53 (ec7940_1335_1_103 p) ec7940_1335_1_213

@[reducible] noncomputable def ec7940_1335_1_336 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1335_1_326 p)

@[reducible] noncomputable def ec7940_1335_1_338 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1335_1_325 p)

@[reducible] noncomputable def ec7940_1335_1_339 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 56) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 56) ec7940_1335_1_9) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 56) ec7940_1335_1_9 ec7940_1335_1_116 ec7940_1335_1_217

@[reducible] noncomputable def ec7940_1335_1_340 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec7940_1335_1_5) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec7940_1335_1_5 ec7940_1335_1_126 ec7940_1335_1_201

@[reducible] noncomputable def ec7940_1335_1_341 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1335_1_2) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec7940_1335_1_2 ec7940_1335_1_101 ec7940_1335_1_205

@[reducible] noncomputable def ec7940_1335_1_343 :
    Nat :=
  ec7940_1335_1_239 ec7940_1335_1_255

@[reducible] noncomputable def ec7940_1335_1_344 :
    Nat :=
  Nat.add ec7940_1335_1_199 ec7940_1335_1_260

@[reducible] noncomputable def ec7940_1335_1_345 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_326 p)

@[reducible] noncomputable def ec7940_1335_1_346 :
    Nat :=
  Nat.add ec7940_1335_1_259 ec7940_1335_1_221

@[reducible] noncomputable def ec7940_1335_1_347 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_325 p)

@[reducible] noncomputable def ec7940_1335_1_348 :
    Nat :=
  Nat.add ec7940_1335_1_256 ec7940_1335_1_210

@[reducible] noncomputable def ec7940_1335_1_349 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_333 p)

@[reducible] noncomputable def ec7940_1335_1_350 :
    Nat :=
  Nat.add ec7940_1335_1_254 ec7940_1335_1_198

@[reducible] noncomputable def ec7940_1335_1_351 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_327 p)

@[reducible] noncomputable def ec7940_1335_1_352 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_8) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_8 ec7940_1335_1_60 (ec7940_1335_1_276 p)

@[reducible] noncomputable def ec7940_1335_1_353 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_332

@[reducible] noncomputable def ec7940_1335_1_354 :
    Nat :=
  Nat.add ec7940_1335_1_202 ec7940_1335_1_257

@[reducible] noncomputable def ec7940_1335_1_355 :
    Nat :=
  Nat.add ec7940_1335_1_229 ec7940_1335_1_247

@[reducible] noncomputable def ec7940_1335_1_356 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_338 p)

@[reducible] noncomputable def ec7940_1335_1_357 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1335_1_15) :=
  ec7940_1335_1_53 ec7940_1335_1_185 ec7940_1335_1_213

@[reducible] noncomputable def ec7940_1335_1_358 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_336 p)

@[reducible] noncomputable def ec7940_1335_1_360 :
    Nat :=
  ec7940_1335_1_239 ec7940_1335_1_290

@[reducible] noncomputable def ec7940_1335_1_361 :
    Nat :=
  Nat.add ec7940_1335_1_282 ec7940_1335_1_219

@[reducible] noncomputable def ec7940_1335_1_362 :
    Nat :=
  Nat.add ec7940_1335_1_193 ec7940_1335_1_278

@[reducible] noncomputable def ec7940_1335_1_363 :
    Nat :=
  Nat.add ec7940_1335_1_293 ec7940_1335_1_230

@[reducible] noncomputable def ec7940_1335_1_364 :
    Nat :=
  Nat.add ec7940_1335_1_224 ec7940_1335_1_292

@[reducible] noncomputable def ec7940_1335_1_365 :
    Nat :=
  Nat.add ec7940_1335_1_279 ec7940_1335_1_207

@[reducible] noncomputable def ec7940_1335_1_366 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec7940_1335_1_349 p)

@[reducible] noncomputable def ec7940_1335_1_367 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_353

@[reducible] noncomputable def ec7940_1335_1_368 :
    Nat :=
  Nat.add ec7940_1335_1_212 ec7940_1335_1_283

@[reducible] noncomputable def ec7940_1335_1_369 :
    Nat :=
  Nat.add ec7940_1335_1_220 ec7940_1335_1_284

@[reducible] noncomputable def ec7940_1335_1_370 :
    Nat :=
  ec7940_1335_1_24 ec7940_1335_1_355

@[reducible] noncomputable def ec7940_1335_1_371 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec7940_1335_1_344

@[reducible] noncomputable def ec7940_1335_1_372 :
    Nat :=
  ec7940_1335_1_24 ec7940_1335_1_348

@[reducible] noncomputable def ec7940_1335_1_373 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec7940_1335_1_354

@[reducible] noncomputable def ec7940_1335_1_374 :
    Nat :=
  ec7940_1335_1_4 ec7940_1335_1_350

@[reducible] noncomputable def ec7940_1335_1_375 :
    Nat :=
  Nat.add ec7940_1335_1_253 ec7940_1335_1_281

@[reducible] noncomputable def ec7940_1335_1_376 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_367

@[reducible] noncomputable def ec7940_1335_1_377 :
    Nat :=
  Nat.add ec7940_1335_1_267 ec7940_1335_1_288

@[reducible] noncomputable def ec7940_1335_1_378 :
    Nat :=
  Nat.add ec7940_1335_1_280 ec7940_1335_1_263

@[reducible] noncomputable def ec7940_1335_1_379 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec7940_1335_1_363

@[reducible] noncomputable def ec7940_1335_1_380 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec7940_1335_1_362

@[reducible] noncomputable def ec7940_1335_1_381 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1)) ec7940_1335_1_369

@[reducible] noncomputable def ec7940_1335_1_382 :
    Nat :=
  ec7940_1335_1_24 ec7940_1335_1_361

@[reducible] noncomputable def ec7940_1335_1_383 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 5)) ec7940_1335_1_368

@[reducible] noncomputable def ec7940_1335_1_384 :
    Nat :=
  Nat.add ec7940_1335_1_269 ec7940_1335_1_300

@[reducible] noncomputable def ec7940_1335_1_385 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec7940_1335_1_44 ec7940_1335_1_340

@[reducible] noncomputable def ec7940_1335_1_386 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_20 (ec7940_1335_1_356 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec7940_1335_1_389 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1335_1_41 ec7940_1335_1_341

@[reducible] noncomputable def ec7940_1335_1_392 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 56) ec7940_1335_1_32 ec7940_1335_1_339

@[reducible] noncomputable def ec7940_1335_1_393 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1335_1_50) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1335_1_50 ec7940_1335_1_27 ec7940_1335_1_312

@[reducible] noncomputable def ec7940_1335_1_395 :
    Nat :=
  Nat.add ec7940_1335_1_285 ec7940_1335_1_286

@[reducible] noncomputable def ec7940_1335_1_397 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) (nat_lit 1) (ec7940_1335_1_358 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 20))

@[reducible] noncomputable def ec7940_1335_1_399 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_376

@[reducible] noncomputable def ec7940_1335_1_402 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1335_1_34) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec7940_1335_1_34 ec7940_1335_1_29 ec7940_1335_1_311

@[reducible] noncomputable def ec7940_1335_1_403 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 38399)) ec7940_1335_1_377

@[reducible] noncomputable def ec7940_1335_1_404 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @HMul.hMul Nat Nat Nat (@instHMul Nat instMulNat) ec7940_1335_1_55 (ec7940_1335_1_313 p)

@[reducible] noncomputable def ec7940_1335_1_405 :
    Nat :=
  ec7940_1335_1_4 ec7940_1335_1_375

@[reducible] noncomputable def ec7940_1335_1_406 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_399

@[reducible] noncomputable def ec7940_1335_1_407 :
    Nat :=
  ec7940_1335_1_4 ec7940_1335_1_384

@[reducible] noncomputable def ec7940_1335_1_408 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_17 (ec7940_1335_1_404 p)

@[reducible] noncomputable def ec7940_1335_1_409 :
    Nat :=
  Nat.add ec7940_1335_1_319 ec7940_1335_1_258

@[reducible] noncomputable def ec7940_1335_1_410 :
    Nat :=
  Nat.add ec7940_1335_1_273 ec7940_1335_1_318

@[reducible] noncomputable def ec7940_1335_1_411 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_406

@[reducible] noncomputable def ec7940_1335_1_412 :
    Nat :=
  Nat.add ec7940_1335_1_250 ec7940_1335_1_320

@[reducible] noncomputable def ec7940_1335_1_413 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_38) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_38 ec7940_1335_1_25 (ec7940_1335_1_352 p)

@[reducible] noncomputable def ec7940_1335_1_414 :
    Nat :=
  Nat.add ec7940_1335_1_301 ec7940_1335_1_305

@[reducible] noncomputable def ec7940_1335_1_415 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1335_1_48) :=
  ec7940_1335_1_78 ec7940_1335_1_26 ec7940_1335_1_357

@[reducible] noncomputable def ec7940_1335_1_416 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_411

@[reducible] noncomputable def ec7940_1335_1_417 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_408 p)

@[reducible] noncomputable def ec7940_1335_1_418 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1335_1_13) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec7940_1335_1_13 ec7940_1335_1_317 ec7940_1335_1_206

@[reducible] noncomputable def ec7940_1335_1_419 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_91 ec7940_1335_1_128 (ec7940_1335_1_327 p)

@[reducible] noncomputable def ec7940_1335_1_420 :
    Nat :=
  Nat.add ec7940_1335_1_331 ec7940_1335_1_277

@[reducible] noncomputable def ec7940_1335_1_422 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1335_1_48) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_78 (ec7940_1335_1_106 p) (ec7940_1335_1_334 p)

@[reducible] noncomputable def ec7940_1335_1_423 :
    Nat :=
  Nat.add ec7940_1335_1_289 ec7940_1335_1_328

@[reducible] noncomputable def ec7940_1335_1_424 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_416

@[reducible] noncomputable def ec7940_1335_1_425 :
    Nat :=
  Nat.add ec7940_1335_1_315 ec7940_1335_1_302

@[reducible] noncomputable def ec7940_1335_1_426 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956039680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956039680) ec7940_1335_1_22) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956039680) ec7940_1335_1_22 (ec7940_1335_1_333 p) ec7940_1335_1_195

@[reducible] noncomputable def ec7940_1335_1_427 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) (nat_lit 1) (ec7940_1335_1_408 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16))

@[reducible] noncomputable def ec7940_1335_1_428 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1335_1_424

@[reducible] noncomputable def ec7940_1335_1_429 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1335_1_424

@[reducible] noncomputable def ec7940_1335_1_431 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 850232) ec7940_1335_1_87 ec7940_1335_1_402

@[reducible] noncomputable def ec7940_1335_1_432 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_419 p)

@[reducible] noncomputable def ec7940_1335_1_435 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_20 (ec7940_1335_1_408 p) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

@[reducible] noncomputable def ec7940_1335_1_437 :
    Nat :=
  ec7940_1335_1_429 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_438 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1335_1_48) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_78 (ec7940_1335_1_103 p) ec7940_1335_1_357

@[reducible] noncomputable def ec7940_1335_1_439 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) ec7940_1335_1_11) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) ec7940_1335_1_11 (ec7940_1335_1_349 p) ec7940_1335_1_189

@[reducible] noncomputable def ec7940_1335_1_442 :
    Nat :=
  ec7940_1335_1_428 (nat_lit 1)

@[reducible] noncomputable def ec7940_1335_1_445 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 127)) ec7940_1335_1_423

@[reducible] noncomputable def ec7940_1335_1_446 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_8

@[reducible] noncomputable def ec7940_1335_1_447 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_8

@[reducible] noncomputable def ec7940_1335_1_448 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1335_1_94) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1335_1_94 ec7940_1335_1_26 ec7940_1335_1_393

@[reducible] noncomputable def ec7940_1335_1_449 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @HAdd.hAdd Nat Nat Nat (@instHAdd Nat instAddNat) (ec7940_1335_1_404 p) ec7940_1335_1_43

@[reducible] noncomputable def ec7940_1335_1_450 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1335_1_408 p) ec7940_1335_1_116

@[reducible] noncomputable def ec7940_1335_1_451 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_38

@[reducible] noncomputable def ec7940_1335_1_452 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_38

@[reducible] noncomputable def ec7940_1335_1_453 :
    Nat :=
  Nat.add (nat_lit 0) ec7940_1335_1_446

@[reducible] noncomputable def ec7940_1335_1_454 :
    Nat :=
  Nat.mul (nat_lit 69) ec7940_1335_1_447

@[reducible] noncomputable def ec7940_1335_1_455 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  ec7940_1335_1_153 ec7940_1335_1_415

@[reducible] noncomputable def ec7940_1335_1_460 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_17 (ec7940_1335_1_449 p)

@[reducible] noncomputable def ec7940_1335_1_461 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1335_1_452

@[reducible] noncomputable def ec7940_1335_1_462 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_81

@[reducible] noncomputable def ec7940_1335_1_464 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_81

@[reducible] noncomputable def ec7940_1335_1_468 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1335_1_45) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) ec7940_1335_1_45 ec7940_1335_1_29 ec7940_1335_1_418

@[reducible] noncomputable def ec7940_1335_1_469 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 81764)) ec7940_1335_1_453

@[reducible] noncomputable def ec7940_1335_1_470 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_153 (ec7940_1335_1_422 p)

@[reducible] noncomputable def ec7940_1335_1_471 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1335_1_46) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) ec7940_1335_1_46 ec7940_1335_1_317 ec7940_1335_1_314

@[reducible] noncomputable def ec7940_1335_1_474 :
    Nat :=
  Nat.mul (nat_lit 1) ec7940_1335_1_462

@[reducible] noncomputable def ec7940_1335_1_475 :
    Nat :=
  Nat.add ec7940_1335_1_275 ec7940_1335_1_409

@[reducible] noncomputable def ec7940_1335_1_476 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_460 p)

@[reducible] noncomputable def ec7940_1335_1_477 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_168

@[reducible] noncomputable def ec7940_1335_1_478 :
    Nat :=
  Nat.mul (nat_lit 100) ec7940_1335_1_462

@[reducible] noncomputable def ec7940_1335_1_479 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_168

@[reducible] noncomputable def ec7940_1335_1_480 :
    Nat :=
  Nat.mul (nat_lit 719) ec7940_1335_1_462

@[reducible] noncomputable def ec7940_1335_1_482 :
    Nat :=
  Nat.add ec7940_1335_1_395 ec7940_1335_1_297

@[reducible] noncomputable def ec7940_1335_1_483 :
    Nat :=
  Nat.mul (nat_lit 594) ec7940_1335_1_464

@[reducible] noncomputable def ec7940_1335_1_485 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_153 (ec7940_1335_1_438 p)

@[reducible] noncomputable def ec7940_1335_1_490 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_231

@[reducible] noncomputable def ec7940_1335_1_491 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_231

@[reducible] noncomputable def ec7940_1335_1_492 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088264) ec7940_1335_1_3) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088264) ec7940_1335_1_3 (ec7940_1335_1_408 p) ec7940_1335_1_200

@[reducible] noncomputable def ec7940_1335_1_495 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 639999)) ec7940_1335_1_482

@[reducible] noncomputable def ec7940_1335_1_497 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1335_1_7) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec7940_1335_1_7 ec7940_1335_1_116 (ec7940_1335_1_427 p)

@[reducible] noncomputable def ec7940_1335_1_498 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_251

@[reducible] noncomputable def ec7940_1335_1_499 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_251

@[reducible] noncomputable def ec7940_1335_1_500 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1335_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_54 ec7940_1335_1_116 (ec7940_1335_1_435 p)

@[reducible] noncomputable def ec7940_1335_1_501 :
    Nat :=
  Nat.add ec7940_1335_1_343 ec7940_1335_1_370

@[reducible] noncomputable def ec7940_1335_1_502 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088288) ec7940_1335_1_16) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088288) ec7940_1335_1_16 (ec7940_1335_1_419 p) ec7940_1335_1_196

@[reducible] noncomputable def ec7940_1335_1_504 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_294

@[reducible] noncomputable def ec7940_1335_1_506 :
    Nat :=
  Nat.mul (nat_lit 6) ec7940_1335_1_498

@[reducible] noncomputable def ec7940_1335_1_507 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_294

@[reducible] noncomputable def ec7940_1335_1_510 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55670000) ec7940_1335_1_166 ec7940_1335_1_448

@[reducible] noncomputable def ec7940_1335_1_511 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1335_1_499

@[reducible] noncomputable def ec7940_1335_1_518 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31224) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31224) ec7940_1335_1_56) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31224) ec7940_1335_1_56 (ec7940_1335_1_106 p) (ec7940_1335_1_439 p)

@[reducible] noncomputable def ec7940_1335_1_519 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec7940_1335_1_83 ec7940_1335_1_471

@[reducible] noncomputable def ec7940_1335_1_520 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_299

@[reducible] noncomputable def ec7940_1335_1_521 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec7940_1335_1_96 ec7940_1335_1_468

@[reducible] noncomputable def ec7940_1335_1_524 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_299

@[reducible] noncomputable def ec7940_1335_1_537 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1335_1_18) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec7940_1335_1_18 (ec7940_1335_1_326 p) (ec7940_1335_1_397 p)

@[reducible] noncomputable def ec7940_1335_1_538 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1335_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_54 (ec7940_1335_1_325 p) (ec7940_1335_1_386 p)

@[reducible] noncomputable def ec7940_1335_1_539 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_309

@[reducible] noncomputable def ec7940_1335_1_540 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_309

@[reducible] noncomputable def ec7940_1335_1_541 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_242 (ec7940_1335_1_35 p) (ec7940_1335_1_449 p)

@[reducible] noncomputable def ec7940_1335_1_542 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_17 (ec7940_1335_1_243 (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.base p) (ec7940_1335_1_449 p))

@[reducible] noncomputable def ec7940_1335_1_543 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_91 (ec7940_1335_1_460 p) (ec7940_1335_1_77 p)

@[reducible] noncomputable def ec7940_1335_1_544 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_316

@[reducible] noncomputable def ec7940_1335_1_545 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_316

@[reducible] noncomputable def ec7940_1335_1_546 :
    Nat :=
  Nat.mul (nat_lit 256) ec7940_1335_1_545

@[reducible] noncomputable def ec7940_1335_1_547 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_543 p)

@[reducible] noncomputable def ec7940_1335_1_548 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_332

@[reducible] noncomputable def ec7940_1335_1_549 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_541 p)

@[reducible] noncomputable def ec7940_1335_1_550 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1335_1_542 p)

@[reducible] noncomputable def ec7940_1335_1_551 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_332

@[reducible] noncomputable def ec7940_1335_1_552 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 31224) ec7940_1335_1_97 (ec7940_1335_1_518 p)

@[reducible] noncomputable def ec7940_1335_1_556 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_353

@[reducible] noncomputable def ec7940_1335_1_557 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_353

@[reducible] noncomputable def ec7940_1335_1_561 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_81) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_81 ec7940_1335_1_317 (ec7940_1335_1_413 p)

@[reducible] noncomputable def ec7940_1335_1_563 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088264) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088264) ec7940_1335_1_42) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088264) ec7940_1335_1_42 ec7940_1335_1_116 (ec7940_1335_1_492 p)

@[reducible] noncomputable def ec7940_1335_1_564 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_367

@[reducible] noncomputable def ec7940_1335_1_565 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_367

@[reducible] noncomputable def ec7940_1335_1_566 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_376

@[reducible] noncomputable def ec7940_1335_1_567 :
    Nat :=
  Nat.add ec7940_1335_1_378 ec7940_1335_1_425

@[reducible] noncomputable def ec7940_1335_1_568 :
    Nat :=
  Nat.mul (nat_lit 8) ec7940_1335_1_565

@[reducible] noncomputable def ec7940_1335_1_569 :
    Nat :=
  Nat.mul (nat_lit 2) ec7940_1335_1_565

@[reducible] noncomputable def ec7940_1335_1_570 :
    Nat :=
  Nat.mul (nat_lit 16) ec7940_1335_1_564

@[reducible] noncomputable def ec7940_1335_1_571 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_376

@[reducible] noncomputable def ec7940_1335_1_572 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_399

@[reducible] noncomputable def ec7940_1335_1_573 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 956039680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 956039680) ec7940_1335_1_40) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 956039680) ec7940_1335_1_40 (ec7940_1335_1_349 p) (ec7940_1335_1_426 p)

@[reducible] noncomputable def ec7940_1335_1_574 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_399

@[reducible] noncomputable def ec7940_1335_1_575 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_406

@[reducible] noncomputable def ec7940_1335_1_576 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_406

@[reducible] noncomputable def ec7940_1335_1_577 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1335_1_49) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_75 (ec7940_1335_1_77 p) (ec7940_1335_1_538 p)

@[reducible] noncomputable def ec7940_1335_1_579 :
    Nat :=
  Nat.add ec7940_1335_1_414 ec7940_1335_1_410

@[reducible] noncomputable def ec7940_1335_1_582 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_411

@[reducible] noncomputable def ec7940_1335_1_584 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21088264) ec7940_1335_1_80 (ec7940_1335_1_563 p)

@[reducible] noncomputable def ec7940_1335_1_585 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_411

@[reducible] noncomputable def ec7940_1335_1_589 :
    Nat :=
  ec7940_1335_1_429 ec7940_1335_1_416

@[reducible] noncomputable def ec7940_1335_1_590 :
    Nat :=
  ec7940_1335_1_428 ec7940_1335_1_416

@[reducible] noncomputable def ec7940_1335_1_593 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 956039680) ec7940_1335_1_93 (ec7940_1335_1_573 p)

@[reducible] noncomputable def ec7940_1335_1_598 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_168) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_168 ec7940_1335_1_27 (ec7940_1335_1_561 p)

@[reducible] noncomputable def ec7940_1335_1_601 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_154 (ec7940_1335_1_577 p)

@[reducible] noncomputable def ec7940_1335_1_607 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 21088288) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 21088288) ec7940_1335_1_37) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 21088288) ec7940_1335_1_37 (ec7940_1335_1_327 p) (ec7940_1335_1_502 p)

@[reducible] noncomputable def ec7940_1335_1_610 :
    Nat :=
  Nat.add ec7940_1335_1_407 ec7940_1335_1_495

@[reducible] noncomputable def ec7940_1335_1_612 :
    Nat :=
  Nat.add ec7940_1335_1_464 ec7940_1335_1_451

@[reducible] noncomputable def ec7940_1335_1_615 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 21088288) ec7940_1335_1_90 (ec7940_1335_1_607 p)

@[reducible] noncomputable def ec7940_1335_1_618 :
    Nat :=
  Nat.add ec7940_1335_1_454 ec7940_1335_1_478

@[reducible] noncomputable def ec7940_1335_1_620 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 36863)) ec7940_1335_1_612

@[reducible] noncomputable def ec7940_1335_1_621 :
    Nat :=
  Nat.add ec7940_1335_1_461 ec7940_1335_1_477

@[reducible] noncomputable def ec7940_1335_1_622 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1184)) ec7940_1335_1_618

@[reducible] noncomputable def ec7940_1335_1_623 :
    Nat :=
  Nat.add ec7940_1335_1_506 ec7940_1335_1_479

@[reducible] noncomputable def ec7940_1335_1_624 :
    Nat :=
  Nat.add ec7940_1335_1_483 ec7940_1335_1_511

@[reducible] noncomputable def ec7940_1335_1_625 :
    Nat :=
  Nat.add ec7940_1335_1_504 ec7940_1335_1_474

@[reducible] noncomputable def ec7940_1335_1_626 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec7940_1335_1_49) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_75 (ec7940_1335_1_460 p) (ec7940_1335_1_500 p)

@[reducible] noncomputable def ec7940_1335_1_627 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) ec7940_1335_1_33) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) ec7940_1335_1_33 (ec7940_1335_1_460 p) (ec7940_1335_1_497 p)

@[reducible] noncomputable def ec7940_1335_1_628 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 143)) ec7940_1335_1_624

@[reducible] noncomputable def ec7940_1335_1_629 :
    Nat :=
  ec7940_1335_1_14 ec7940_1335_1_623

@[reducible] noncomputable def ec7940_1335_1_631 :
    Nat :=
  Nat.add ec7940_1335_1_437 ec7940_1335_1_571

@[reducible] noncomputable def ec7940_1335_1_632 :
    Nat :=
  Nat.add ec7940_1335_1_539 ec7940_1335_1_491

@[reducible] noncomputable def ec7940_1335_1_633 :
    Nat :=
  Nat.add ec7940_1335_1_546 ec7940_1335_1_480

@[reducible] noncomputable def ec7940_1335_1_634 :
    Nat :=
  Nat.add ec7940_1335_1_507 ec7940_1335_1_524

@[reducible] noncomputable def ec7940_1335_1_635 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_632

@[reducible] noncomputable def ec7940_1335_1_636 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_631

@[reducible] noncomputable def ec7940_1335_1_640 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec7940_1335_1_89 (ec7940_1335_1_627 p)

@[reducible] noncomputable def ec7940_1335_1_641 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec7940_1335_1_633

@[reducible] noncomputable def ec7940_1335_1_645 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1335_1_154 (ec7940_1335_1_626 p)

@[reducible] noncomputable def ec7940_1335_1_646 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_634

@[reducible] noncomputable def ec7940_1335_1_650 :
    Nat :=
  Nat.add ec7940_1335_1_582 ec7940_1335_1_442

@[reducible] noncomputable def ec7940_1335_1_652 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_231) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_231 (ec7940_1335_1_349 p) (ec7940_1335_1_598 p)

@[reducible] noncomputable def ec7940_1335_1_653 :
    Nat :=
  Nat.add ec7940_1335_1_490 ec7940_1335_1_569

@[reducible] noncomputable def ec7940_1335_1_654 :
    Nat :=
  Nat.add ec7940_1335_1_540 ec7940_1335_1_544

@[reducible] noncomputable def ec7940_1335_1_655 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_653

@[reducible] noncomputable def ec7940_1335_1_657 :
    Nat :=
  Nat.add ec7940_1335_1_548 ec7940_1335_1_557

@[reducible] noncomputable def ec7940_1335_1_658 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1335_1_31) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec7940_1335_1_31 (ec7940_1335_1_549 p) (ec7940_1335_1_537 p)

@[reducible] noncomputable def ec7940_1335_1_659 :
    Nat :=
  ec7940_1335_1_14 ec7940_1335_1_657

@[reducible] noncomputable def ec7940_1335_1_661 :
    Nat :=
  Nat.add ec7940_1335_1_556 ec7940_1335_1_565

@[reducible] noncomputable def ec7940_1335_1_662 :
    Nat :=
  ec7940_1335_1_14 ec7940_1335_1_661

@[reducible] noncomputable def ec7940_1335_1_663 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_251) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_251 ec7940_1335_1_29 (ec7940_1335_1_652 p)

@[reducible] noncomputable def ec7940_1335_1_664 :
    Nat :=
  Nat.add ec7940_1335_1_566 ec7940_1335_1_568

@[reducible] noncomputable def ec7940_1335_1_666 :
    Nat :=
  Nat.add ec7940_1335_1_570 ec7940_1335_1_572

@[reducible] noncomputable def ec7940_1335_1_667 :
    Nat :=
  Nat.add ec7940_1335_1_589 ec7940_1335_1_551

@[reducible] noncomputable def ec7940_1335_1_668 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_664

@[reducible] noncomputable def ec7940_1335_1_669 :
    Nat :=
  ec7940_1335_1_14 ec7940_1335_1_667

@[reducible] noncomputable def ec7940_1335_1_670 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_666

@[reducible] noncomputable def ec7940_1335_1_671 :
    Nat :=
  Nat.add ec7940_1335_1_574 ec7940_1335_1_575

@[reducible] noncomputable def ec7940_1335_1_672 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_671

@[reducible] noncomputable def ec7940_1335_1_678 :
    Nat :=
  Nat.add ec7940_1335_1_621 ec7940_1335_1_590

@[reducible] noncomputable def ec7940_1335_1_679 :
    Nat :=
  ec7940_1335_1_14 ec7940_1335_1_678

@[reducible] noncomputable def ec7940_1335_1_680 :
    Nat :=
  Nat.add ec7940_1335_1_520 ec7940_1335_1_654

@[reducible] noncomputable def ec7940_1335_1_681 :
    Nat :=
  Nat.add ec7940_1335_1_585 ec7940_1335_1_625

@[reducible] noncomputable def ec7940_1335_1_682 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_680

@[reducible] noncomputable def ec7940_1335_1_683 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_681

@[reducible] noncomputable def ec7940_1335_1_685 :
    Nat :=
  Nat.add ec7940_1335_1_576 ec7940_1335_1_650

@[reducible] noncomputable def ec7940_1335_1_686 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_294) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_294 (ec7940_1335_1_417 p) (ec7940_1335_1_663 p)

@[reducible] noncomputable def ec7940_1335_1_687 :
    Nat :=
  ec7940_1335_1_12 ec7940_1335_1_685

@[reducible] noncomputable def ec7940_1335_1_689 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1335_1_79) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec7940_1335_1_79 (ec7940_1335_1_543 p) (ec7940_1335_1_658 p)

@[reducible] noncomputable def ec7940_1335_1_694 :
    Nat :=
  Nat.add ec7940_1335_1_646 ec7940_1335_1_635

@[reducible] noncomputable def ec7940_1335_1_695 :
    Nat :=
  Nat.add ec7940_1335_1_683 ec7940_1335_1_469

@[reducible] noncomputable def ec7940_1335_1_699 :
    Nat :=
  Nat.add ec7940_1335_1_628 ec7940_1335_1_659

@[reducible] noncomputable def ec7940_1335_1_700 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_299) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_299 (ec7940_1335_1_432 p) (ec7940_1335_1_686 p)

@[reducible] noncomputable def ec7940_1335_1_702 :
    Nat :=
  Nat.add ec7940_1335_1_641 ec7940_1335_1_669

@[reducible] noncomputable def ec7940_1335_1_703 :
    Nat :=
  Nat.add ec7940_1335_1_672 ec7940_1335_1_636

@[reducible] noncomputable def ec7940_1335_1_705 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 20) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) ec7940_1335_1_173) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 20) ec7940_1335_1_173 (ec7940_1335_1_550 p) (ec7940_1335_1_689 p)

@[reducible] noncomputable def ec7940_1335_1_706 :
    Nat :=
  Nat.add ec7940_1335_1_679 ec7940_1335_1_620

@[reducible] noncomputable def ec7940_1335_1_711 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 20) ec7940_1335_1_233 (ec7940_1335_1_705 p)

@[reducible] noncomputable def ec7940_1335_1_714 :
    Nat :=
  Nat.add ec7940_1335_1_668 ec7940_1335_1_670

@[reducible] noncomputable def ec7940_1335_1_716 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_309) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_309 (ec7940_1335_1_351 p) (ec7940_1335_1_700 p)

@[reducible] noncomputable def ec7940_1335_1_718 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_316) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_316 ec7940_1335_1_28 (ec7940_1335_1_716 p)

@[reducible] noncomputable def ec7940_1335_1_719 :
    Nat :=
  Nat.add ec7940_1335_1_662 ec7940_1335_1_687

@[reducible] noncomputable def ec7940_1335_1_724 :
    Nat :=
  Nat.add ec7940_1335_1_629 ec7940_1335_1_699

@[reducible] noncomputable def ec7940_1335_1_725 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_332) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_332 ec7940_1335_1_185 (ec7940_1335_1_718 p)

@[reducible] noncomputable def ec7940_1335_1_728 :
    Nat :=
  Nat.add ec7940_1335_1_655 ec7940_1335_1_702

@[reducible] noncomputable def ec7940_1335_1_729 :
    Nat :=
  Nat.add ec7940_1335_1_622 ec7940_1335_1_714

@[reducible] noncomputable def ec7940_1335_1_730 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_353) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_353 (ec7940_1335_1_103 p) (ec7940_1335_1_725 p)

@[reducible] noncomputable def ec7940_1335_1_733 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_367) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_367 (ec7940_1335_1_106 p) (ec7940_1335_1_730 p)

@[reducible] noncomputable def ec7940_1335_1_735 :
    Nat :=
  Nat.add ec7940_1335_1_682 ec7940_1335_1_703

@[reducible] noncomputable def ec7940_1335_1_736 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_376) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_376 (ec7940_1335_1_347 p) (ec7940_1335_1_733 p)

@[reducible] noncomputable def ec7940_1335_1_739 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_399) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_399 (ec7940_1335_1_345 p) (ec7940_1335_1_736 p)

@[reducible] noncomputable def ec7940_1335_1_740 :
    Nat :=
  Nat.add ec7940_1335_1_694 ec7940_1335_1_728

@[reducible] noncomputable def ec7940_1335_1_741 :
    Nat :=
  Nat.add ec7940_1335_1_695 ec7940_1335_1_729

@[reducible] noncomputable def ec7940_1335_1_742 :
    Nat :=
  Nat.add ec7940_1335_1_706 ec7940_1335_1_724

@[reducible] noncomputable def ec7940_1335_1_743 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_406) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_406 (ec7940_1335_1_547 p) (ec7940_1335_1_739 p)

@[reducible] noncomputable def ec7940_1335_1_745 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_411) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_411 (ec7940_1335_1_476 p) (ec7940_1335_1_743 p)

@[reducible] noncomputable def ec7940_1335_1_746 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1316372) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1316372) ec7940_1335_1_416) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1316372) ec7940_1335_1_416 ec7940_1335_1_26 (ec7940_1335_1_745 p)

@[reducible] noncomputable def ec7940_1335_1_747 :
    Nat :=
  Nat.add ec7940_1335_1_719 ec7940_1335_1_735

@[reducible] noncomputable def ec7940_1335_1_752 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1316372) ec7940_1335_1_424 (ec7940_1335_1_746 p)

@[reducible] noncomputable def ec7940_1335_1_770 :
    Nat :=
  Nat.add ec7940_1335_1_741 ec7940_1335_1_740

@[reducible] noncomputable def ec7940_1335_1_772 :
    Nat :=
  Nat.add ec7940_1335_1_742 ec7940_1335_1_747

@[reducible] noncomputable def ec7940_1604_1_0 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.B (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1604_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 183000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_3 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.m (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1604_1_4 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Params.q (OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup.toParams p)

@[reducible] noncomputable def ec7940_1604_1_6 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_10 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1237935203508314842033813406720) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_12 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_14 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_16 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 242624) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_27 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_28 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_29 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30827606555498636631028556800) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_32 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 15625) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_33 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 125) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_34 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_35 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_36 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 4) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_38 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1000000) (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_41 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1604_1_12

@[reducible] noncomputable def ec7940_1604_1_43 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 183000) ec7940_1604_1_1

@[reducible] noncomputable def ec7940_1604_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 242624) ec7940_1604_1_19

@[reducible] noncomputable def ec7940_1604_1_45 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) ec7940_1604_1_21

@[reducible] noncomputable def ec7940_1604_1_47 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) ec7940_1604_1_27

@[reducible] noncomputable def ec7940_1604_1_48 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1604_1_18

@[reducible] noncomputable def ec7940_1604_1_52 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_6

@[reducible] noncomputable def ec7940_1604_1_54 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1604_1_17

@[reducible] noncomputable def ec7940_1604_1_55 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1604_1_23

@[reducible] noncomputable def ec7940_1604_1_56 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1237935203508314842033813406720) ec7940_1604_1_10

@[reducible] noncomputable def ec7940_1604_1_57 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1604_1_17 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1604_1_17) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec7940_1604_1_17

@[reducible] noncomputable def ec7940_1604_1_58 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) ec7940_1604_1_28

@[reducible] noncomputable def ec7940_1604_1_61 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1604_1_14

@[reducible] noncomputable def ec7940_1604_1_62 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1604_1_16

@[reducible] noncomputable def ec7940_1604_1_65 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_11 (ec7940_1604_1_3 p)

@[reducible] noncomputable def ec7940_1604_1_76 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_11 (ec7940_1604_1_0 p)

@[reducible] noncomputable def ec7940_1604_1_81 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_11 (ec7940_1604_1_4 p)

@[reducible] noncomputable def ec7940_1604_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) ec7940_1604_1_55

@[reducible] noncomputable def ec7940_1604_1_89 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1604_1_62

@[reducible] noncomputable def ec7940_1604_1_92 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1604_1_61

@[reducible] noncomputable def ec7940_1604_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_52

@[reducible] noncomputable def ec7940_1604_1_95 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1604_1_54

@[reducible] noncomputable def ec7940_1604_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) ec7940_1604_1_41

@[reducible] noncomputable def ec7940_1604_1_98 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 242624) ec7940_1604_1_44

@[reducible] noncomputable def ec7940_1604_1_99 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1604_1_54 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1604_1_54) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) ec7940_1604_1_54

@[reducible] noncomputable def ec7940_1604_1_100 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) ec7940_1604_1_47

@[reducible] noncomputable def ec7940_1604_1_104 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 183000) ec7940_1604_1_43

@[reducible] noncomputable def ec7940_1604_1_105 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1604_1_76 p)

@[reducible] noncomputable def ec7940_1604_1_106 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1237935203508314842033813406720) ec7940_1604_1_56

@[reducible] noncomputable def ec7940_1604_1_110 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) ec7940_1604_1_45

@[reducible] noncomputable def ec7940_1604_1_113 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_81 p)

@[reducible] noncomputable def ec7940_1604_1_124 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1604_1_129 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_76 p)

@[reducible] noncomputable def ec7940_1604_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1604_1_136 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_65 p)

@[reducible] noncomputable def ec7940_1604_1_143 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_94

@[reducible] noncomputable def ec7940_1604_1_144 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) ec7940_1604_1_100

@[reducible] noncomputable def ec7940_1604_1_146 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) ec7940_1604_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16124) ec7940_1604_1_95

@[reducible] noncomputable def ec7940_1604_1_149 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_129 p)

@[reducible] noncomputable def ec7940_1604_1_156 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1237935203508314842033813406720) ec7940_1604_1_106

@[reducible] noncomputable def ec7940_1604_1_158 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) ec7940_1604_1_110

@[reducible] noncomputable def ec7940_1604_1_159 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_105 p)

@[reducible] noncomputable def ec7940_1604_1_167 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 183000) ec7940_1604_1_104

@[reducible] noncomputable def ec7940_1604_1_171 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1604_1_92

@[reducible] noncomputable def ec7940_1604_1_177 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec7940_1604_1_129 p)

@[reducible] noncomputable def ec7940_1604_1_180 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 16) (ec7940_1604_1_129 p)

@[reducible] noncomputable def ec7940_1604_1_181 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec7940_1604_1_122

@[reducible] noncomputable def ec7940_1604_1_182 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_113 p)

@[reducible] noncomputable def ec7940_1604_1_183 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec7940_1604_1_129 p)

@[reducible] noncomputable def ec7940_1604_1_191 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 850232))

@[reducible] noncomputable def ec7940_1604_1_194 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000004))

@[reducible] noncomputable def ec7940_1604_1_195 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55670000))

@[reducible] noncomputable def ec7940_1604_1_196 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

@[reducible] noncomputable def ec7940_1604_1_197 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1237935203508314842033813406720) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1237935203508314842033813406720) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1237935203508314842033813406720) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1237935203508314842033813406720))

@[reducible] noncomputable def ec7940_1604_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 183000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 183000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 183000) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 183000))

@[reducible] noncomputable def ec7940_1604_1_199 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

@[reducible] noncomputable def ec7940_1604_1_201 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) ec7940_1604_1_144

@[reducible] noncomputable def ec7940_1604_1_202 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19366388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19366388) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 19366388))

@[reducible] noncomputable def ec7940_1604_1_208 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 242624) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 242624) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 242624))

@[reducible] noncomputable def ec7940_1604_1_209 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 38075676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 38075676) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 38075676))

@[reducible] noncomputable def ec7940_1604_1_215 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_143

@[reducible] noncomputable def ec7940_1604_1_219 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16124) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16124))

@[reducible] noncomputable def ec7940_1604_1_220 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

@[reducible] noncomputable def ec7940_1604_1_225 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 30827606555498636631028556800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 30827606555498636631028556800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 30827606555498636631028556800) (nat_lit 1) ec7940_1604_1_69 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 30827606555498636631028556800))

@[reducible] noncomputable def ec7940_1604_1_226 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) ec7940_1604_1_158

@[reducible] noncomputable def ec7940_1604_1_244 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_107 (ec7940_1604_1_76 p)

@[reducible] noncomputable def ec7940_1604_1_249 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_215

@[reducible] noncomputable def ec7940_1604_1_256 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 38075676) ec7940_1604_1_226

@[reducible] noncomputable def ec7940_1604_1_261 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_136 p) ec7940_1604_1_36

@[reducible] noncomputable def ec7940_1604_1_263 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) ec7940_1604_1_201

@[reducible] noncomputable def ec7940_1604_1_275 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec7940_1604_1_76 p) ec7940_1604_1_124

@[reducible] noncomputable def ec7940_1604_1_276 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_103 ec7940_1604_1_60 (ec7940_1604_1_3 p)

@[reducible] noncomputable def ec7940_1604_1_281 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) ec7940_1604_1_263

@[reducible] noncomputable def ec7940_1604_1_282 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_249

@[reducible] noncomputable def ec7940_1604_1_295 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) ec7940_1604_1_281

@[reducible] noncomputable def ec7940_1604_1_297 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_282

@[reducible] noncomputable def ec7940_1604_1_301 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_11 (ec7940_1604_1_276 p)

@[reducible] noncomputable def ec7940_1604_1_302 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_229 (ec7940_1604_1_76 p)

@[reducible] noncomputable def ec7940_1604_1_309 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_244 p ec7940_1604_1_69

@[reducible] noncomputable def ec7940_1604_1_312 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_297

@[reducible] noncomputable def ec7940_1604_1_317 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55670000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55670000) ec7940_1604_1_14) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55670000) ec7940_1604_1_14 ec7940_1604_1_38 ec7940_1604_1_195

@[reducible] noncomputable def ec7940_1604_1_318 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 19366388) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 19366388) ec7940_1604_1_27) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 19366388) ec7940_1604_1_27 ec7940_1604_1_38 ec7940_1604_1_202

@[reducible] noncomputable def ec7940_1604_1_319 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 850232) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 850232) ec7940_1604_1_16) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 850232) ec7940_1604_1_16 ec7940_1604_1_32 ec7940_1604_1_191

@[reducible] noncomputable def ec7940_1604_1_320 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1604_1_17) :=
  ec7940_1604_1_57 ec7940_1604_1_38 ec7940_1604_1_219

@[reducible] noncomputable def ec7940_1604_1_321 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_312

@[reducible] noncomputable def ec7940_1604_1_326 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_107 ec7940_1604_1_115 (ec7940_1604_1_65 p)

@[reducible] noncomputable def ec7940_1604_1_327 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat Real (nat_lit 2) (@instOfNatAtLeastTwo Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

@[reducible] noncomputable def ec7940_1604_1_330 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_302 p ec7940_1604_1_46

@[reducible] noncomputable def ec7940_1604_1_333 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_302 p ec7940_1604_1_51

@[reducible] noncomputable def ec7940_1604_1_335 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) ec7940_1604_1_327

@[reducible] noncomputable def ec7940_1604_1_337 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_326 p)

@[reducible] noncomputable def ec7940_1604_1_339 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec7940_1604_1_327

@[reducible] noncomputable def ec7940_1604_1_342 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 9301268) ec7940_1604_1_321

@[reducible] noncomputable def ec7940_1604_1_345 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1604_1_17) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_57 (ec7940_1604_1_113 p) ec7940_1604_1_219

@[reducible] noncomputable def ec7940_1604_1_346 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000004) ec7940_1604_1_18) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000004) ec7940_1604_1_18 ec7940_1604_1_122 ec7940_1604_1_194

@[reducible] noncomputable def ec7940_1604_1_347 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 242624) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 242624) ec7940_1604_1_19) :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 242624) ec7940_1604_1_19 (ec7940_1604_1_129 p) ec7940_1604_1_208

@[reducible] noncomputable def ec7940_1604_1_348 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1604_1_330 p)

@[reducible] noncomputable def ec7940_1604_1_350 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real → Prop :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec7940_1604_1_333 p)

@[reducible] noncomputable def ec7940_1604_1_351 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 183000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 183000) ec7940_1604_1_1) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 183000) ec7940_1604_1_1 ec7940_1604_1_133 ec7940_1604_1_198

@[reducible] noncomputable def ec7940_1604_1_352 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ Real.exp (ec7940_1604_1_333 p)

@[reducible] noncomputable def ec7940_1604_1_354 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec7940_1604_1_342

@[reducible] noncomputable def ec7940_1604_1_355 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec7940_1604_1_342

@[reducible] noncomputable def ec7940_1604_1_360 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_330 p)

@[reducible] noncomputable def ec7940_1604_1_363 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec7940_1604_1_333 p)

@[reducible] noncomputable def ec7940_1604_1_364 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_107 (ec7940_1604_1_301 p)

@[reducible] noncomputable def ec7940_1604_1_371 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Nat :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ ec7940_1604_1_103 (ec7940_1604_1_276 p) (ec7940_1604_1_0 p)

@[reducible] noncomputable def ec7940_1604_1_375 :
    Nat :=
  ec7940_1604_1_354 (nat_lit 1)

@[reducible] noncomputable def ec7940_1604_1_378 :
    OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup → Real :=
  fun (p : OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula.Setup) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec7940_1604_1_333 p)

@[reducible] noncomputable def ec7940_1604_1_382 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16124) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16124) ec7940_1604_1_17) :=
  ec7940_1604_1_57 ec7940_1604_1_181 ec7940_1604_1_219

@[reducible] noncomputable def ec7940_1604_1_426 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000004) ec7940_1604_1_48 ec7940_1604_1_346

@[reducible] noncomputable def ec7940_1604_1_541 :
    Nat :=
  ec7940_1604_1_355 ec7940_1604_1_312

@[reducible] noncomputable def ec7940_1604_1_543 :
    Nat :=
  ec7940_1604_1_354 ec7940_1604_1_312

@[reducible] noncomputable def ec7940_1604_1_564 :
    Nat :=
  Nat.mul (nat_lit 30) ec7940_1604_1_541

@[reducible] noncomputable def ec7940_1604_1_565 :
    Nat :=
  Nat.mul (nat_lit 16) ec7940_1604_1_543

@[reducible] noncomputable def ec7940_1604_1_568 :
    Nat :=
  ec7940_1604_1_355 ec7940_1604_1_321

@[reducible] noncomputable def ec7940_1604_1_750 :
    Nat :=
  Nat.add ec7940_1604_1_564 ec7940_1604_1_375

@[reducible] noncomputable def ec7940_1604_1_762 :
    Nat :=
  ec7940_1604_1_20 ec7940_1604_1_750

@[reducible] noncomputable def ec7940_1604_1_858 :
    Nat :=
  Nat.add ec7940_1604_1_568 ec7940_1604_1_565

@[reducible] noncomputable def ec7940_1604_1_869 :
    Nat :=
  ec7940_1604_1_20 ec7940_1604_1_858

@[reducible] noncomputable def ec7940_1604_1_1000 :
    Nat :=
  Nat.add ec7940_1604_1_869 ec7940_1604_1_762

end OAI.NumberTheory.ExtendedRiemannHypothesis.Clock.Formula
end
end


