-- Prove2me | Definitions.hex_f9.hex_10.Def_OAIQ844VE033
-- name    : OAIQ844VE033
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T16:52:42.289042+00:00
-- url     : https://prove2.me/theorems/f91050c5-066a-5e3b-a092-d09219cb72d1
-- title:
--   Definitions bundle OAIQ844VE033 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 296 declarations of OpenAI's Lean: 264 definitions, 1 inductive type or structure and 31 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_106`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_87`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_89`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_93`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_95`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4474_1_96`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_129`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_157`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_158`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_181`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_529`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_538`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_540`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_57`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_74`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_78`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_80`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_86`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_87`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_88`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_89`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_90`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_4810_1_91`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_105`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_136`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_139`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_140`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_144`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_146`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_147`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_148`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_149`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_151`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_152`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_156`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1573`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_1574`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ec48127_8529_1_192` and 225 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_BasePowers`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/BasePowers.lean), [`EffectiveVojta_Jacobian_GluingCorrection`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/GluingCorrection.lean), [`EffectiveVojta_Jacobian_RowTransference`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/RowTransference.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean), [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Obstruction_SmallMasks`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/SmallMasks.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean), [`Transcendence_Shared_PolyAction_Bounds`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/PolyAction/Bounds.lean), [`Transcendence_Shared_PolyAction_Coords`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/PolyAction/Coords.lean), [`Transcendence_Shared_PolyAction_Defs`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/Transcendence/Shared/PolyAction/Defs.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE002`, `OAIQ844VE004`, `OAIQ844VE006`, `OAIQ844VE007`, `OAIQ844VE008`, `OAIQ844VE010`, `OAIQ844VE011`, `OAIQ844VE012` and `OAIQ844VE014` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE061`, `OAIQ844VE062`, `OAIQ844VE063`, `OAIQ844VE064`, `OAIQ844VE065`, `OAIQ844VE066` and `OAIQ844VE069`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.Filter.Basic
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.HasLaw
import Mathlib.Probability.Kernel.CompProdEqIff
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Defs
import Mathlib.Probability.Kernel.RadonNikodym
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.GCongr
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_e5.hex_7b.Def_OAIQ844VE002
import Definitions.hex_72.hex_2d.Def_OAIQ844VE004
import Definitions.hex_3e.hex_a4.Def_OAIQ844VE006
import Definitions.hex_fb.hex_1c.Def_OAIQ844VE007
import Definitions.hex_23.hex_da.Def_OAIQ844VE008
import Definitions.hex_69.hex_ad.Def_OAIQ844VE010
import Definitions.hex_70.hex_6c.Def_OAIQ844VE011
import Definitions.hex_07.hex_bf.Def_OAIQ844VE012
import Definitions.hex_5d.hex_dd.Def_OAIQ844VE014

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_BasePowers
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Jets of base powers

At integer centers, high Frobenius powers in the base slots have constant jets.
-/

section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
open OAI.NumberTheory.ABC.Witt Filter MvPolynomial

variable (p s : ℕ) {ι : Type}

variable [Fact p.Prime]

lemma lastWeight_pos : 0 < (lastWeight p s : ℝ) := by
  rw [lastWeight_cast]
  have hp := (Fact.out (p := p.Prime)).pos
  positivity

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Signed digits for the target

The digit base `θ` is itself a coordinate. We record degree bounds both
including and excluding this coordinate. Adjusting the units digit gives
exact equality on lifts.

The signed representation adapts `OAI.NumberTheory.ABC.Rational.ProbesDigits`
and uses the decoding and degree estimates of the bounded-degree Jacobian argument.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial OAI.NumberTheory.ABC.Rational.Probes
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm
open Real (exp log)

namespace Augmented

variable {B K H : ℝ}

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
@[reducible] noncomputable def ec48127_4474_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6375) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 297) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_95 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5479423) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_96 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1485) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_106 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2125) ec48127_4474_1_59

omit g in
@[reducible] noncomputable def ec48127_4474_1_107 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec48127_4474_1_59

omit g in
theorem ec48127_4810_1_35 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE B K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.BK B K H g

omit g in
theorem ec48127_4810_1_44 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H g

omit g in
@[reducible] noncomputable def ec48127_4810_1_57 :
    CommSemiring.{0} Int :=
  @CommRing.toCommSemiring.{0} Int (@SeminormedCommRing.toCommRing.{0} Int ec48127_4810_1_1)

omit g in
@[reducible] noncomputable def ec48127_4810_1_74 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_78 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2814749762602891652104192) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_80 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_86 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 655359998951424) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_87 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_88 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_89 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2814749762602891652104191) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_90 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 42949672891279474688) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_91 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec48127_4810_1_53

omit g in
theorem ec48127_4810_1_100 :
    ∀ (b c : Real), @LT.lt.{0} Real Real.instLT ec48127_4810_1_90 b → @LE.le.{0} Real Real.instLE b c → @LT.lt.{0} Real Real.instLT ec48127_4810_1_90 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec48127_4810_1_90

omit g in
theorem ec48127_4810_1_106 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec48127_4810_1_88 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec48127_4810_1_88 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec48127_4810_1_88

omit g in
@[reducible] noncomputable def ec48127_4810_1_129 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (Real.exp K) ec48127_4810_1_80

omit g in
@[reducible] noncomputable def ec48127_4810_1_157 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_9 K) ec48127_4810_1_80

omit g in
@[reducible] noncomputable def ec48127_4810_1_158 :
    Real :=
  ec48127_4810_1_3 (@One.toOfNat1.{0} Real (@MulOne.toOne.{0} Real (@MulOneClass.toMulOne.{0} Real (@Monoid.toMulOneClass.{0} Real Real.instMonoid))))

omit g in
@[reducible] noncomputable def ec48127_4810_1_181 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_4810_1_109 B K) ec48127_4810_1_53

omit g in
@[reducible] noncomputable def ec48127_4810_1_529 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_4810_1_203 B K

omit g in
@[reducible] noncomputable def ec48127_4810_1_538 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_4810_1_181 B K

omit g in
@[reducible] noncomputable def ec48127_4810_1_540 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_4810_1_109 B K

omit g in
theorem ec48127_4810_1_553 :
    ∀ (B K : Real), Not (@LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K)) → @LT.lt.{0} Real Real.instLT (ec48127_4810_1_23 K) (ec48127_4810_1_529 B K) :=
  fun (B K : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec48127_4810_1_203 B K) (ec48127_4810_1_23 K))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48127_4810_1_529 B K) (ec48127_4810_1_23 K) h

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec48127_8529_1_6 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit g in
@[reducible] noncomputable def ec48127_8529_1_27 :
    Real → Real :=
  fun (J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J

omit g in
@[reducible] noncomputable def ec48127_8529_1_30 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

omit g in
@[reducible] noncomputable def ec48127_8529_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_42 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_43 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_44 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_45 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_8529_1_51 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_8529_1_30 K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_53 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec48127_8529_1_30 K)

omit g in
theorem ec48127_8529_1_66 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H g

omit g in
@[reducible] noncomputable def ec48127_8529_1_70 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec48127_8529_1_6 B)

omit g in
theorem ec48127_8529_1_74 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE B K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.BK B K H g

omit g in
@[reducible] noncomputable def ec48127_8529_1_76 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_8529_1_6 B)

omit g in
@[reducible] noncomputable def ec48127_8529_1_81 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec48127_8529_1_44

omit g in
@[reducible] noncomputable def ec48127_8529_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec48127_8529_1_45

omit g in
@[reducible] noncomputable def ec48127_8529_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_8529_1_43

omit g in
@[reducible] noncomputable def ec48127_8529_1_93 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_8529_1_43

omit g in
@[reducible] noncomputable def ec48127_8529_1_97 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_8529_1_41

omit g in
@[reducible] noncomputable def ec48127_8529_1_105 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_30 K) (ec48127_8529_1_6 B)

omit g in
@[reducible] noncomputable def ec48127_8529_1_136 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_137 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_139 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1954305) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_140 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_144 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_42 K) (ec48127_8529_1_27 J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_146 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_147 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_148 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_149 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_151 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_152 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1954304) ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_156 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec48127_8529_1_91

omit g in
theorem ec48127_8529_1_159 :
    ∀ (b c : Real), @LE.le.{0} Real Real.instLE ec48127_8529_1_156 b → @LE.le.{0} Real Real.instLE b c → @LE.le.{0} Real Real.instLE ec48127_8529_1_156 c :=
  OAI.NumberTheory.Transcendence.Arith.Scl.chainWW ec48127_8529_1_156

omit g in
@[reducible] noncomputable def ec48127_8529_1_192 :
    Real → Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec48127_8529_1_146

omit g in
@[reducible] noncomputable def ec48127_8529_1_210 :
    Real → Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_200 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_211 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add B ec48127_8529_1_151

omit g in
@[reducible] noncomputable def ec48127_8529_1_215 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_8529_1_151

omit g in
theorem ec48127_8529_1_234 :
    ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero J :=
  fun (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_8529_1_91 J OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hJ

omit g in
@[reducible] noncomputable def ec48127_8529_1_242 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_200 B K)

omit g in
theorem ec48127_8529_1_280 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec48127_8529_1_58)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec48127_8529_1_58)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48127_8529_1_58 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec48127_8529_1_58) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false K ec48127_8529_1_58 (@Eq.refl.{1} Bool Bool.true)).2

omit g in
@[reducible] noncomputable def ec48127_8529_1_283 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_207 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_310 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_229 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_312 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec48127_8529_1_242 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_332 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec48127_8529_1_283 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_351 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_8529_1_210 B K ec48127_8529_1_91

omit g in
@[reducible] noncomputable def ec48127_8529_1_375 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_207 K J) ec48127_8529_1_151

omit g in
@[reducible] noncomputable def ec48127_8529_1_391 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_372 K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_395 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast ec48127_8529_1_281))

omit g in
@[reducible] noncomputable def ec48127_8529_1_399 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 64) ec48127_8529_1_395

omit g in
@[reducible] noncomputable def ec48127_8529_1_402 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_8529_1_395

omit g in
@[reducible] noncomputable def ec48127_8529_1_404 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec48127_8529_1_395

omit g in
@[reducible] noncomputable def ec48127_8529_1_408 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20) ec48127_8529_1_395

omit g in
@[reducible] noncomputable def ec48127_8529_1_410 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_8529_1_395

omit g in
@[reducible] noncomputable def ec48127_8529_1_413 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_398 B K)

omit g in
@[reducible] noncomputable def ec48127_8529_1_443 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_426 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_445 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_430 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_464 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_8529_1_445 K J)

omit g in
@[reducible] noncomputable def ec48127_8529_1_471 :
    Real :=
  ec48127_8529_1_192 ec48127_8529_1_399

omit g in
@[reducible] noncomputable def ec48127_8529_1_490 :
    Real → Real → Real :=
  fun (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_242 B K) ec48127_8529_1_404

omit g in
@[reducible] noncomputable def ec48127_8529_1_519 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48127_8529_1_497

omit g in
@[reducible] noncomputable def ec48127_8529_1_544 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_8529_1_519

omit g in
@[reducible] noncomputable def ec48127_8529_1_1573 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_8529_1_229 K J

omit g in
@[reducible] noncomputable def ec48127_8529_1_1574 :
    Real → Real → Real :=
  fun (B K : Real) ↦ ec48127_8529_1_398 B K

omit g in
@[reducible] noncomputable def ec48127_9062_1_0 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K

omit g in
@[reducible] noncomputable def ec48127_9062_1_4 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit g in
theorem ec48127_9062_1_25 :
    ∀ (K : Real), @Eq.{1} Real (Real.exp K) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (Real.exp K) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (Real.exp K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_34 :
    Real → Real :=
  fun (J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false J

omit g in
@[reducible] noncomputable def ec48127_9062_1_37 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_39 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (Real.exp K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_40 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_41 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec48127_9062_1_42 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit g in
theorem ec48127_9062_1_49 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE B K :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.BK B K H g

omit g in
@[reducible] noncomputable def ec48127_9062_1_52 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_9062_1_0 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_53 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_14 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_59 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec48127_9062_1_0 K)

omit g in
theorem ec48127_9062_1_66 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LE.le.{0} Real Real.instLE (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) (@OfNat.ofNat.{0} Nat (nat_lit 10) (instOfNatNat (nat_lit 10)))) B :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale.hB B K H g

omit g in
@[reducible] noncomputable def ec48127_9062_1_74 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec48127_9062_1_4 B)

omit g in
@[reducible] noncomputable def ec48127_9062_1_76 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1280) ec48127_9062_1_37

omit g in
@[reducible] noncomputable def ec48127_9062_1_77 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_9062_1_40

omit g in
@[reducible] noncomputable def ec48127_9062_1_82 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 100) ec48127_9062_1_42

omit g in
@[reducible] noncomputable def ec48127_9062_1_84 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 12800) ec48127_9062_1_41

omit g in
@[reducible] noncomputable def ec48127_9062_1_85 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec48127_9062_1_42

omit g in
@[reducible] noncomputable def ec48127_9062_1_112 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec48127_9062_1_78

omit g in
@[reducible] noncomputable def ec48127_9062_1_118 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 69) ec48127_9062_1_78

omit g in
@[reducible] noncomputable def ec48127_9062_1_120 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 20493) ec48127_9062_1_78

omit g in
@[reducible] noncomputable def ec48127_9062_1_121 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec48127_9062_1_78

omit g in
@[reducible] noncomputable def ec48127_9062_1_122 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 7) ec48127_9062_1_78

omit g in
@[reducible] noncomputable def ec48127_9062_1_127 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_39 K) (ec48127_9062_1_34 J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_129 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 70) ec48127_9062_1_78

omit g in
@[reducible] noncomputable def ec48127_9062_1_131 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48127_9062_1_78

omit g in
theorem ec48127_9062_1_132 :
    ∀ (J b c : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) ec48127_9062_1_78 b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) J ec48127_9062_1_78) b) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) J c) :=
  fun (J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL J ec48127_9062_1_78

omit g in
@[reducible] noncomputable def ec48127_9062_1_133 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10000000000) ec48127_9062_1_78

omit g in
@[reducible] noncomputable def ec48127_9062_1_134 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 5865) ec48127_9062_1_78

omit g in
@[reducible] noncomputable def ec48127_9062_1_146 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_53 K) (ec48127_9062_1_34 J)

omit g in
theorem ec48127_9062_1_204 :
    ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero J :=
  fun (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec48127_9062_1_78 J OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule hJ

omit g in
theorem ec48127_9062_1_234 :
    ∀ (K : Real), And (@LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec48127_9062_1_68)) (And (@Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec48127_9062_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48127_9062_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K))) (@LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) K → @LE.le.{0} Real Real.instLE K (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) → @Eq.{1} Real (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec48127_9062_1_68) (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)))) :=
  fun (K : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.npowLit Bool.false K ec48127_9062_1_68 (@Eq.refl.{1} Bool Bool.true)).2

omit g in
@[reducible] noncomputable def ec48127_9062_1_236 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec48127_9062_1_177 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_238 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_177 K J)

omit g in
theorem ec48127_9062_1_244 :
    ∀ (K : Real), @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) K ec48127_9062_1_68)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale ec48127_9062_1_68 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K)) :=
  fun (K : Real) ↦ (ec48127_9062_1_234 K).2.1

omit g in
@[reducible] noncomputable def ec48127_9062_1_251 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec48127_9062_1_203 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_264 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_189 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_269 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_203 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_283 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_241 K J)

omit g in
theorem ec48127_9062_1_339 :
    ∀ (K : Real), @Eq.{1} Real (ec48127_9062_1_328 K) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec48127_9062_1_328 K) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne))) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single (ec48127_9062_1_328 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_344 :
    Real :=
  @OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))

omit g in
@[reducible] noncomputable def ec48127_9062_1_349 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec48127_9062_1_328 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_354 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_328 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_367 :
    Real → Real :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 128) (ec48127_9062_1_354 K)

omit g in
@[reducible] noncomputable def ec48127_9062_1_419 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) (ec48127_9062_1_399 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_424 :
    Real → Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_9062_1_413 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_425 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_399 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_434 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_413 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_493 :
    Real :=
  ec48127_9062_1_239 ec48127_9062_1_344 ec48127_9062_1_55

omit g in
@[reducible] noncomputable def ec48127_9062_1_511 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec48127_9062_1_493

omit g in
@[reducible] noncomputable def ec48127_9062_1_521 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_424 K J (ec48127_9062_1_203 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_525 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec48127_9062_1_511

omit g in
@[reducible] noncomputable def ec48127_9062_1_564 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_556 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_680 :
    Real → Real → Real :=
  fun (K J : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec48127_9062_1_679 K J)

omit g in
@[reducible] noncomputable def ec48127_9062_1_1153 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_269 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1156 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_521 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1161 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_434 K J

omit g in
@[reducible] noncomputable def ec48127_9062_1_1166 :
    Real → Real → Real :=
  fun (K J : Real) ↦ ec48127_9062_1_251 K J

omit g in
theorem ec48127_9062_1_1181 :
    ∀ (K J : Real), Not (@LE.le.{0} Real Real.instLE (ec48127_9062_1_679 K J) (ec48127_9062_1_241 K J)) → @LT.lt.{0} Real Real.instLT (ec48127_9062_1_1179 K J) (ec48127_9062_1_1138 K J) :=
  fun (K J : Real) (h : Not (@LE.le.{0} Real Real.instLE (ec48127_9062_1_679 K J) (ec48127_9062_1_241 K J))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec48127_9062_1_1138 K J) (ec48127_9062_1_1179 K J) h

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_GluingCorrection
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Correction of jet discrepancies

After digit substitution, split the discrepancy multipliers by the exponent
of the base slot. Adjust the coefficient at the threshold so that the
low-degree part vanishes at the target. Subtract that part times the
corresponding discrepancy factor. On jets the remainder has the full
prescribed factor by the splitting and the two-scale discrepancy identities.

The energy bounds are independent of the digit parameter `K`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open OAI.NumberTheory.ABC.Witt MvPolynomial Filter

variable {B K H : ℝ}

namespace Augmented

variable {p : ℕ}
  [Fact p.Prime]

/-! ## Digit substitution -/

/-! ## Degree and energy bounds -/

variable (g : Scale B K H)
include g

section

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_48 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec73929_3569_1_38

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_69 :
    Real → Real → Real :=
  ec73929_3569_1_15 (@instHMul.{0} Real ec73929_3569_1_9)

omit g [Fact p.Prime] in
@[reducible] noncomputable def ec73929_3569_1_80 :
    Real → Real → Real :=
  fun (K : Real) ↦ ec73929_3569_1_69 K

end

/-! ## Single correction -/

/-! ## Correcting -/

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_RowTransference
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Short rows for the base equations

For an integer tuple avoiding small linear relations and any sufficiently
large modulus, we construct a nonsingular matrix of short rows, each congruent
to a multiple of the tuple. The absence of short vectors in the dual lattice
lets us approximate a small multiple of the identity with even smaller error
by inhomogeneous transference.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing

open Fintype (card)
open OAI.NumberTheory.Transcendence.Arith

variable {I : Type}

variable {a : I → ℤ} {t : ℤ} {A E : ℝ}

variable [Fintype I]

/-- Prepare all short rows. The modulus must be large compared with
`#I` times the size bound `A` times the exclusion radius `E`.
With `E` large this lets us choose a row-entry bound `S` much smaller than
the absolute value of the modulus (the precise condition is `hmargin`). -/
theorem exists_short_rows [DecidableEq I] (ht : t ≠ 0)
    (hA : ∀ i, |(a i : ℝ)| ≤ A) (hE : 0 < E)
    (hsize : card I * E * A < |(t : ℝ)|)
    (avoid : ∀ b : I → ℤ, (∀ i, |(b i : ℝ)| ≤ E) → b ⬝ᵥ a = 0 → b = 0)
    {S : ℝ} (hS : S ≤ |(t : ℝ)|)
    (hmargin : (card I : ℝ) ^ 3 * |(t : ℝ)| / E < S / 2) :
    ∃ (v : Matrix I I ℤ) (u : I → ℤ) (w : I → I → ℤ), v.det ≠ 0 ∧
      (∀ i j, v i j = u i * a j + t * w i j) ∧
      (∀ i j, |(v i j : ℝ)| ≤ S) ∧
      (∀ i, |(u i : ℝ)| ≤ |(t : ℝ)|) ∧
      (∀ i j, |(w i j : ℝ)| ≤ 1 + A) := by
  have hp : 0 < |(t : ℝ)| := abs_pos.mpr (by exact_mod_cast ht)
  have row (i : I) := TransferLaws.assemblyStep.real (grid a t).toIntSubmodule
    (Pi.single i (S / 2)) _ (div_pos hE hp) (fun y hy hd =>
      ⟨0, by rw [dual_zero ht hA hE hsize avoid y hy hd]; norm_num⟩)
  choose z hz approx using row
  choose u w hu hw using fun i => grid_rep ht (hz i)
  let v : Matrix I I ℤ := Matrix.of fun i j => u i * a j + t * w i j
  have cast : v.map (fun x => (x : ℝ)) = Matrix.of z :=
    Matrix.ext fun i j => (hw i j).symm
  have margin : card I * ((card I : ℝ) ^ 2 / (E / |(t : ℝ)|)) < S / 2 := by
    rwa [← mul_div_assoc, ← pow_succ', div_div_eq_mul_div]
  obtain ⟨hdet, small⟩ := near_diagonal (Matrix.of z) (by positivity) margin approx
  refine ⟨v, u, w, ?_, fun _ _ => rfl, ?_, hu, ?_⟩
  · exact_mod_cast (show (v.det : ℝ) ≠ 0 by rwa [Int.cast_det, cast])
  · rw [← cast] at small
    exact small
  intro i j
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add, mul_one, ← abs_mul,
    show (t : ℝ) * w i j = z i j - u i * (a j : ℝ) by simp [hw]]
  refine (abs_sub ..).trans (add_le_add ((small i j).trans hS) ?_)
  rw [abs_mul]
  exact mul_le_mul (hu i) (hA j) (abs_nonneg _) hp.le

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Defs
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.Finsupp.degree_sumElim _root_.OAI.NumberTheory.Transcendence.PolyAction.Mon.homogEquiv_apply _root_.OAI.NumberTheory.Transcendence.PolyAction.evalVec_apply_zero
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Substitution matrices

For fixed input and output lists of monomials, a polynomial substitution defines
a matrix. Rows correspond to output monomials, columns to input monomials; entries
are coefficients. Thus matrices act covariantly on evaluation columns (when closed
on the chosen lists). Affine specialization `affMat` indexes all monomials with a
total degree cutoff. We use ordinary monomials, not divided by factorials; for
instance the evaluation column always has coefficient 1 in degree zero.

This file has definitions and basics of the index `Mon`.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ τ : Type*} {d : ℕ}

namespace Mon

theorem apply_le (m : Mon σ d) (i : σ) : m.val i ≤ d :=
  (Finsupp.le_degree i m.val).trans m.le

theorem card_le (σ : Type*) [Fintype σ] (d : ℕ) :
    Fintype.card (Mon σ d) ≤ (d + 1) ^ Fintype.card σ := by
  classical
  let f (m : Mon σ d) (i : σ) : Fin (d+1) := ⟨m.val i, Nat.lt_succ_iff.mpr (m.apply_le i)⟩
  have hf : Function.Injective f := by
    intro x y h; ext i
    exact congrArg Fin.val (congrFun h i)
  simpa using Fintype.card_le_of_injective f hf

end Mon

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Coords
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Coordinates and monomial evaluation

Basic conversions between polynomials of total degree ≤ d and coordinate vectors
indexed by `Mon σ d`; evaluation on these vectors is dot product with `evalVec d x`.

We include the option-variable description useful for homogenization and for the
monomial count.
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

variable {σ : Type*} {d : ℕ}

variable {R S : Type*}

section

variable [CommMonoid R] [CommMonoid S]

lemma evalVec_prod [Fintype σ] (x : σ → R) (m : Mon σ d) :
    evalVec d x m = ∏ i, x i ^ m.val i :=
  Finsupp.prod_fintype _ _ (fun _ => pow_zero _)

end

open MvPolynomial

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ844VE.Transcendence_Shared_PolyAction_Bounds
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN
attribute [-simp] _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Bounds on substitution matrices

A general rule transports additive and (graded) multiplicative bounds. Consequences
include coefficient ring degree bounds and ultrametric bounds. We also give norm
bounds, via weighted ℓ¹ as well as the scoped norm instance; these bound even sums
of norms on a row.

For perturbation bounds, we include general Lipschitz estimates in `MvPolynomial`.
These compare evaluations with the variables perturbed, paying an extra factor of
the degree. In the matrix case this gives estimates for perturbing the affine
coefficients (or a general substitution).
-/

section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PolyAction

open MvPolynomial
open scoped MvPolynomialNorm

variable {σ τ υ I J : Type*} {R : Type*} {d : ℕ} {B : ℝ}

section Seminorm

variable [CommRing R] {F : Type*} [FunLike F R ℝ] [RingSeminormClass F R ℝ] {v : F}

open scoped NNReal

lemma seminorm_monoEval_le (h1 : v 1 ≤ 1)
    {a : σ → R} {r : σ → ℝ≥0} (ha : ∀ i, v (a i) ≤ r i)
    (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ radiusWeight r m := by
  induction m using Finsupp.induction_single_one with
  | zero => simpa
  | step m i ih =>
    rw [monoEval_add, monoEval_single, radiusWeight_add, radiusWeight_single, pow_one, pow_one]
    exact (map_mul_le_mul ..).trans (mul_le_mul ih (ha i) (apply_nonneg ..) (radiusWeight_nonneg ..))

lemma seminorm_monoEval_le_pow (h1 : v 1 ≤ 1) (hB : 0 ≤ B)
    {a : σ → R} (ha : ∀ i, v (a i) ≤ B) (m : σ →₀ ℕ) :
    v (monoEval m a) ≤ B ^ m.degree := by
  exact (seminorm_monoEval_le (r := fun _ => ⟨B, hB⟩) h1 ha m).trans_eq
    (radiusWeight_const ⟨B, hB⟩ m)

end Seminorm

section Norm

variable [SeminormedCommRing R]

variable [NormOneClass R]

lemma norm_monoEval_le (hB : 0 ≤ B) {a : σ → R}
    (ha : ∀ i, ‖a i‖ ≤ B) (m : σ →₀ ℕ) :
    ‖monoEval m a‖ ≤ B ^ m.degree :=
  seminorm_monoEval_le_pow (v := SeminormedRing.toRingSeminorm R) (by simp) hB ha m

end Norm

end OAI.NumberTheory.Transcendence.PolyAction
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
attribute [-simp] _root_.Finsupp.degree_sumElim
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Augmenting the seed label with short rows

Use all monomials up to the elimination degree bound to index the rows.
Adjoin the digit base `θ` and all row entries to the seed label. Each
monomial value is multiplied by the seed's auxiliary factor `b`, and
the congruences use the modulus `θ^L * d`.

We construct a target and small lifts satisfying these equations. The
bounds on row length give a degree saving relative to `θ^L * d` even
when `b` is large.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation

open Real (exp log)
open Fintype (card)
open OAI.NumberTheory.Transcendence.PolyAction

/-! ## Setting -/

variable {A D κ H c B K : ℝ}

section

/-- Parameter assumptions for augmenting. -/
structure Setup (A D κ H c B K : ℝ) : Prop extends Scale B K H where
  hA : 10 ^ 10 ≤ A
  hD : cut A ≤ D
  hκ : κ ≤ 1 / exp^[30] K
  sep : exp (exp (cut A)) ≤ B
  hc : 1 ≤ c
  hc' : c ≤ B / 100

end

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

lemma cut_ge : A ≤ cut A := tower (Nat.zero_le 3) _

namespace Setup

include g

lemma Apos : 0 < A := lt_of_lt_of_le (by norm_num) g.hA

lemma cutB : cut A + 1 ≤ B :=
  (Real.add_one_le_exp _).trans ((le_exp _).trans g.sep)

omit g in
@[reducible] noncomputable def ec27162_3608_1_0 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_1 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_4 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit g in
@[reducible] noncomputable def ec27162_3608_1_6 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false A

omit g in
@[reducible] noncomputable def ec27162_3608_1_7 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_11 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 5) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_13 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 25) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_14 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 2) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_15 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 100) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_3608_1_16 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 1) (nat_lit 100)

omit g in
@[reducible] noncomputable def ec27162_3608_1_20 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_3608_1_10 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_21 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec27162_3608_1_3

omit g in
@[reducible] noncomputable def ec27162_3608_1_22 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_3608_1_1

omit g in
@[reducible] noncomputable def ec27162_3608_1_23 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_7

omit g in
@[reducible] noncomputable def ec27162_3608_1_24 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec27162_3608_1_0

omit g in
@[reducible] noncomputable def ec27162_3608_1_26 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_3608_1_12 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_27 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) (nat_lit 1)) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) (nat_lit 1) B (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 404))

omit g in
@[reducible] noncomputable def ec27162_3608_1_33 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_23

omit g in
@[reducible] noncomputable def ec27162_3608_1_38 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_3608_1_22

omit g in
@[reducible] noncomputable def ec27162_3608_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_33

omit g in
@[reducible] noncomputable def ec27162_3608_1_57 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_46

omit g in
@[reducible] noncomputable def ec27162_3608_1_60 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec27162_3608_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit g in
@[reducible] noncomputable def ec27162_3608_1_62 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec27162_3608_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g in
@[reducible] noncomputable def ec27162_3608_1_63 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) (nat_lit 1) ec27162_3608_1_28 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4294967295718122239800))

omit g in
@[reducible] noncomputable def ec27162_3608_1_67 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_57

omit g in
@[reducible] noncomputable def ec27162_3608_1_69 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_67

omit g in
@[reducible] noncomputable def ec27162_3608_1_70 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_69

omit g in
@[reducible] noncomputable def ec27162_3608_1_71 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_3608_1_68 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_72 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_3608_1_1) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec27162_3608_1_1 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_3608_1_60

omit g in
@[reducible] noncomputable def ec27162_3608_1_77 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_70

omit g in
@[reducible] noncomputable def ec27162_3608_1_79 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (@OfNat.ofNat.{0} Real (nat_lit 2) (@instOfNatAtLeastTwo.{0} Real (nat_lit 2) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 1) (instOfNatNat (nat_lit 1))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0)))))))

omit g in
@[reducible] noncomputable def ec27162_3608_1_80 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_77

omit g in
@[reducible] noncomputable def ec27162_3608_1_83 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_80

omit g in
@[reducible] noncomputable def ec27162_3608_1_85 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_3608_1_84 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_86 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_83

omit g in
@[reducible] noncomputable def ec27162_3608_1_87 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_86

omit g in
@[reducible] noncomputable def ec27162_3608_1_88 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_87

omit g in
@[reducible] noncomputable def ec27162_3608_1_91 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_88

omit g in
@[reducible] noncomputable def ec27162_3608_1_92 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_3608_1_90 B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_93 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_91

omit g in
@[reducible] noncomputable def ec27162_3608_1_94 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_93

omit g in
@[reducible] noncomputable def ec27162_3608_1_97 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_94

omit g in
@[reducible] noncomputable def ec27162_3608_1_98 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_7) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_7 ec27162_3608_1_79 ec27162_3608_1_63

omit g in
@[reducible] noncomputable def ec27162_3608_1_99 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_97

omit g in
@[reducible] noncomputable def ec27162_3608_1_101 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_3608_1_22) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec27162_3608_1_22 (ec27162_3608_1_68 A) (ec27162_3608_1_72 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_103 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 404) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 404) ec27162_3608_1_0) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 404) ec27162_3608_1_0 (ec27162_3608_1_90 B) (ec27162_3608_1_27 B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_120 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 404) ec27162_3608_1_24 (ec27162_3608_1_103 B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_130 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec27162_3608_1_38 (ec27162_3608_1_101 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_135 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) ec27162_3608_1_3) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) ec27162_3608_1_3 ec27162_3608_1_96 ec27162_3608_1_62

omit g in
@[reducible] noncomputable def ec27162_3608_1_145 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40000000004) ec27162_3608_1_21 ec27162_3608_1_135

omit g in
@[reducible] noncomputable def ec27162_3608_1_174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_23) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_23 ec27162_3608_1_96 ec27162_3608_1_98

omit g in
@[reducible] noncomputable def ec27162_3608_1_177 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_33) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_33 A ec27162_3608_1_174

omit g in
@[reducible] noncomputable def ec27162_3608_1_188 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_46) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_46 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) (ec27162_3608_1_177 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_198 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_57) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_57 (ec27162_3608_1_26 A) (ec27162_3608_1_188 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_206 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_67) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_67 (ec27162_3608_1_10 A) (ec27162_3608_1_198 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_221 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_69) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_69 (ec27162_3608_1_68 A) (ec27162_3608_1_206 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_230 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_70) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_70 (ec27162_3608_1_85 A) (ec27162_3608_1_221 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_233 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_77) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_77 (ec27162_3608_1_71 A) (ec27162_3608_1_230 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_235 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_80) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_80 (ec27162_3608_1_6 A) (ec27162_3608_1_233 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_238 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_83) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_83 (ec27162_3608_1_20 A) (ec27162_3608_1_235 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_239 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_86) :=
  fun (A B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_86 (ec27162_3608_1_4 B) (ec27162_3608_1_238 A)

omit g in
@[reducible] noncomputable def ec27162_3608_1_243 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_87) :=
  fun (A B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_87 (ec27162_3608_1_92 B) (ec27162_3608_1_239 A B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_246 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_88) :=
  fun (A B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_88 ec27162_3608_1_16 (ec27162_3608_1_243 A B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_247 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_91) :=
  fun (A B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_91 ec27162_3608_1_14 (ec27162_3608_1_246 A B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_250 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_93) :=
  fun (A B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_93 ec27162_3608_1_15 (ec27162_3608_1_247 A B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_251 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_94) :=
  fun (A B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_94 ec27162_3608_1_11 (ec27162_3608_1_250 A B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_252 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294967295718122239800) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294967295718122239800) ec27162_3608_1_97) :=
  fun (A B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294967295718122239800) ec27162_3608_1_97 ec27162_3608_1_13 (ec27162_3608_1_251 A B)

omit g in
@[reducible] noncomputable def ec27162_3608_1_255 :
    Real → Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (A B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4294967295718122239800) ec27162_3608_1_99 (ec27162_3608_1_252 A B)

lemma AB : A ≤ B :=
  cut_ge.trans ((le_add_of_nonneg_right zero_le_one).trans g.cutB)

omit g in
@[reducible] noncomputable def ec27162_4222_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_12 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (nat_lit 1) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_17 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_18 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_19 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_30 :
    Real → Real :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false B

omit g in
@[reducible] noncomputable def ec27162_4222_1_32 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_35 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false A

omit g in
@[reducible] noncomputable def ec27162_4222_1_39 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_44 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_46 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_55 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_58 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 10000000000) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_61 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K Bool.false (nat_lit 9765625) (nat_lit 1)

omit g in
@[reducible] noncomputable def ec27162_4222_1_65 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_4222_1_8 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_8) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec27162_4222_1_8

omit g in
@[reducible] noncomputable def ec27162_4222_1_68 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_8

omit g in
@[reducible] noncomputable def ec27162_4222_1_111 :
    Real → Real :=
  fun (A : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false (ec27162_4222_1_56 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_125 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_4222_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_68) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 25508) ec27162_4222_1_68

omit g in
@[reducible] noncomputable def ec27162_4222_1_127 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_68

omit g in
@[reducible] noncomputable def ec27162_4222_1_164 :
    Real :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false ec27162_4222_1_102

omit g in
@[reducible] noncomputable def ec27162_4222_1_198 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_4222_1_127 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 25508) ec27162_4222_1_127

omit g in
@[reducible] noncomputable def ec27162_4222_1_258 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) ec27162_4222_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_68) :=
  fun (A : Real) ↦ ec27162_4222_1_125 (ec27162_4222_1_35 A)

omit g in
@[reducible] noncomputable def ec27162_4222_1_268 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 680) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 680) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 680) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 680))

omit g in
@[reducible] noncomputable def ec27162_4222_1_269 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064840))

omit g in
@[reducible] noncomputable def ec27162_4222_1_275 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1208925819614629173657604) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1208925819614629173657604) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1208925819614629173657604) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1208925819614629173657604))

omit g in
@[reducible] noncomputable def ec27162_4222_1_276 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944))

omit g in
@[reducible] noncomputable def ec27162_4222_1_279 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000012))

omit g in
@[reducible] noncomputable def ec27162_4222_1_281 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762435980390300) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762435980390300) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762435980390300) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4294901762435980390300))

omit g in
@[reducible] noncomputable def ec27162_4222_1_284 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) (nat_lit 1)) :=
  ec27162_4222_1_12 ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 25508))

omit g in
@[reducible] noncomputable def ec27162_4222_1_289 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 676) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 676) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 676) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 676))

omit g in
@[reducible] noncomputable def ec27162_4222_1_294 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064596) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064596) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 737869762948382064596))

omit g in
@[reducible] noncomputable def ec27162_4222_1_295 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816249581759354560551321600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816249581759354560551321600) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 7922816249581759354560551321600))

omit g in
@[reducible] noncomputable def ec27162_4222_1_296 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516694630420) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516694630420) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516694630420) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516694630420))

omit g in
@[reducible] noncomputable def ec27162_4222_1_297 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 400000002640) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 400000002640) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 400000002640))

omit g in
@[reducible] noncomputable def ec27162_4222_1_298 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4835703278458516699086852) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4835703278458516699086852) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4835703278458516699086852) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4835703278458516699086852))

omit g in
@[reducible] noncomputable def ec27162_4222_1_299 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1382920))

omit g in
@[reducible] noncomputable def ec27162_4222_1_301 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17874000))

omit g in
@[reducible] noncomputable def ec27162_4222_1_303 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 158456324954741698926611005440) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 158456324954741698926611005440) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 158456324954741698926611005440) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 158456324954741698926611005440))

omit g in
@[reducible] noncomputable def ec27162_4222_1_304 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000004) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000004) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000004) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000004))

omit g in
@[reducible] noncomputable def ec27162_4222_1_306 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4))

omit g in
@[reducible] noncomputable def ec27162_4222_1_307 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4294901762865477119900) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4294901762865477119900) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4294901762865477119900) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4294901762865477119900))

omit g in
@[reducible] noncomputable def ec27162_4222_1_309 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 24484) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 24484) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 24484) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 24484))

omit g in
@[reducible] noncomputable def ec27162_4222_1_311 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 31691265003861060642072639897600))

omit g in
@[reducible] noncomputable def ec27162_4222_1_316 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000008) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000008) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40000000008))

omit g in
@[reducible] noncomputable def ec27162_4222_1_324 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12))

omit g in
@[reducible] noncomputable def ec27162_4222_1_332 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) (nat_lit 1) ec27162_4222_1_102 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076))

omit g in
@[reducible] noncomputable def ec27162_4222_1_376 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 140) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 140) (nat_lit 1)) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 140) (nat_lit 1) ec27162_4222_1_164 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 140))

omit g in
@[reducible] noncomputable def ec27162_4222_1_440 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40000000012) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40000000012) ec27162_4222_1_39) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40000000012) ec27162_4222_1_39 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_279

omit g in
@[reducible] noncomputable def ec27162_4222_1_442 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) ec27162_4222_1_17) :=
  fun (A : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) ec27162_4222_1_17 (OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation.cut A) ec27162_4222_1_324

omit g in
@[reducible] noncomputable def ec27162_4222_1_448 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 31691265003861060642072639897600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 31691265003861060642072639897600) ec27162_4222_1_46) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 31691265003861060642072639897600) ec27162_4222_1_46 (ec27162_4222_1_30 B) ec27162_4222_1_311

omit g in
@[reducible] noncomputable def ec27162_4222_1_454 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064840) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064840) ec27162_4222_1_19) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064840) ec27162_4222_1_19 (ec27162_4222_1_30 B) ec27162_4222_1_269

omit g in
@[reducible] noncomputable def ec27162_4222_1_464 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 7922816249581759354560551321600) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 7922816249581759354560551321600) ec27162_4222_1_18) :=
  fun (B : Real) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 7922816249581759354560551321600) ec27162_4222_1_18 (ec27162_4222_1_30 B) ec27162_4222_1_295

omit g in
@[reducible] noncomputable def ec27162_4222_1_465 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 17874000) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 17874000) ec27162_4222_1_32) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 17874000) ec27162_4222_1_32 ec27162_4222_1_58 ec27162_4222_1_301

omit g in
@[reducible] noncomputable def ec27162_4222_1_467 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1382920) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1382920) ec27162_4222_1_44) :=
  @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1382920) ec27162_4222_1_44 ec27162_4222_1_61 ec27162_4222_1_299

omit g in
@[reducible] noncomputable def ec27162_4222_1_468 :
    Real → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 25508) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 25508) ec27162_4222_1_8) :=
  fun (A : Real) ↦ ec27162_4222_1_65 (ec27162_4222_1_55 A) ec27162_4222_1_284

end Setup

/-! ## Target -/

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Quantitative bounds for simultaneous transport

A cost `d` bounds the leakage and, after multiplication by the rate
at the given label, the logarithm of each absolute row sum. These
bounds add under composition.

The hierarchy bounds `S^300` by `X`, `exp (10000 * X)` by `H`, and
`H²` by `log q`. We use `span P a` for `exp (-a * X) * H`. In particular
`span P 388` bounds the log size of the helper values.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport Real

@[reducible] noncomputable def ec74239_1292_1_3 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 400000002640) (nat_lit 1)

@[reducible] noncomputable def ec74239_1292_1_8 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 20) (nat_lit 1)

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_SmallMasks
attribute [-instance] _root_.AlgebraicGeometry.flat_fromSpecStalk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Small representatives of integral masks

At a helper the least residues modulo `ℓ^s` and the entries of
masks in the initial box are bounded by `exp (span P 385)`.
-/

section

namespace OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport

open OAI.NumberTheory.ABC Decoder Transport
open Real (exp log)

@[reducible] noncomputable def ec98142_758_1_66 :
    Real :=
  ec98142_758_1_0 ec98142_758_1_60

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end


