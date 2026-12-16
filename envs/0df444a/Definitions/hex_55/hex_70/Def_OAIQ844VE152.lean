-- Prove2me | Definitions.hex_55.hex_70.Def_OAIQ844VE152
-- name    : OAIQ844VE152
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:49:56.993879+00:00
-- url     : https://prove2.me/theorems/55703196-d606-5708-8240-7209a1672e46
-- title:
--   Definitions bundle OAIQ844VE152 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 355 declarations of OpenAI's Lean: 147 definitions and 208 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_298`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_304`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_314`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_318`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_320`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_362`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_366`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_371`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_372`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_398`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_425`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_426`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_432`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_453`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_459`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_475`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_498`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_500`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_508`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_528`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_530`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_559`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_565`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_574`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_594`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_663`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_675`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_694`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_709`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_716`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_733`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_757`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_764`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_809`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_875`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_2162_1_911`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_4235_1_163`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_4235_1_169`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_4235_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_4235_1_184` and 107 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_TargetDigits`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/TargetDigits.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE129`, `OAIQ844VE130`, `OAIQ844VE131`, `OAIQ844VE132`, `OAIQ844VE133`, `OAIQ844VE134` and `OAIQ844VE135` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE172` and `OAIQ844VE173`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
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
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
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
import Mathlib.MeasureTheory.MeasurableSpace.Constructions
import Mathlib.MeasureTheory.MeasurableSpace.Embedding
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.NumberTheory.Harmonic.Bounds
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
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_2e.hex_84.Def_OAIQ844VE129
import Definitions.hex_43.hex_8a.Def_OAIQ844VE130
import Definitions.hex_de.hex_25.Def_OAIQ844VE131
import Definitions.hex_d2.hex_21.Def_OAIQ844VE132
import Definitions.hex_73.hex_78.Def_OAIQ844VE133
import Definitions.hex_f8.hex_f1.Def_OAIQ844VE134
import Definitions.hex_cb.hex_cf.Def_OAIQ844VE135

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_TargetDigits
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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

variable {B K H : ℝ} (a : Augmented B K H)

/-! ## Bounds -/

variable (g : Scale B K H)
include g

omit g in
@[reducible] noncomputable def ec48127_5092_1_421 :
    Nat :=
  Nat.add ec48127_5092_1_242 ec48127_5092_1_336

omit g in
@[reducible] noncomputable def ec48127_5092_1_433 :
    Nat :=
  ec48127_5092_1_0 ec48127_5092_1_421

/-! ## Target -/

/-! ## Lift -/

omit g in
@[reducible] noncomputable def ec48127_8529_1_277 :
    Nat :=
  ec48127_8529_1_138 ec48127_8529_1_38

omit g in
theorem ec48127_8529_1_1122 :
    ∀ (B K H : Real), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.false K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (B K H : Real) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false K).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero K (ec48127_8529_1_1121 B K H g))

omit g in
theorem ec48127_8529_1_1224 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_151 ec48127_8529_1_543 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_207 K J) ec48127_8529_1_151) (Nat.add ec48127_8529_1_622 ec48127_8529_1_543) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1092 B K H a J i (ec48127_8529_1_207 K J) ec48127_8529_1_151 ec48127_8529_1_622 ec48127_8529_1_543 (ec48127_8529_1_1203 B K H a J i)

omit g in
theorem ec48127_8529_1_1225 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_151 ec48127_8529_1_542 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_207 K J) ec48127_8529_1_151) (Nat.add ec48127_8529_1_618 ec48127_8529_1_542) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1091 B K H a J i (ec48127_8529_1_207 K J) ec48127_8529_1_151 ec48127_8529_1_618 ec48127_8529_1_542 (ec48127_8529_1_1200 B K H a J i)

omit g in
theorem ec48127_8529_1_1240 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3961408123868542474453762048000) ec48127_8529_1_491 (ec48127_8529_1_1075 B K H a J i)) K (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_491 ec48127_8529_1_198) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1085 B K H a J i ec48127_8529_1_198 K (ec48127_8529_1_734 B) (ec48127_8529_1_1219 B K H a J i)

omit g in
theorem ec48127_8529_1_1241 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1980704061011934034615163289600) ec48127_8529_1_487 (ec48127_8529_1_1074 B K H a J i)) K (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec48127_8529_1_487 ec48127_8529_1_199) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1077 B K H a J i ec48127_8529_1_199 K (ec48127_8529_1_737 B) (ec48127_8529_1_1221 B K H a J i)

omit g in
theorem ec48127_8529_1_1256 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_151 ec48127_8529_1_542 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_8529_1_151) (Nat.add ec48127_8529_1_603 ec48127_8529_1_542) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1091 B K H a J i K ec48127_8529_1_151 ec48127_8529_1_603 ec48127_8529_1_542 (ec48127_8529_1_1240 B K H a J i)

omit g in
theorem ec48127_8529_1_1257 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_151 ec48127_8529_1_543 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_8529_1_151) (Nat.add ec48127_8529_1_602 ec48127_8529_1_543) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1092 B K H a J i K ec48127_8529_1_151 ec48127_8529_1_602 ec48127_8529_1_543 (ec48127_8529_1_1241 B K H a J i)

omit g in
theorem ec48127_8529_1_1433 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_207 K J) ec48127_8529_1_151) (Nat.add ec48127_8529_1_622 ec48127_8529_1_543) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1224 B K H a J i (ec48127_8529_1_1326 B K H a J i)

omit g in
theorem ec48127_8529_1_1434 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec48127_8529_1_207 K J) ec48127_8529_1_151) (Nat.add ec48127_8529_1_618 ec48127_8529_1_542) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1225 B K H a J i (ec48127_8529_1_1330 B K H a J i)

omit g in
theorem ec48127_8529_1_1440 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1079 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_8529_1_151) (Nat.add ec48127_8529_1_602 ec48127_8529_1_543) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1257 B K H a J i (ec48127_8529_1_1326 B K H a J i)

omit g in
theorem ec48127_8529_1_1441 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec48127_8529_1_1078 B K H a J i) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add K ec48127_8529_1_151) (Nat.add ec48127_8529_1_603 ec48127_8529_1_542) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1256 B K H a J i (ec48127_8529_1_1330 B K H a J i)

omit g in
theorem ec48127_8529_1_1455 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_560 ec48127_8529_1_886) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1445 B K H a J i ((ec48127_8529_1_392 K J).2.2.2.2.2.2.2.2.2.2.1 ((ec48127_8529_1_392 K J).1 ((ec48127_8529_1_280 K).1 (ec48127_8529_1_1121 B K H g)) (ec48127_8529_1_234 J hJ)))

omit g in
theorem ec48127_8529_1_1458 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.mul (Nat.succ (nat_lit 1638399)) ec48127_8529_1_928) Bool.false :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1066 B K H a J i ec48127_8529_1_928 Bool.false (nat_lit 1638399) (ec48127_8529_1_1455 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1464 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_332 K J) (ec48127_8529_1_375 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_763 ec48127_8529_1_842) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1103 B K H a J i (ec48127_8529_1_332 K J) (ec48127_8529_1_375 K J) ec48127_8529_1_763 ec48127_8529_1_842 (ec48127_8529_1_1087 B K H a J i (ec48127_8529_1_283 K J) ec48127_8529_1_741 (nat_lit 65536) (ec48127_8529_1_1083 B K H a J i ec48127_8529_1_431 (ec48127_8529_1_283 K J) (ec48127_8529_1_1041 B K H a J i) (ec48127_8529_1_1133 B K H a J i))) (ec48127_8529_1_1433 B K H a J i)

omit g in
theorem ec48127_8529_1_1465 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_332 K J) (ec48127_8529_1_375 K J) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_767 ec48127_8529_1_841) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1105 B K H a J i (ec48127_8529_1_332 K J) (ec48127_8529_1_375 K J) ec48127_8529_1_767 ec48127_8529_1_841 (ec48127_8529_1_1097 B K H a J i (ec48127_8529_1_283 K J) ec48127_8529_1_752 (nat_lit 65536) (ec48127_8529_1_1082 B K H a J i ec48127_8529_1_428 (ec48127_8529_1_283 K J) (ec48127_8529_1_1042 B K H a J i) (ec48127_8529_1_1132 B K H a J i))) (ec48127_8529_1_1434 B K H a J i)

omit g in
theorem ec48127_8529_1_1466 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_767 ec48127_8529_1_841) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1465 B K H a J i (ec48127_8529_1_588 K J hJ)

omit g in
theorem ec48127_8529_1_1467 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_763 ec48127_8529_1_842) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1464 B K H a J i (ec48127_8529_1_588 K J hJ)

omit g in
theorem ec48127_8529_1_1468 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 24)) ec48127_8529_1_933) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_933 Bool.true (nat_lit 24) (ec48127_8529_1_1466 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1469 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.mul (Nat.succ (nat_lit 24)) ec48127_8529_1_931) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1088 B K H a J i ec48127_8529_1_931 Bool.true (nat_lit 24) (ec48127_8529_1_1467 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1472 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) ec48127_8529_1_922 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_939 ec48127_8529_1_922) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1094 B K H a J i ec48127_8529_1_939 ec48127_8529_1_922 Bool.true Bool.true (ec48127_8529_1_1469 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1473 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_923 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_941 ec48127_8529_1_923) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_941 ec48127_8529_1_923 Bool.true Bool.true (ec48127_8529_1_1468 B K H a J hJ i)

omit g in
theorem ec48127_8529_1_1480 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_51 K) (ec48127_8529_1_215 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1079 B K H a J i) (Nat.add ec48127_8529_1_723 ec48127_8529_1_828) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1103 B K H a J i (ec48127_8529_1_51 K) (ec48127_8529_1_215 K) ec48127_8529_1_723 ec48127_8529_1_828 (ec48127_8529_1_1087 B K H a J i (ec48127_8529_1_30 K) ec48127_8529_1_699 (nat_lit 65536) (ec48127_8529_1_1083 B K H a J i ec48127_8529_1_409 (ec48127_8529_1_30 K) (ec48127_8529_1_1032 B K H a J i) (ec48127_8529_1_1138 B K H a J i))) (ec48127_8529_1_1440 B K H a J i)

omit g in
theorem ec48127_8529_1_1481 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), @LT.lt.{0} Real Real.instLT (ec48127_8529_1_51 K) (ec48127_8529_1_215 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_717 ec48127_8529_1_824) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1105 B K H a J i (ec48127_8529_1_51 K) (ec48127_8529_1_215 K) ec48127_8529_1_717 ec48127_8529_1_824 (ec48127_8529_1_1097 B K H a J i (ec48127_8529_1_30 K) ec48127_8529_1_705 (nat_lit 65536) (ec48127_8529_1_1082 B K H a J i ec48127_8529_1_406 (ec48127_8529_1_30 K) (ec48127_8529_1_1031 B K H a J i) (ec48127_8529_1_1139 B K H a J i))) (ec48127_8529_1_1441 B K H a J i)

omit g in
theorem ec48127_8529_1_1493 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_717 ec48127_8529_1_824) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1481 B K H a J i (ec48127_8529_1_1122 B K H g)

omit g in
theorem ec48127_8529_1_1501 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.mul (Nat.succ (nat_lit 819199)) ec48127_8529_1_919) Bool.true :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1089 B K H a J i ec48127_8529_1_919 Bool.true (nat_lit 819199) (ec48127_8529_1_1493 B K H a g J i)

omit g in
theorem ec48127_8529_1_1543 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_956 ec48127_8529_1_936) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1431 B K H a g J i (ec48127_8529_1_1458 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1544 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) ec48127_8529_1_1049 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1061 B K H a J i) (Nat.add ec48127_8529_1_1016 ec48127_8529_1_1049) (Bool.or Bool.false Bool.false) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1070 B K H a J i ec48127_8529_1_1016 ec48127_8529_1_1049 Bool.false Bool.false (ec48127_8529_1_1543 B K H a g J hJ i)

omit g in
theorem ec48127_8529_1_1550 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_941 ec48127_8529_1_923) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1473 B K H a J hJ i (ec48127_8529_1_1501 B K H a g J i)

omit g in
theorem ec48127_8529_1_1552 :
    ∀ (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H), OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H → ∀ (J : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J → ∀ (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) ec48127_8529_1_1039 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec48127_8529_1_1078 B K H a J i) (Nat.add ec48127_8529_1_1013 ec48127_8529_1_1039) (Bool.or Bool.true Bool.true) :=
  fun (B K H : Real) (a : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented B K H) (g : OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Scale B K H) (J : Real) (hJ : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)) J) (i : Option.{0} (@OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Augmented.ι B K H a)) ↦ ec48127_8529_1_1093 B K H a J i ec48127_8529_1_1013 ec48127_8529_1_1039 Bool.true Bool.true (ec48127_8529_1_1550 B K H a g J hJ i)

end Augmented

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# An explicit length threshold for the positive-slot argument

We make the parameter choices in the slot-counting argument explicit.
For complexity B (generator and path count/length, move cost,
dimension), choose K ≥ exp(B⁸) and aim at error 1/K.
A length parameter m ≥ exp(K²⁰) suffices.

A logarithmic lower bound on the harmonic sum gives concentration
even after weighting deviations exponentially.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian.Count Real

variable {I : Type} [Fintype I] {m p L : ℕ} {B H K : ℝ}

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_298 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_2162_1_160

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_304 :
    Nat :=
  ec76064_2162_1_226 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_314 :
    Nat :=
  ec76064_2162_1_229 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_318 :
    Nat :=
  Nat.mul (nat_lit 495615) ec76064_2162_1_190

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_320 :
    Nat :=
  ec76064_2162_1_154 ec76064_2162_1_80

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_362 :
    Nat :=
  ec76064_2162_1_226 ec76064_2162_1_48

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_366 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec76064_2162_1_328

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_371 :
    Nat :=
  Nat.mul (nat_lit 495616) ec76064_2162_1_304

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_372 :
    Nat :=
  Nat.mul (nat_lit 377) ec76064_2162_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_398 :
    Nat :=
  ec76064_2162_1_213 ec76064_2162_1_23

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_425 :
    Nat :=
  ec76064_2162_1_341 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_426 :
    Nat :=
  ec76064_2162_1_345 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_432 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 495613)) ec76064_2162_1_298

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_453 :
    Nat :=
  ec76064_2162_1_229 ec76064_2162_1_139

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_459 :
    Nat :=
  ec76064_2162_1_340 ec76064_2162_1_18

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_475 :
    Nat :=
  ec76064_2162_1_213 ec76064_2162_1_139

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_498 :
    Nat :=
  Nat.mul (nat_lit 65536) ec76064_2162_1_453

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_500 :
    Nat :=
  ec76064_2162_1_338 ec76064_2162_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_508 :
    Nat :=
  Nat.mul (nat_lit 16) ec76064_2162_1_475

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_528 :
    Nat :=
  ec76064_2162_1_334 ec76064_2162_1_117

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_530 :
    Nat :=
  ec76064_2162_1_344 ec76064_2162_1_126

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_559 :
    Nat :=
  ec76064_2162_1_334 ec76064_2162_1_167

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_565 :
    Nat :=
  Nat.add ec76064_2162_1_500 (nat_lit 0)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_574 :
    Nat :=
  ec76064_2162_1_341 ec76064_2162_1_165

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_594 :
    Nat :=
  Nat.add ec76064_2162_1_318 ec76064_2162_1_320

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_663 :
    Nat :=
  Nat.add ec76064_2162_1_371 ec76064_2162_1_418

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_675 :
    Nat :=
  Nat.add ec76064_2162_1_398 ec76064_2162_1_366

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_694 :
    Nat :=
  Nat.add ec76064_2162_1_425 ec76064_2162_1_459

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_709 :
    Nat :=
  Nat.add ec76064_2162_1_528 ec76064_2162_1_426

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_716 :
    Nat :=
  Nat.add ec76064_2162_1_372 ec76064_2162_1_508

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_733 :
    Nat :=
  ec76064_2162_1_83 ec76064_2162_1_694

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_757 :
    Nat :=
  ec76064_2162_1_83 ec76064_2162_1_709

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_764 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 65535)) ec76064_2162_1_716

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_809 :
    Nat :=
  Nat.add ec76064_2162_1_362 ec76064_2162_1_656

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_875 :
    Nat :=
  Nat.add ec76064_2162_1_498 ec76064_2162_1_675

omit [Fintype I] in
@[reducible] noncomputable def ec76064_2162_1_911 :
    Nat :=
  ec76064_2162_1_83 ec76064_2162_1_875

omit [Fintype I] in
theorem ec76064_2162_1_1938 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_269 (nat_lit 1)) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1571 K b R (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1764)) (ec76064_2162_1_1905 K b R)

omit [Fintype I] in
theorem ec76064_2162_1_1948 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_275 ec76064_2162_1_18) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1694 K b R M ec76064_2162_1_18 ec76064_2162_1_150 (ec76064_2162_1_624 M) (ec76064_2162_1_1935 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_1982 :
    ∀ (R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec76064_2162_1_491 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false R)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec76064_2162_1_491 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) R) :=
  fun (R : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ ec76064_2162_1_145 (ec76064_2162_1_491 R) R (ec76064_2162_1_1981 R hR)

omit [Fintype I] in
theorem ec76064_2162_1_1983 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_294 (nat_lit 1)) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1745 K b R M (nat_lit 1) ec76064_2162_1_150 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1892)) (ec76064_2162_1_1977 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2032 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_2162_1_1276 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860 ec76064_2162_1_749) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1923 K b R M ec76064_2162_1_749 (ec76064_2162_1_1276 K b R) (ec76064_2162_1_1850 K b R M) (ec76064_2162_1_2024 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2048 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_2162_1_1586) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1586 Bool.false (nat_lit 127) (ec76064_2162_1_1917 K b R M (ec76064_2162_1_124 K) (ec76064_2162_1_613 K) ec76064_2162_1_1308 ec76064_2162_1_1283 (ec76064_2162_1_1911 K b R M (ec76064_2162_1_15 K) ec76064_2162_1_1301 (nat_lit 8) (ec76064_2162_1_1908 K b R M ec76064_2162_1_838 (ec76064_2162_1_15 K) (ec76064_2162_1_1897 K b R M) (ec76064_2162_1_1910 K b R M))) (ec76064_2162_1_1906 K b R M ec76064_2162_1_822 (ec76064_2162_1_613 K) (ec76064_2162_1_1895 K b R M) (ec76064_2162_1_1991 K b R M)) (ec76064_2162_1_444 K))

omit [Fintype I] in
theorem ec76064_2162_1_2049 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1584) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_1584 Bool.false (nat_lit 255) (ec76064_2162_1_1928 K b R M (ec76064_2162_1_124 K) (ec76064_2162_1_613 K) ec76064_2162_1_1316 ec76064_2162_1_1288 (ec76064_2162_1_1931 K b R M (ec76064_2162_1_15 K) ec76064_2162_1_1296 (nat_lit 8) (ec76064_2162_1_1923 K b R M ec76064_2162_1_837 (ec76064_2162_1_15 K) (ec76064_2162_1_1898 K b R M) (ec76064_2162_1_1922 K b R M))) (ec76064_2162_1_1921 K b R M ec76064_2162_1_820 (ec76064_2162_1_613 K) (ec76064_2162_1_1896 K b R M) (ec76064_2162_1_1992 K b R M)) (ec76064_2162_1_444 K))

omit [Fintype I] in
theorem ec76064_2162_1_2060 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (ec76064_2162_1_892 R) ec76064_2162_1_1384 → @LE.le.{0} Real Real.instLE (ec76064_2162_1_1276 K b R) (ec76064_2162_1_892 R) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1244 ec76064_2162_1_1384) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1933 K b R M (ec76064_2162_1_1276 K b R) (ec76064_2162_1_892 R) ec76064_2162_1_1244 ec76064_2162_1_1384 (ec76064_2162_1_2032 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2068 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) ec76064_2162_1_88 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_860 ec76064_2162_1_720) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1921 K b R M ec76064_2162_1_720 ec76064_2162_1_88 (ec76064_2162_1_1846 K b R M) (ec76064_2162_1_2033 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2069 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_88) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860 ec76064_2162_1_720) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1923 K b R M ec76064_2162_1_720 ec76064_2162_1_88 (ec76064_2162_1_1846 K b R M) (ec76064_2162_1_2033 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2080 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) ec76064_2162_1_1426 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1593 ec76064_2162_1_1426) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1919 K b R M ec76064_2162_1_1593 ec76064_2162_1_1426 Bool.false Bool.false (ec76064_2162_1_2048 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2083 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_660 K) (ec76064_2162_1_623 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1267 ec76064_2162_1_1279) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1914 K b R M (ec76064_2162_1_660 K) (ec76064_2162_1_623 K) ec76064_2162_1_1267 ec76064_2162_1_1279 (ec76064_2162_1_1908 K b R M ec76064_2162_1_786 (ec76064_2162_1_660 K) (ec76064_2162_1_1887 K b R M) (ec76064_2162_1_2011 K b R M)) (ec76064_2162_1_1908 K b R M ec76064_2162_1_822 (ec76064_2162_1_613 K) (ec76064_2162_1_1895 K b R M) (ec76064_2162_1_1991 K b R M))

omit [Fintype I] in
theorem ec76064_2162_1_2084 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add ec76064_2162_1_1267 ec76064_2162_1_1279) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2083 K b R M (ec76064_2162_1_620 K)

omit [Fintype I] in
theorem ec76064_2162_1_2086 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_660 K) (ec76064_2162_1_623 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1270 ec76064_2162_1_1282) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1925 K b R M (ec76064_2162_1_660 K) (ec76064_2162_1_623 K) ec76064_2162_1_1270 ec76064_2162_1_1282 (ec76064_2162_1_1923 K b R M ec76064_2162_1_788 (ec76064_2162_1_660 K) (ec76064_2162_1_1888 K b R M) (ec76064_2162_1_2012 K b R M)) (ec76064_2162_1_1923 K b R M ec76064_2162_1_820 (ec76064_2162_1_613 K) (ec76064_2162_1_1896 K b R M) (ec76064_2162_1_1992 K b R M))

omit [Fintype I] in
theorem ec76064_2162_1_2087 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1270 ec76064_2162_1_1282) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2086 K b R M (ec76064_2162_1_620 K)

omit [Fintype I] in
theorem ec76064_2162_1_2089 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_2162_1_88) (Nat.mul (nat_lit 256) ec76064_2162_1_1234) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1932 K b R M ec76064_2162_1_88 ec76064_2162_1_1234 (nat_lit 256) (ec76064_2162_1_2068 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2104 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_91) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860 ec76064_2162_1_687) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1923 K b R M ec76064_2162_1_687 ec76064_2162_1_91 (ec76064_2162_1_1841 K b R M) (ec76064_2162_1_2070 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2109 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ (nat_lit 127)) ec76064_2162_1_1561) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M ec76064_2162_1_1561 Bool.false (nat_lit 127) (ec76064_2162_1_2084 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2110 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1560) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_1560 Bool.false (nat_lit 255) (ec76064_2162_1_2087 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2126 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_2162_1_91)) (Nat.mul (nat_lit 1) ec76064_2162_1_1228) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1931 K b R M ec76064_2162_1_91 ec76064_2162_1_1228 (nat_lit 1) (ec76064_2162_1_2104 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2142 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1594 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1567 ec76064_2162_1_1594) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1567 ec76064_2162_1_1594 Bool.false Bool.false (ec76064_2162_1_2110 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2148 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_88) ec76064_2162_1_1235 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_2162_1_159 ec76064_2162_1_88)) (Nat.add ec76064_2162_1_1239 ec76064_2162_1_1235) :=
  fun (K b R M : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_2162_1_1924 K b R M) ec76064_2162_1_159 ec76064_2162_1_88 ec76064_2162_1_1239 ec76064_2162_1_1235 (ec76064_2162_1_2126 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2162 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_827 K) (ec76064_2162_1_660 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1254 ec76064_2162_1_1271) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1925 K b R M (ec76064_2162_1_827 K) (ec76064_2162_1_660 K) ec76064_2162_1_1254 ec76064_2162_1_1271 (ec76064_2162_1_1923 K b R M ec76064_2162_1_770 (ec76064_2162_1_827 K) (ec76064_2162_1_1877 K b R M) (ec76064_2162_1_2018 K b R M)) (ec76064_2162_1_1921 K b R M ec76064_2162_1_788 (ec76064_2162_1_660 K) (ec76064_2162_1_1888 K b R M) (ec76064_2162_1_2012 K b R M))

omit [Fintype I] in
theorem ec76064_2162_1_2165 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_89) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860 ec76064_2162_1_626) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1923 K b R M ec76064_2162_1_626 ec76064_2162_1_89 (ec76064_2162_1_1828 K b R M) (ec76064_2162_1_2133 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2171 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1254 ec76064_2162_1_1271) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2162 K b R M (ec76064_2162_1_1550 K)

omit [Fintype I] in
theorem ec76064_2162_1_2194 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) ec76064_2162_1_834 ec76064_2162_1_1058 → @Eq.{1} Real ec76064_2162_1_834 ec76064_2162_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1188 ec76064_2162_1_1058) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1928 K b R M ec76064_2162_1_89 ec76064_2162_1_834 ec76064_2162_1_1188 ec76064_2162_1_1058 (ec76064_2162_1_2165 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2195 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1542) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_1542 Bool.false (nat_lit 255) (ec76064_2162_1_2171 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2209 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_2162_1_1276 K b R))) (Nat.mul (nat_lit 65536) ec76064_2162_1_1330) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1961 K b R M (ec76064_2162_1_1276 K b R) ec76064_2162_1_1330 (nat_lit 65536) (ec76064_2162_1_2179 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2225 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) ec76064_2162_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_860 ec76064_2162_1_575) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1921 K b R M ec76064_2162_1_575 ec76064_2162_1_95 (ec76064_2162_1_1781 K b R M) (ec76064_2162_1_2204 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2226 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_2162_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_860 ec76064_2162_1_575) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1923 K b R M ec76064_2162_1_575 ec76064_2162_1_95 (ec76064_2162_1_1781 K b R M) (ec76064_2162_1_2204 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2236 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1255 K b R) ec76064_2162_1_247) ec76064_2162_1_1503 → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_2162_1_1276 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1255 K b R) ec76064_2162_1_247) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1337 ec76064_2162_1_1503) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1963 K b R M (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_2162_1_1276 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1255 K b R) ec76064_2162_1_247) ec76064_2162_1_1337 ec76064_2162_1_1503 (ec76064_2162_1_2209 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2238 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) ec76064_2162_1_640 ec76064_2162_1_1035 → @Eq.{1} Real ec76064_2162_1_640 ec76064_2162_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1142 ec76064_2162_1_1035) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1928 K b R M ec76064_2162_1_95 ec76064_2162_1_640 ec76064_2162_1_1142 ec76064_2162_1_1035 (ec76064_2162_1_2226 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2246 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_247 ec76064_2162_1_1038 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1255 K b R) ec76064_2162_1_247) (Nat.add ec76064_2162_1_1324 ec76064_2162_1_1038) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1959 K b R M (ec76064_2162_1_1255 K b R) ec76064_2162_1_247 ec76064_2162_1_1324 ec76064_2162_1_1038 (ec76064_2162_1_2218 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2258 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) ec76064_2162_1_834 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_860 ec76064_2162_1_473) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1921 K b R M ec76064_2162_1_473 ec76064_2162_1_834 (ec76064_2162_1_1471 R) (ec76064_2162_1_2243 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2275 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 91632) ec76064_2162_1_860 (ec76064_2162_1_1904 K b R M)) ec76064_2162_1_640 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_860 ec76064_2162_1_381) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1921 K b R M ec76064_2162_1_381 ec76064_2162_1_640 (ec76064_2162_1_1368 R) (ec76064_2162_1_2259 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2323 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1567 ec76064_2162_1_1594) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2142 K b R M (ec76064_2162_1_2049 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2338 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_726 M) ec76064_2162_1_1456 → @LE.le.{0} Real Real.instLE (ec76064_2162_1_546 M) (ec76064_2162_1_726 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1285 ec76064_2162_1_1456) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1964 K b R M (ec76064_2162_1_546 M) (ec76064_2162_1_726 M) ec76064_2162_1_1285 ec76064_2162_1_1456 (ec76064_2162_1_2307 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2343 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_2162_1_159 ec76064_2162_1_88)) (Nat.add ec76064_2162_1_1239 ec76064_2162_1_1235) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2148 K b R M (ec76064_2162_1_2069 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2359 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1816 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1762 ec76064_2162_1_1816) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1762 ec76064_2162_1_1816 Bool.false Bool.false (ec76064_2162_1_2323 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2365 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1924 K b R M) ec76064_2162_1_95 ec76064_2162_1_1138 → @Eq.{1} Real ec76064_2162_1_95 ec76064_2162_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1515 ec76064_2162_1_1138) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1928 K b R M ec76064_2162_1_417 ec76064_2162_1_95 ec76064_2162_1_1515 ec76064_2162_1_1138 (ec76064_2162_1_2343 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2397 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_546 M) ec76064_2162_1_1278 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1437 K b R) (ec76064_2162_1_546 M)) (Nat.add ec76064_2162_1_1258 ec76064_2162_1_1278) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1959 K b R M (ec76064_2162_1_1437 K b R) (ec76064_2162_1_546 M) ec76064_2162_1_1258 ec76064_2162_1_1278 (ec76064_2162_1_2379 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2437 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (ec76064_2162_1_1494 K b R M) ec76064_2162_1_1549 → @Eq.{1} Real (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1494 K b R M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1241 ec76064_2162_1_1549) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1960 K b R M (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1494 K b R M) ec76064_2162_1_1241 ec76064_2162_1_1549 (ec76064_2162_1_2420 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2441 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) ec76064_2162_1_669 ec76064_2162_1_1063 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_43 M) ec76064_2162_1_669) (Nat.add ec76064_2162_1_1220 ec76064_2162_1_1063) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1959 K b R M (ec76064_2162_1_43 M) ec76064_2162_1_669 ec76064_2162_1_1220 ec76064_2162_1_1063 (ec76064_2162_1_2435 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2452 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_834 ec76064_2162_1_89 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1188 ec76064_2162_1_1058) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2194 K b R M (ec76064_2162_1_2258 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2453 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1188 ec76064_2162_1_1058) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2452 K b R M ec76064_2162_1_1398

omit [Fintype I] in
theorem ec76064_2162_1_2460 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_2162_1_1444) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_1444 Bool.false (nat_lit 255) (ec76064_2162_1_2453 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2476 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1663 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1454 ec76064_2162_1_1663) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1454 ec76064_2162_1_1663 Bool.false Bool.false (ec76064_2162_1_2460 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2487 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_640 ec76064_2162_1_95 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1142 ec76064_2162_1_1035) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2238 K b R M (ec76064_2162_1_2275 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2488 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1142 ec76064_2162_1_1035) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2487 K b R M ec76064_2162_1_705

omit [Fintype I] in
theorem ec76064_2162_1_2496 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 1791)) ec76064_2162_1_1419) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_1419 Bool.false (nat_lit 1791) (ec76064_2162_1_2488 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2505 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) ec76064_2162_1_1765 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1435 ec76064_2162_1_1765) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M ec76064_2162_1_1435 ec76064_2162_1_1765 Bool.false Bool.false (ec76064_2162_1_2496 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2517 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec76064_2162_1_634) (Nat.mul (nat_lit 1) ec76064_2162_1_1043) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1969 K b R M ec76064_2162_1_634 ec76064_2162_1_1043 (nat_lit 1) (ec76064_2162_1_2507 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2521 :
    ∀ (K b R M : Real), @Eq.{1} Real ec76064_2162_1_95 ec76064_2162_1_417 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1515 ec76064_2162_1_1138) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2365 K b R M (ec76064_2162_1_2225 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2522 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1515 ec76064_2162_1_1138) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2521 K b R M ec76064_2162_1_438

omit [Fintype I] in
theorem ec76064_2162_1_2526 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1048576) ec76064_2162_1_150) (Nat.mul (nat_lit 1048576) ec76064_2162_1_1019) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1969 K b R M ec76064_2162_1_150 ec76064_2162_1_1019 (nat_lit 1048576) (ec76064_2162_1_2514 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2528 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ (nat_lit 1791)) ec76064_2162_1_1658) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M ec76064_2162_1_1658 Bool.false (nat_lit 1791) (ec76064_2162_1_2522 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2533 :
    ∀ (K b R M : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add (nat_lit 0) ec76064_2162_1_1019) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1963 K b R M OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_2162_1_150 (nat_lit 0) ec76064_2162_1_1019 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_2162_1_1954 K b R M)) (ec76064_2162_1_2514 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2534 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add (nat_lit 0) ec76064_2162_1_1019) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2533 K b R M OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] in
theorem ec76064_2162_1_2536 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 687096)) ec76064_2162_1_1040) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1040 Bool.true (nat_lit 687096) (ec76064_2162_1_2534 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2554 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1437 K b R) (ec76064_2162_1_546 M)) (Nat.add ec76064_2162_1_1258 ec76064_2162_1_1278) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2397 K b R M (ec76064_2162_1_2309 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2578 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1255 K b R) ec76064_2162_1_247) (Nat.add ec76064_2162_1_1324 ec76064_2162_1_1038) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2246 K b R M (ec76064_2162_1_2526 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2608 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_2162_1_1954 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_43 M) ec76064_2162_1_669) (Nat.add ec76064_2162_1_1220 ec76064_2162_1_1063) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2441 K b R M (ec76064_2162_1_2517 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2615 :
    ∀ (K b R M : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_2162_1_1276 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_2162_1_1255 K b R) ec76064_2162_1_247) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1337 ec76064_2162_1_1503) Bool.true :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2236 K b R M (ec76064_2162_1_2578 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2616 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1454 ec76064_2162_1_1663) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2476 K b R M (ec76064_2162_1_2528 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2618 :
    ∀ (K b R M : Real), @Eq.{1} Real (ec76064_2162_1_1511 K b R M) (ec76064_2162_1_1494 K b R M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1241 ec76064_2162_1_1549) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2437 K b R M (ec76064_2162_1_2554 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2626 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1337 ec76064_2162_1_1503) Bool.true :=
  fun (K b R M : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ ec76064_2162_1_2615 K b R M ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec76064_2162_1_1255 K b R)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_1255 K b R) (ec76064_2162_1_2025 K b R hR)))

omit [Fintype I] in
theorem ec76064_2162_1_2628 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.mul (Nat.succ (nat_lit 1)) ec76064_2162_1_1686) Bool.true :=
  fun (K b R M : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ ec76064_2162_1_1965 K b R M ec76064_2162_1_1686 Bool.true (nat_lit 1) (ec76064_2162_1_2626 K b R M hR)

omit [Fintype I] in
theorem ec76064_2162_1_2630 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) ec76064_2162_1_1818 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1690 ec76064_2162_1_1818) (Bool.or Bool.true Bool.false) :=
  fun (K b R M : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ ec76064_2162_1_1966 K b R M ec76064_2162_1_1690 ec76064_2162_1_1818 Bool.true Bool.false (ec76064_2162_1_2628 K b R M hR)

omit [Fintype I] in
theorem ec76064_2162_1_2654 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (ec76064_2162_1_546 M) (ec76064_2162_1_726 M) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1954 K b R M) (Nat.add ec76064_2162_1_1285 ec76064_2162_1_1456) Bool.false :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2338 K b R M (ec76064_2162_1_2608 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2669 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1435 ec76064_2162_1_1765) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2505 K b R M (ec76064_2162_1_2616 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2675 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add ec76064_2162_1_1762 ec76064_2162_1_1816) (Bool.or Bool.false Bool.false) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2359 K b R M (ec76064_2162_1_2669 K b R M)

omit [Fintype I] in
theorem ec76064_2162_1_2758 :
    ∀ (R : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false (ec76064_2162_1_491 R))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.swell (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.sgn Bool.false R)) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec76064_2162_1_491 R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) R) :=
  fun (R : Real) (hR : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) R) ↦ ec76064_2162_1_1982 R hR

omit [Fintype I] in
theorem ec76064_2162_1_2759 :
    ∀ (M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_490 M) :=
  fun (M : Real) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) ↦ ec76064_2162_1_1979 M hM

omit [Fintype I] in
theorem ec76064_2162_1_2761 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_269 (nat_lit 1)) :=
  fun (K b R : Real) ↦ ec76064_2162_1_1938 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2770 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1918 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2774 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1929 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2775 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1919 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2778 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) ec76064_2162_1_126 (ec76064_2162_1_1528 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1953 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2782 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_275 ec76064_2162_1_18) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1948 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2783 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_294 (nat_lit 1)) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1983 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2784 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1927 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2786 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_294 d) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1744 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2787 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_275 d) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_1695 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2797 :
    ∀ (K b R M : Real), Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802) → @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_2769 K b R M) :=
  fun (K b R M : Real) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802)) ↦ ec76064_2162_1_846 (ec76064_2162_1_2769 K b R M) ec76064_2162_1_1974 (ec76064_2162_1_2796 K b R M h)

omit [Fintype I] in
theorem ec76064_2162_1_2798 :
    ∀ (K b R M : Real), Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_819) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_2769 K b R M)) :=
  fun (K b R M : Real) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802)) ↦ ec76064_2162_1_844 (ec76064_2162_1_2769 K b R M) (ec76064_2162_1_2796 K b R M h) ec76064_2162_1_1973

omit [Fintype I] in
theorem ec76064_2162_1_2799 :
    ∀ (K b R M : Real), Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1430 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M))) :=
  fun (K b R M : Real) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802)) ↦ (ec76064_2162_1_2794 K b R M).2.2.2.2.1 (ec76064_2162_1_2797 K b R M h)

omit [Fintype I] in
theorem ec76064_2162_1_2800 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1255 K b R) (ec76064_2162_1_795 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1255 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_795 K))) :=
  fun (K b R M : Real) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802)) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec76064_2162_1_1255 K b R) (ec76064_2162_1_795 K)).2.2.2.2.2.2.2.2.2.2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.notLe (ec76064_2162_1_2767 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.revLe (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_2162_1_2767 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_2162_1_2769 K b R M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (OAI.NumberTheory.Transcendence.Arith.Scl.skipGuard (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_2162_1_2767 K b R) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_490 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_2162_1_2769 K b R M) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (ec76064_2162_1_2794 K b R M).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec76064_2162_1_490 M) (ec76064_2162_1_2759 M hM))) (ec76064_2162_1_2797 K b R M h)))

omit [Fintype I] in
theorem ec76064_2162_1_2806 :
    ∀ (K b R : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1764) ec76064_2162_1_269 (ec76064_2162_1_1536 K b R)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_269 (nat_lit 1)) :=
  fun (K b R : Real) ↦ ec76064_2162_1_2761 K b R

omit [Fintype I] in
theorem ec76064_2162_1_2812 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1892) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1892) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1892) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_294 d) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2786 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2818 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2774 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2820 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_275 ec76064_2162_1_18) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2782 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2821 :
    ∀ (K b R M : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1828) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1828) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1828) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1828) ec76064_2162_1_275 (ec76064_2162_1_1681 K b R M)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_2162_1_275 d) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2787 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2826 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1924 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2784 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2829 :
    ∀ (K b R M : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M) ec76064_2162_1_126 (ec76064_2162_1_1528 K b R M) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2778 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2830 :
    ∀ (K b R M : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1892) ec76064_2162_1_294 (ec76064_2162_1_1736 K b R M)) ec76064_2162_1_150 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_2162_1_294 (nat_lit 1)) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2783 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2831 :
    ∀ (K b R M : Real), Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_819) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_2769 K b R M)) :=
  fun (K b R M : Real) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802)) ↦ ec76064_2162_1_2798 K b R M h

omit [Fintype I] in
theorem ec76064_2162_1_2832 :
    ∀ (M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_2162_1_490 M) ec76064_2162_1_218 → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec76064_2162_1_490 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) ec76064_2162_1_150) :=
  fun (M : Real) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.le (ec76064_2162_1_490 M) ec76064_2162_1_218) ↦ ec76064_2162_1_611 M ec76064_2162_1_150 (ec76064_2162_1_2759 M hM) h

omit [Fintype I] in
theorem ec76064_2162_1_2834 :
    ∀ (K b R M : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.mul (Nat.succ n) k) s :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2770 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2835 :
    ∀ (K b R M : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_2162_1_1907 K b R M) (Nat.add k l) (Bool.or s t) :=
  fun (K b R M : Real) ↦ ec76064_2162_1_2775 K b R M

omit [Fintype I] in
theorem ec76064_2162_1_2837 :
    ∀ (K b R M : Real), Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802) → @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec76064_2162_1_819) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_2769 K b R M)) :=
  fun (K b R M : Real) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802)) ↦ ec76064_2162_1_2798 K b R M h

omit [Fintype I] in
theorem ec76064_2162_1_2838 :
    ∀ (K b R M : Real), Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1430 K b R) (ec76064_2162_1_490 M))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1430 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_490 M))) :=
  fun (K b R M : Real) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802)) ↦ ec76064_2162_1_2799 K b R M h

omit [Fintype I] in
theorem ec76064_2162_1_2839 :
    ∀ (K b R M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802) → @Eq.{1} Real (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec76064_2162_1_1255 K b R) (ec76064_2162_1_795 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_1255 K b R)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec76064_2162_1_795 K))) :=
  fun (K b R M : Real) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (h : Not (ec76064_2162_1_103 (ec76064_2162_1_1501 K b R M) ec76064_2162_1_802)) ↦ ec76064_2162_1_2800 K b R M hM h

omit [Fintype I] in
theorem ec76064_2162_1_2840 :
    ∀ (M : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M → OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec76064_2162_1_218 (ec76064_2162_1_490 M) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 0) (ec76064_2162_1_490 M)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.amount Bool.true (nat_lit 1) M) :=
  fun (M : Real) (hM : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) M) (h : OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.lt ec76064_2162_1_218 (ec76064_2162_1_490 M)) ↦ ec76064_2162_1_611 M M (ec76064_2162_1_2759 M hM) (ec76064_2162_1_330 (ec76064_2162_1_850 M) (Nat.add ec76064_2162_1_806 ec76064_2162_1_644) (ec76064_2162_1_490 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) M) ec76064_2162_1_483 (Nat.mul (nat_lit 2) ec76064_2162_1_365) (ec76064_2162_1_1492 M) (ec76064_2162_1_1007 M M ec76064_2162_1_365 (nat_lit 2) (ec76064_2162_1_1653 M)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec76064_2162_1_1011 M ec76064_2162_1_806 ec76064_2162_1_644 Bool.false Bool.false (ec76064_2162_1_1884 M) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_2162_1_973 M) ec76064_2162_1_150 M ec76064_2162_1_323 ec76064_2162_1_356 (ec76064_2162_1_1722 M) (ec76064_2162_1_1655 M) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.weaken ec76064_2162_1_150 M (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 16) ec76064_2162_1_212 (ec76064_2162_1_850 M) (Nat.add ec76064_2162_1_684 ec76064_2162_1_806) ec76064_2162_1_150 M ec76064_2162_1_315 ec76064_2162_1_365 (ec76064_2162_1_1721 M) (ec76064_2162_1_1653 M) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_2162_1_1011 M ec76064_2162_1_684 ec76064_2162_1_806 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_2162_1_973 M) ec76064_2162_1_218 (ec76064_2162_1_490 M) ec76064_2162_1_399 ec76064_2162_1_483 (ec76064_2162_1_1007 M ec76064_2162_1_150 ec76064_2162_1_323 (nat_lit 2) (ec76064_2162_1_1722 M)) (ec76064_2162_1_1492 M) h) (ec76064_2162_1_1884 M)))))))

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_163 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_169 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_155

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_182 :
    Nat :=
  ec76064_4235_1_163 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_184 :
    Nat :=
  ec76064_4235_1_169 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_188 :
    Nat :=
  ec76064_4235_1_169 ec76064_4235_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_190 :
    Nat :=
  ec76064_4235_1_163 ec76064_4235_1_16

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_191 :
    Nat :=
  Nat.mul (nat_lit 2) ec76064_4235_1_182

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_200 :
    Nat :=
  ec76064_4235_1_163 ec76064_4235_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_203 :
    Nat :=
  ec76064_4235_1_169 ec76064_4235_1_56

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_206 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_199

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_207 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_199

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_209 :
    Nat :=
  ec76064_4235_1_169 ec76064_4235_1_84

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_213 :
    Nat :=
  ec76064_4235_1_163 ec76064_4235_1_84

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_214 :
    Nat :=
  ec76064_4235_1_206 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_216 :
    Nat :=
  ec76064_4235_1_207 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_217 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_218 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_22

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_219 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_4235_1_214

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_221 :
    Nat :=
  ec76064_4235_1_169 ec76064_4235_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_224 :
    Nat :=
  ec76064_4235_1_163 ec76064_4235_1_102

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_232 :
    Nat :=
  ec76064_4235_1_169 ec76064_4235_1_112

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_233 :
    Nat :=
  ec76064_4235_1_163 ec76064_4235_1_112

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_234 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_237 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_49

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_240 :
    Nat :=
  ec76064_4235_1_7 ec76064_4235_1_219

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_242 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_245 :
    Nat :=
  ec76064_4235_1_163 ec76064_4235_1_124

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_247 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_89

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_248 :
    Nat :=
  ec76064_4235_1_169 ec76064_4235_1_124

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_254 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_96

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_259 :
    Nat :=
  ec76064_4235_1_163 ec76064_4235_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_260 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_96

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_262 :
    Nat :=
  ec76064_4235_1_169 ec76064_4235_1_135

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_268 :
    Nat :=
  ec76064_4235_1_163 ec76064_4235_1_142

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_271 :
    Nat :=
  ec76064_4235_1_169 ec76064_4235_1_142

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_273 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_275 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_4235_1_260

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_276 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_115

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_278 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_126

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_285 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_4235_1_273

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_286 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_126

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_291 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_132

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_293 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_132

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_294 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_4235_1_278

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_303 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_143

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_306 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_143

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_312 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_156

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_314 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_156

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_318 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_4235_1_306

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_320 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_173

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_321 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_173

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_324 :
    Nat :=
  ec76064_4235_1_207 ec76064_4235_1_187

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_325 :
    Nat :=
  Nat.add ec76064_4235_1_213 ec76064_4235_1_184

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_326 :
    Nat :=
  Nat.add ec76064_4235_1_191 ec76064_4235_1_203

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_327 :
    Nat :=
  ec76064_4235_1_206 ec76064_4235_1_187

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_328 :
    Nat :=
  Nat.add ec76064_4235_1_190 ec76064_4235_1_200

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_337 :
    Nat :=
  Nat.add ec76064_4235_1_259 ec76064_4235_1_188

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_338 :
    Nat :=
  Nat.add ec76064_4235_1_184 ec76064_4235_1_271

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_339 :
    Nat :=
  Nat.add ec76064_4235_1_218 ec76064_4235_1_234

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_340 :
    Nat :=
  Nat.add ec76064_4235_1_224 ec76064_4235_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_343 :
    Nat :=
  Nat.add ec76064_4235_1_245 ec76064_4235_1_209

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_350 :
    Nat :=
  ec76064_4235_1_27 ec76064_4235_1_339

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_353 :
    Nat :=
  Nat.add ec76064_4235_1_216 ec76064_4235_1_276

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_354 :
    Nat :=
  Nat.add ec76064_4235_1_268 ec76064_4235_1_221

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_355 :
    Nat :=
  ec76064_4235_1_7 ec76064_4235_1_353

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_358 :
    Nat :=
  Nat.add ec76064_4235_1_248 ec76064_4235_1_262

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_360 :
    Nat :=
  Nat.add ec76064_4235_1_293 ec76064_4235_1_217

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_363 :
    Nat :=
  Nat.add ec76064_4235_1_273 ec76064_4235_1_254

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_366 :
    Nat :=
  ec76064_4235_1_27 ec76064_4235_1_360

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_371 :
    Nat :=
  ec76064_4235_1_18 ec76064_4235_1_363

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_373 :
    Nat :=
  Nat.add ec76064_4235_1_275 ec76064_4235_1_286

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_374 :
    Nat :=
  Nat.add ec76064_4235_1_237 ec76064_4235_1_312

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_382 :
    Nat :=
  ec76064_4235_1_27 ec76064_4235_1_374

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_383 :
    Nat :=
  Nat.add ec76064_4235_1_285 ec76064_4235_1_294

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_387 :
    Nat :=
  Nat.add ec76064_4235_1_242 ec76064_4235_1_327

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_388 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec76064_4235_1_383

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_390 :
    Nat :=
  Nat.add ec76064_4235_1_303 ec76064_4235_1_291

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_393 :
    Nat :=
  ec76064_4235_1_18 ec76064_4235_1_387

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_398 :
    Nat :=
  ec76064_4235_1_27 ec76064_4235_1_390

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_401 :
    Nat :=
  Nat.add ec76064_4235_1_324 ec76064_4235_1_303

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_402 :
    Nat :=
  Nat.add ec76064_4235_1_318 ec76064_4235_1_321

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_403 :
    Nat :=
  Nat.add ec76064_4235_1_314 ec76064_4235_1_320

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_406 :
    Nat :=
  ec76064_4235_1_18 ec76064_4235_1_401

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_407 :
    Nat :=
  ec76064_4235_1_27 ec76064_4235_1_402

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_408 :
    Nat :=
  ec76064_4235_1_27 ec76064_4235_1_403

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_410 :
    Nat :=
  Nat.add ec76064_4235_1_328 ec76064_4235_1_326

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_413 :
    Nat :=
  Nat.add ec76064_4235_1_240 ec76064_4235_1_355

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_414 :
    Nat :=
  Nat.add ec76064_4235_1_233 ec76064_4235_1_358

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_419 :
    Nat :=
  Nat.add ec76064_4235_1_373 ec76064_4235_1_247

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_420 :
    Nat :=
  ec76064_4235_1_18 ec76064_4235_1_419

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_422 :
    Nat :=
  Nat.add ec76064_4235_1_325 ec76064_4235_1_354

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_424 :
    Nat :=
  Nat.add ec76064_4235_1_338 ec76064_4235_1_337

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_435 :
    Nat :=
  Nat.add ec76064_4235_1_414 ec76064_4235_1_343

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_438 :
    Nat :=
  Nat.add ec76064_4235_1_350 ec76064_4235_1_413

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_439 :
    Nat :=
  Nat.add ec76064_4235_1_382 ec76064_4235_1_398

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_444 :
    Nat :=
  Nat.add ec76064_4235_1_388 ec76064_4235_1_406

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_446 :
    Nat :=
  Nat.add ec76064_4235_1_407 ec76064_4235_1_393

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_449 :
    Nat :=
  Nat.add ec76064_4235_1_420 ec76064_4235_1_371

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_455 :
    Nat :=
  Nat.add ec76064_4235_1_340 ec76064_4235_1_435

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_458 :
    Nat :=
  Nat.add ec76064_4235_1_422 ec76064_4235_1_424

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_462 :
    Nat :=
  Nat.add ec76064_4235_1_366 ec76064_4235_1_439

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_470 :
    Nat :=
  Nat.add ec76064_4235_1_408 ec76064_4235_1_446

omit [Fintype I] in
theorem ec76064_4235_1_471 :
    ∀ (L : Nat) (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_155 d) :=
  fun (L : Nat) (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_472 :
    ∀ (L : Nat) (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_155 d) :=
  fun (L : Nat) (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_473 :
    ∀ (L : Nat) (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) d t :=
  fun (L : Nat) (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_475 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) :=
  fun (L : Nat) (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_476 :
    ∀ (L : Nat) (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_474 L B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_474 L B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_4235_1_474 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_477 :
    ∀ (L : Nat) (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_474 L B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_474 L B K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_4235_1_474 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_478 :
    ∀ (L : Nat) (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_474 L B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_474 L B K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_4235_1_474 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_479 :
    ∀ (L : Nat) (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) (B K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_4235_1_474 L B K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_494 :
    Nat :=
  Nat.add ec76064_4235_1_410 ec76064_4235_1_455

omit [Fintype I] in
theorem ec76064_4235_1_496 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_199 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K)

omit [Fintype I] in
theorem ec76064_4235_1_497 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) d t :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K)

omit [Fintype I] in
theorem ec76064_4235_1_499 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_199 (ec76064_4235_1_495 K) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K)

omit [Fintype I] in
theorem ec76064_4235_1_500 :
    ∀ (K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 89584) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 89584) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 89584) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_199 d) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K)

omit [Fintype I] in
theorem ec76064_4235_1_501 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add k l) Bool.false :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec76064_4235_1_498 K)

omit [Fintype I] in
theorem ec76064_4235_1_502 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add k l) Bool.true :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_4235_1_498 K)

omit [Fintype I] in
theorem ec76064_4235_1_503 :
    ∀ (K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add k l) (Bool.or s t) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_4235_1_498 K)

omit [Fintype I] in
theorem ec76064_4235_1_504 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add k l) Bool.false :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_4235_1_498 K)

omit [Fintype I] in
theorem ec76064_4235_1_505 :
    ∀ (K : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.mul (Nat.succ n) k) s :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_4235_1_498 K)

omit [Fintype I] in
theorem ec76064_4235_1_506 :
    ∀ (K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add k l) Bool.false :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_4235_1_498 K)

omit [Fintype I] in
theorem ec76064_4235_1_507 :
    ∀ (K x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (K : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_4235_1_498 K)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_509 :
    Nat :=
  Nat.add ec76064_4235_1_449 ec76064_4235_1_444

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_521 :
    Nat :=
  Nat.add ec76064_4235_1_438 ec76064_4235_1_462

omit [Fintype I] in
@[reducible] noncomputable def ec76064_4235_1_525 :
    Nat :=
  Nat.add ec76064_4235_1_470 ec76064_4235_1_509

omit [Fintype I] in
theorem ec76064_4235_1_526 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_142 (ec76064_4235_1_459 L B K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_473 L B K ec76064_4235_1_142 (ec76064_4235_1_74 K) (ec76064_4235_1_459 L B K) (ec76064_4235_1_475 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_528 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_187 (ec76064_4235_1_481 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_187 ec76064_4235_1_175 (ec76064_4235_1_481 K) (ec76064_4235_1_499 K)

omit [Fintype I] in
theorem ec76064_4235_1_531 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_135 (ec76064_4235_1_447 L B K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_473 L B K ec76064_4235_1_135 (ec76064_4235_1_265 K) (ec76064_4235_1_447 L B K) (ec76064_4235_1_526 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_533 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_173 (ec76064_4235_1_463 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_173 (ec76064_4235_1_168 K) (ec76064_4235_1_463 K) (ec76064_4235_1_528 K)

omit [Fintype I] in
theorem ec76064_4235_1_534 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_124 (ec76064_4235_1_436 L B K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_473 L B K ec76064_4235_1_124 (ec76064_4235_1_69 L) (ec76064_4235_1_436 L B K) (ec76064_4235_1_531 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_538 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_112 (ec76064_4235_1_416 B K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_473 L B K ec76064_4235_1_112 (ec76064_4235_1_319 L K) (ec76064_4235_1_416 B K) (ec76064_4235_1_534 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_539 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_156 (ec76064_4235_1_451 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_156 (ec76064_4235_1_189 K) (ec76064_4235_1_451 K) (ec76064_4235_1_533 K)

omit [Fintype I] in
theorem ec76064_4235_1_543 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_102 (ec76064_4235_1_370 B K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_473 L B K ec76064_4235_1_102 (ec76064_4235_1_150 K) (ec76064_4235_1_370 B K) (ec76064_4235_1_538 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_546 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K)) (ec76064_4235_1_11 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_199 ec76064_4235_1_143) :=
  fun (K : Real) ↦ ec76064_4235_1_500 K ec76064_4235_1_143 (ec76064_4235_1_11 K) (ec76064_4235_1_445 K) (ec76064_4235_1_539 K)

omit [Fintype I] in
theorem ec76064_4235_1_547 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_143 (ec76064_4235_1_445 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_143 (ec76064_4235_1_11 K) (ec76064_4235_1_445 K) (ec76064_4235_1_539 K)

omit [Fintype I] in
theorem ec76064_4235_1_548 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_84 (ec76064_4235_1_347 K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_473 L B K ec76064_4235_1_84 (ec76064_4235_1_3 B) (ec76064_4235_1_347 K) (ec76064_4235_1_543 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_551 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_56 (ec76064_4235_1_266 K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_473 L B K ec76064_4235_1_56 (ec76064_4235_1_165 K) (ec76064_4235_1_266 K) (ec76064_4235_1_548 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_552 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_132 (ec76064_4235_1_433 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_132 (ec76064_4235_1_74 K) (ec76064_4235_1_433 K) (ec76064_4235_1_547 K)

omit [Fintype I] in
theorem ec76064_4235_1_553 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_16 (ec76064_4235_1_94 K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_473 L B K ec76064_4235_1_16 (ec76064_4235_1_185 K) (ec76064_4235_1_94 K) (ec76064_4235_1_551 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_556 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_126 (ec76064_4235_1_427 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_126 ec76064_4235_1_35 (ec76064_4235_1_427 K) (ec76064_4235_1_552 K)

omit [Fintype I] in
theorem ec76064_4235_1_557 :
    ∀ (L : Nat) (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)) (ec76064_4235_1_11 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_155 (nat_lit 1)) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_471 L B K (nat_lit 1) (ec76064_4235_1_11 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec76064_4235_1_553 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_562 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_4235_1_180) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_199 ec76064_4235_1_115) :=
  fun (K : Real) ↦ ec76064_4235_1_496 K ec76064_4235_1_115 ec76064_4235_1_180 (ec76064_4235_1_417 K) (ec76064_4235_1_556 K)

omit [Fintype I] in
theorem ec76064_4235_1_563 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_115 (ec76064_4235_1_417 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_115 ec76064_4235_1_180 (ec76064_4235_1_417 K) (ec76064_4235_1_556 K)

omit [Fintype I] in
theorem ec76064_4235_1_567 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_96 (ec76064_4235_1_399 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_96 ec76064_4235_1_36 (ec76064_4235_1_399 K) (ec76064_4235_1_563 K)

omit [Fintype I] in
theorem ec76064_4235_1_569 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_89 (ec76064_4235_1_378 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_89 ec76064_4235_1_39 (ec76064_4235_1_378 K) (ec76064_4235_1_567 K)

omit [Fintype I] in
theorem ec76064_4235_1_571 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_49 (ec76064_4235_1_256 K) :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_49 (ec76064_4235_1_264 K) (ec76064_4235_1_256 K) (ec76064_4235_1_569 K)

omit [Fintype I] in
theorem ec76064_4235_1_573 :
    ∀ (K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 89584) ec76064_4235_1_199 (ec76064_4235_1_495 K) ec76064_4235_1_22 ec76064_4235_1_111 :=
  fun (K : Real) ↦ ec76064_4235_1_497 K ec76064_4235_1_22 (ec76064_4235_1_150 K) ec76064_4235_1_111 (ec76064_4235_1_571 K)

omit [Fintype I] in
theorem ec76064_4235_1_574 :
    ∀ (K : Real), @Eq.{1} Real (ec76064_4235_1_150 K) (ec76064_4235_1_74 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_293 ec76064_4235_1_217) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_504 K (ec76064_4235_1_74 K) (ec76064_4235_1_150 K) ec76064_4235_1_293 ec76064_4235_1_217 (ec76064_4235_1_496 K ec76064_4235_1_132 (ec76064_4235_1_74 K) (ec76064_4235_1_433 K) (ec76064_4235_1_547 K)) (ec76064_4235_1_500 K ec76064_4235_1_22 (ec76064_4235_1_150 K) ec76064_4235_1_111 (ec76064_4235_1_571 K))

omit [Fintype I] in
theorem ec76064_4235_1_577 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_293 ec76064_4235_1_217) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_574 K (ec76064_4235_1_349 K)

omit [Fintype I] in
theorem ec76064_4235_1_578 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.mul (Nat.succ (nat_lit 6)) ec76064_4235_1_383) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_505 K ec76064_4235_1_383 Bool.false (nat_lit 6) (ec76064_4235_1_506 K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_4235_1_180) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_4235_1_35) ec76064_4235_1_285 ec76064_4235_1_294 (ec76064_4235_1_507 K ec76064_4235_1_180 ec76064_4235_1_273 (nat_lit 594) (ec76064_4235_1_562 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_4235_1_498 K) ec76064_4235_1_35 ec76064_4235_1_278 (nat_lit 256) (ec76064_4235_1_500 K ec76064_4235_1_126 ec76064_4235_1_35 (ec76064_4235_1_427 K) (ec76064_4235_1_552 K))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.true (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)

omit [Fintype I] in
theorem ec76064_4235_1_579 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_498 K) ec76064_4235_1_39 ec76064_4235_1_247 → @Eq.{1} Real ec76064_4235_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_4235_1_73 ec76064_4235_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_373 ec76064_4235_1_247) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_504 K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_4235_1_73 ec76064_4235_1_35) ec76064_4235_1_39 ec76064_4235_1_373 ec76064_4235_1_247 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec76064_4235_1_498 K) ec76064_4235_1_73 ec76064_4235_1_35 ec76064_4235_1_275 ec76064_4235_1_286 (ec76064_4235_1_507 K ec76064_4235_1_36 ec76064_4235_1_260 (nat_lit 1) (ec76064_4235_1_496 K ec76064_4235_1_96 ec76064_4235_1_36 (ec76064_4235_1_399 K) (ec76064_4235_1_563 K))) (ec76064_4235_1_496 K ec76064_4235_1_126 ec76064_4235_1_35 (ec76064_4235_1_427 K) (ec76064_4235_1_552 K)))

omit [Fintype I] in
theorem ec76064_4235_1_581 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.mul (Nat.succ (nat_lit 1791)) ec76064_4235_1_363) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_505 K ec76064_4235_1_363 Bool.false (nat_lit 1791) (ec76064_4235_1_504 K ec76064_4235_1_180 ec76064_4235_1_36 ec76064_4235_1_273 ec76064_4235_1_254 (ec76064_4235_1_562 K) (ec76064_4235_1_500 K ec76064_4235_1_96 ec76064_4235_1_36 (ec76064_4235_1_399 K) (ec76064_4235_1_563 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))

omit [Fintype I] in
theorem ec76064_4235_1_585 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.mul (Nat.succ (nat_lit 255)) ec76064_4235_1_360) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_505 K ec76064_4235_1_360 Bool.false (nat_lit 255) (ec76064_4235_1_577 K)

omit [Fintype I] in
theorem ec76064_4235_1_586 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) ec76064_4235_1_406 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_388 ec76064_4235_1_406) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_503 K ec76064_4235_1_388 ec76064_4235_1_406 Bool.false Bool.false (ec76064_4235_1_578 K)

omit [Fintype I] in
theorem ec76064_4235_1_588 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) ec76064_4235_1_439 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_366 ec76064_4235_1_439) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_503 K ec76064_4235_1_366 ec76064_4235_1_439 Bool.false Bool.false (ec76064_4235_1_585 K)

omit [Fintype I] in
theorem ec76064_4235_1_589 :
    ∀ (L : Nat) (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) (Nat.add ec76064_4235_1_338 ec76064_4235_1_337) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_479 L B K ec76064_4235_1_338 ec76064_4235_1_337 Bool.false Bool.false (ec76064_4235_1_477 L B K (ec76064_4235_1_37 K) (ec76064_4235_1_74 K) ec76064_4235_1_184 ec76064_4235_1_271 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_4235_1_474 L B K) (ec76064_4235_1_11 K) ec76064_4235_1_184 (ec76064_4235_1_557 L B K)) (ec76064_4235_1_471 L B K ec76064_4235_1_142 (ec76064_4235_1_74 K) (ec76064_4235_1_459 L B K) (ec76064_4235_1_475 L B K)) (ec76064_4235_1_30 K)) (ec76064_4235_1_478 L B K (ec76064_4235_1_265 K) (ec76064_4235_1_185 K) ec76064_4235_1_259 ec76064_4235_1_188 (ec76064_4235_1_472 L B K ec76064_4235_1_135 (ec76064_4235_1_265 K) (ec76064_4235_1_447 L B K) (ec76064_4235_1_526 L B K)) (ec76064_4235_1_471 L B K ec76064_4235_1_16 (ec76064_4235_1_185 K) (ec76064_4235_1_94 K) (ec76064_4235_1_551 L B K)) (ec76064_4235_1_431 K))

omit [Fintype I] in
theorem ec76064_4235_1_591 :
    ∀ (K : Real), @Eq.{1} Real ec76064_4235_1_180 ec76064_4235_1_68 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_216 ec76064_4235_1_276) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_504 K ec76064_4235_1_68 ec76064_4235_1_180 ec76064_4235_1_216 ec76064_4235_1_276 (ec76064_4235_1_496 K (nat_lit 1) ec76064_4235_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 89584)) (ec76064_4235_1_573 K)) (ec76064_4235_1_500 K ec76064_4235_1_115 ec76064_4235_1_180 (ec76064_4235_1_417 K) (ec76064_4235_1_556 K))

omit [Fintype I] in
theorem ec76064_4235_1_593 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_216 ec76064_4235_1_276) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_591 K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_4235_1_180 ec76064_4235_1_68 Bool.false (nat_lit 1) (nat_lit 0) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.logTwo)

omit [Fintype I] in
theorem ec76064_4235_1_595 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.mul (Nat.succ (nat_lit 5949)) ec76064_4235_1_353) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_505 K ec76064_4235_1_353 Bool.false (nat_lit 5949) (ec76064_4235_1_593 K)

omit [Fintype I] in
theorem ec76064_4235_1_598 :
    ∀ (K : Real), @LT.lt.{0} Real Real.instLT (ec76064_4235_1_150 K) (ec76064_4235_1_264 K) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_218 ec76064_4235_1_234) Bool.true :=
  fun (K : Real) ↦ ec76064_4235_1_502 K (ec76064_4235_1_150 K) (ec76064_4235_1_264 K) ec76064_4235_1_218 ec76064_4235_1_234 (ec76064_4235_1_496 K ec76064_4235_1_22 (ec76064_4235_1_150 K) ec76064_4235_1_111 (ec76064_4235_1_571 K)) (ec76064_4235_1_500 K ec76064_4235_1_49 (ec76064_4235_1_264 K) (ec76064_4235_1_256 K) (ec76064_4235_1_569 K))

omit [Fintype I] in
theorem ec76064_4235_1_603 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_407 ec76064_4235_1_393) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_503 K ec76064_4235_1_407 ec76064_4235_1_393 Bool.false Bool.false (ec76064_4235_1_505 K ec76064_4235_1_402 Bool.false (nat_lit 255) (ec76064_4235_1_504 K (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec76064_4235_1_11 K)) (ec76064_4235_1_168 K) ec76064_4235_1_318 ec76064_4235_1_321 (ec76064_4235_1_507 K (ec76064_4235_1_11 K) ec76064_4235_1_306 (nat_lit 8) (ec76064_4235_1_496 K ec76064_4235_1_143 (ec76064_4235_1_11 K) (ec76064_4235_1_445 K) (ec76064_4235_1_539 K))) (ec76064_4235_1_500 K ec76064_4235_1_173 (ec76064_4235_1_168 K) (ec76064_4235_1_463 K) (ec76064_4235_1_528 K)) (ec76064_4235_1_4 K ec76064_4235_1_55 (@Eq.refl.{1} Bool Bool.true)).2.2.1)) (ec76064_4235_1_505 K ec76064_4235_1_387 Bool.false (nat_lit 1791) (ec76064_4235_1_504 K ec76064_4235_1_39 ec76064_4235_1_175 ec76064_4235_1_242 ec76064_4235_1_327 (ec76064_4235_1_496 K ec76064_4235_1_89 ec76064_4235_1_39 (ec76064_4235_1_378 K) (ec76064_4235_1_567 K)) (ec76064_4235_1_500 K ec76064_4235_1_187 ec76064_4235_1_175 (ec76064_4235_1_481 K) (ec76064_4235_1_499 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.true ec76064_4235_1_149 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec76064_4235_1_605 :
    ∀ (K : Real), @Eq.{1} Real ec76064_4235_1_39 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_4235_1_73 ec76064_4235_1_35) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_373 ec76064_4235_1_247) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_579 K (ec76064_4235_1_500 K ec76064_4235_1_89 ec76064_4235_1_39 (ec76064_4235_1_378 K) (ec76064_4235_1_567 K))

omit [Fintype I] in
theorem ec76064_4235_1_606 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_373 ec76064_4235_1_247) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_605 K (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.true (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true))

omit [Fintype I] in
theorem ec76064_4235_1_607 :
    ∀ (L : Nat) (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) (Nat.add ec76064_4235_1_328 ec76064_4235_1_326) (Bool.or Bool.false Bool.false) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_479 L B K ec76064_4235_1_328 ec76064_4235_1_326 Bool.false Bool.false (ec76064_4235_1_478 L B K (ec76064_4235_1_185 K) (ec76064_4235_1_178 K) ec76064_4235_1_190 ec76064_4235_1_200 (ec76064_4235_1_472 L B K ec76064_4235_1_16 (ec76064_4235_1_185 K) (ec76064_4235_1_94 K) (ec76064_4235_1_551 L B K)) (ec76064_4235_1_472 L B K ec76064_4235_1_56 (ec76064_4235_1_165 K) (ec76064_4235_1_266 K) (ec76064_4235_1_548 L B K)) (ec76064_4235_1_170 K)) (ec76064_4235_1_477 L B K (ec76064_4235_1_54 K) (ec76064_4235_1_165 K) ec76064_4235_1_191 ec76064_4235_1_203 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_4235_1_474 L B K) (ec76064_4235_1_11 K) ec76064_4235_1_182 (nat_lit 2) (ec76064_4235_1_472 L B K (nat_lit 1) (ec76064_4235_1_11 K) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 40)) (ec76064_4235_1_553 L B K))) (ec76064_4235_1_471 L B K ec76064_4235_1_56 (ec76064_4235_1_165 K) (ec76064_4235_1_266 K) (ec76064_4235_1_548 L B K)) (ec76064_4235_1_122 K))

omit [Fintype I] in
theorem ec76064_4235_1_608 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.mul (Nat.succ (nat_lit 1791)) ec76064_4235_1_419) Bool.false :=
  fun (K : Real) ↦ ec76064_4235_1_505 K ec76064_4235_1_419 Bool.false (nat_lit 1791) (ec76064_4235_1_606 K)

omit [Fintype I] in
theorem ec76064_4235_1_609 :
    ∀ (L : Nat) (B K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) ec76064_4235_1_455 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) (Nat.add ec76064_4235_1_410 ec76064_4235_1_455) (Bool.or Bool.false Bool.true) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_479 L B K ec76064_4235_1_410 ec76064_4235_1_455 Bool.false Bool.true (ec76064_4235_1_607 L B K)

omit [Fintype I] in
theorem ec76064_4235_1_611 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) ec76064_4235_1_371 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_420 ec76064_4235_1_371) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_503 K ec76064_4235_1_420 ec76064_4235_1_371 Bool.false Bool.false (ec76064_4235_1_608 K)

omit [Fintype I] in
theorem ec76064_4235_1_613 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_382 ec76064_4235_1_398) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_503 K ec76064_4235_1_382 ec76064_4235_1_398 Bool.false Bool.false (ec76064_4235_1_505 K ec76064_4235_1_374 Bool.false (nat_lit 255) (ec76064_4235_1_501 K (ec76064_4235_1_264 K) (ec76064_4235_1_189 K) ec76064_4235_1_237 ec76064_4235_1_312 (ec76064_4235_1_496 K ec76064_4235_1_49 (ec76064_4235_1_264 K) (ec76064_4235_1_256 K) (ec76064_4235_1_569 K)) (ec76064_4235_1_500 K ec76064_4235_1_156 (ec76064_4235_1_189 K) (ec76064_4235_1_451 K) (ec76064_4235_1_533 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec76064_4235_1_251 K) (ec76064_4235_1_176 K) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear (ec76064_4235_1_251 K) (ec76064_4235_1_176 K) Bool.false (nat_lit 1) (nat_lit 0) (ec76064_4235_1_80 (ec76064_4235_1_176 K) Bool.false (nat_lit 1) (nat_lit 1) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.one))))) (ec76064_4235_1_505 K ec76064_4235_1_390 Bool.false (nat_lit 255) (ec76064_4235_1_504 K (ec76064_4235_1_37 K) (ec76064_4235_1_74 K) ec76064_4235_1_303 ec76064_4235_1_291 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec76064_4235_1_498 K) (ec76064_4235_1_11 K) ec76064_4235_1_303 (ec76064_4235_1_546 K)) (ec76064_4235_1_500 K ec76064_4235_1_132 (ec76064_4235_1_74 K) (ec76064_4235_1_433 K) (ec76064_4235_1_547 K)) (ec76064_4235_1_30 K)))

omit [Fintype I] in
theorem ec76064_4235_1_616 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_408 ec76064_4235_1_446) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_503 K ec76064_4235_1_408 ec76064_4235_1_446 Bool.false Bool.false (ec76064_4235_1_505 K ec76064_4235_1_403 Bool.false (nat_lit 255) (ec76064_4235_1_501 K (ec76064_4235_1_189 K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec76064_4235_1_168 K)) ec76064_4235_1_314 ec76064_4235_1_320 (ec76064_4235_1_496 K ec76064_4235_1_156 (ec76064_4235_1_189 K) (ec76064_4235_1_451 K) (ec76064_4235_1_533 K)) (ec76064_4235_1_496 K ec76064_4235_1_173 (ec76064_4235_1_168 K) (ec76064_4235_1_463 K) (ec76064_4235_1_528 K)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.inv_rules Bool.true (ec76064_4235_1_144 K)).1)) (ec76064_4235_1_603 K)

omit [Fintype I] in
theorem ec76064_4235_1_617 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_240 ec76064_4235_1_355) (Bool.or Bool.true Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_503 K ec76064_4235_1_240 ec76064_4235_1_355 Bool.true Bool.false (ec76064_4235_1_505 K ec76064_4235_1_219 Bool.true (nat_lit 5949) (ec76064_4235_1_502 K OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_4235_1_68 (nat_lit 0) ec76064_4235_1_214 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec76064_4235_1_498 K)) (ec76064_4235_1_500 K (nat_lit 1) ec76064_4235_1_68 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 89584)) (ec76064_4235_1_573 K)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec76064_4235_1_595 K)

omit [Fintype I] in
theorem ec76064_4235_1_618 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) ec76064_4235_1_509 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_470 ec76064_4235_1_509) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_503 K ec76064_4235_1_470 ec76064_4235_1_509 Bool.false Bool.false (ec76064_4235_1_616 K)

omit [Fintype I] in
theorem ec76064_4235_1_622 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_420 ec76064_4235_1_371) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_611 K (ec76064_4235_1_581 K)

omit [Fintype I] in
theorem ec76064_4235_1_624 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) ec76064_4235_1_444 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_449 ec76064_4235_1_444) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_503 K ec76064_4235_1_449 ec76064_4235_1_444 Bool.false Bool.false (ec76064_4235_1_622 K)

omit [Fintype I] in
theorem ec76064_4235_1_626 :
    ∀ (K : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_498 K) (Nat.add ec76064_4235_1_366 ec76064_4235_1_439) (Bool.or Bool.false Bool.false) :=
  fun (K : Real) ↦ ec76064_4235_1_588 K (ec76064_4235_1_613 K)

omit [Fintype I] in
theorem ec76064_4235_1_698 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_112 (ec76064_4235_1_416 B K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_538 L B K

omit [Fintype I] in
theorem ec76064_4235_1_699 :
    ∀ (L : Nat) (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_4235_1_155 d) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_472 L B K

omit [Fintype I] in
theorem ec76064_4235_1_701 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_135 (ec76064_4235_1_447 L B K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_531 L B K

omit [Fintype I] in
theorem ec76064_4235_1_703 :
    ∀ (L : Nat) (B K : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 40) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 40) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 40) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_4235_1_155 d) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_471 L B K

omit [Fintype I] in
theorem ec76064_4235_1_704 :
    ∀ (L : Nat) (B K : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) (Nat.add k l) (Bool.or s t) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_479 L B K

omit [Fintype I] in
theorem ec76064_4235_1_705 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_124 (ec76064_4235_1_436 L B K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_534 L B K

omit [Fintype I] in
theorem ec76064_4235_1_706 :
    ∀ (L : Nat) (B K : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 40) ec76064_4235_1_155 (ec76064_4235_1_466 L B K) ec76064_4235_1_102 (ec76064_4235_1_370 B K) :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_543 L B K

omit [Fintype I] in
theorem ec76064_4235_1_707 :
    ∀ (L : Nat) (B K x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_474 L B K) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_4235_1_474 L B K) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_4235_1_474 L B K) (Nat.add k l) Bool.false :=
  fun (L : Nat) (B K : Real) ↦ ec76064_4235_1_476 L B K

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Obstruction_TransportParameters
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable (P : ProbeParameters)

@[reducible] noncomputable def ec74239_1292_1_76 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_63

@[reducible] noncomputable def ec74239_1292_1_85 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 39614078674587999085190971392) ec74239_1292_1_76

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


