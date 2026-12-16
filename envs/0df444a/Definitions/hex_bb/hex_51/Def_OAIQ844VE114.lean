-- Prove2me | Definitions.hex_bb.hex_51.Def_OAIQ844VE114
-- name    : OAIQ844VE114
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T17:29:17.412676+00:00
-- url     : https://prove2.me/theorems/bb51ed25-2ee8-5a65-b36e-7586498f81f3
-- title:
--   Definitions bundle OAIQ844VE114 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 275 declarations of OpenAI's Lean: 120 definitions and 155 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_107`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_116`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_118`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_132`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_150`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_159`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_173`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_182`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_184`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_186`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_195`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_197`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_202`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_206`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_207`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_210`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_216`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_217`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_223`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_230`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_232`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_249`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_259`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_276`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_281`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_283`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_285`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_286`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_291`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_300`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_304`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_312`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_314`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_320`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_324`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_346`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_350`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_357`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_358`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec76064_1803_1_362` and 80 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_DerivativeIdealFiltration`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/DerivativeIdealFiltration.lean), [`EffectiveVojta_Jacobian_WittLengthThreshold`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/WittLengthThreshold.lean), [`EffectiveVojta_Obstruction_TransportParameters`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Obstruction/TransportParameters.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE085`, `OAIQ844VE086`, `OAIQ844VE088`, `OAIQ844VE089` and `OAIQ844VE092` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE127`, `OAIQ844VE128`, `OAIQ844VE130`, `OAIQ844VE132`, `OAIQ844VE133`, `OAIQ844VE136` and `OAIQ844VE138`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Ring.Basic
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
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
import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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
import Mathlib.NumberTheory.ClassNumber.AdmissibleAbs
import Mathlib.NumberTheory.ClassNumber.Finite
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.NumberTheory.NumberField.InfinitePlace.Ramification
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.FilterProduct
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
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Expand
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.RamificationInertia.Inertia
import Mathlib.RingTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.RingTheory.WittVector.Identities
import Mathlib.RingTheory.WittVector.Teichmuller
import Mathlib.RingTheory.WittVector.Truncated
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_52.hex_cb.Def_OAIQ844VE085
import Definitions.hex_0e.hex_4b.Def_OAIQ844VE086
import Definitions.hex_a4.hex_b6.Def_OAIQ844VE088
import Definitions.hex_1c.hex_24.Def_OAIQ844VE089
import Definitions.hex_f4.hex_cc.Def_OAIQ844VE092

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_WittLengthThreshold
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec76064_1803_1_87 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_83

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_91 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_93 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_83

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_107 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_66

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_116 :
    Nat :=
  ec76064_1803_1_93 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_118 :
    Nat :=
  ec76064_1803_1_87 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_132 :
    Nat :=
  ec76064_1803_1_91 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_150 :
    Nat :=
  ec76064_1803_1_107 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_159 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_117

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_173 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_182 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_184 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_134

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_186 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_153

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_195 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_153

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_197 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_117

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_202 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_114

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_206 :
    Nat :=
  ec76064_1803_1_184 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_207 :
    Nat :=
  ec76064_1803_1_159 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_210 :
    Nat :=
  ec76064_1803_1_182 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_216 :
    Nat :=
  ec76064_1803_1_195 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_217 :
    Nat :=
  ec76064_1803_1_173 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_223 :
    Nat :=
  ec76064_1803_1_91 ec76064_1803_1_29

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_230 :
    Nat :=
  Nat.add (nat_lit 0) ec76064_1803_1_132

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_232 :
    Nat :=
  ec76064_1803_1_197 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_249 :
    Nat :=
  ec76064_1803_1_186 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_259 :
    Nat :=
  ec76064_1803_1_202 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_276 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_150

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_281 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_260

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_283 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_224

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_285 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_260

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_286 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_224

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_291 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_267

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_300 :
    Nat :=
  Nat.mul (nat_lit 1173) ec76064_1803_1_207

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_304 :
    Nat :=
  ec76064_1803_1_283 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_312 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec76064_1803_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_314 :
    Nat :=
  ec76064_1803_1_286 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_320 :
    Nat :=
  ec76064_1803_1_184 ec76064_1803_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_324 :
    Nat :=
  ec76064_1803_1_291 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_346 :
    Nat :=
  ec76064_1803_1_285 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_350 :
    Nat :=
  ec76064_1803_1_186 ec76064_1803_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_357 :
    Nat :=
  ec76064_1803_1_195 ec76064_1803_1_27

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_358 :
    Nat :=
  ec76064_1803_1_202 ec76064_1803_1_15

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_362 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1803_1_217

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_364 :
    Nat :=
  Nat.mul (nat_lit 1173) ec76064_1803_1_210

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_366 :
    Nat :=
  ec76064_1803_1_173 ec76064_1803_1_15

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_368 :
    Nat :=
  ec76064_1803_1_197 ec76064_1803_1_26

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_376 :
    Nat :=
  ec76064_1803_1_281 (nat_lit 1)

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_378 :
    Nat :=
  ec76064_1803_1_182 ec76064_1803_1_19

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_380 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1803_1_216

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_385 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_230

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_396 :
    Nat :=
  Nat.mul (nat_lit 152576) ec76064_1803_1_304

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_400 :
    Nat :=
  ec76064_1803_1_184 ec76064_1803_1_54

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_401 :
    Nat :=
  Nat.mul (nat_lit 20493) ec76064_1803_1_376

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_405 :
    Nat :=
  ec76064_1803_1_281 ec76064_1803_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_406 :
    Nat :=
  ec76064_1803_1_186 ec76064_1803_1_72

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_413 :
    Nat :=
  ec76064_1803_1_197 ec76064_1803_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_420 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_350

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_421 :
    Nat :=
  Nat.mul (nat_lit 594) ec76064_1803_1_366

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_432 :
    Nat :=
  ec76064_1803_1_286 ec76064_1803_1_3

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_433 :
    Nat :=
  Nat.mul (nat_lit 7) ec76064_1803_1_314

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_434 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_358

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_435 :
    Nat :=
  ec76064_1803_1_173 ec76064_1803_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_438 :
    Nat :=
  ec76064_1803_1_285 ec76064_1803_1_28

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_440 :
    Nat :=
  ec76064_1803_1_159 ec76064_1803_1_59

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_441 :
    Nat :=
  ec76064_1803_1_195 ec76064_1803_1_72

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_451 :
    Nat :=
  ec76064_1803_1_202 ec76064_1803_1_55

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_454 :
    Nat :=
  ec76064_1803_1_182 ec76064_1803_1_54

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_456 :
    Nat :=
  Nat.mul (nat_lit 69) ec76064_1803_1_376

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_460 :
    Nat :=
  ec76064_1803_1_283 ec76064_1803_1_3

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_466 :
    Nat :=
  ec76064_1803_1_281 ec76064_1803_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_467 :
    Nat :=
  ec76064_1803_1_283 ec76064_1803_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_469 :
    Nat :=
  Nat.mul (nat_lit 256) ec76064_1803_1_451

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_473 :
    Nat :=
  Nat.mul (nat_lit 512) ec76064_1803_1_400

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_476 :
    Nat :=
  Nat.mul (nat_lit 65536) ec76064_1803_1_440

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_477 :
    Nat :=
  Nat.mul (nat_lit 64) ec76064_1803_1_413

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_478 :
    Nat :=
  ec76064_1803_1_285 ec76064_1803_1_61

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_481 :
    Nat :=
  Nat.mul (nat_lit 8) ec76064_1803_1_454

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_487 :
    Nat :=
  ec76064_1803_1_286 ec76064_1803_1_51

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_503 :
    Nat :=
  Nat.mul (nat_lit 10) ec76064_1803_1_467

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_515 :
    Nat :=
  ec76064_1803_1_281 ec76064_1803_1_131

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_516 :
    Nat :=
  ec76064_1803_1_285 ec76064_1803_1_131

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_518 :
    Nat :=
  ec76064_1803_1_286 ec76064_1803_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_520 :
    Nat :=
  Nat.mul (nat_lit 12800) ec76064_1803_1_478

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_522 :
    Nat :=
  ec76064_1803_1_283 ec76064_1803_1_144

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_531 :
    Nat :=
  Nat.add ec76064_1803_1_276 ec76064_1803_1_223

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_539 :
    Nat :=
  Nat.mul (nat_lit 100) ec76064_1803_1_516

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_541 :
    Nat :=
  Nat.mul (nat_lit 1) ec76064_1803_1_515

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_578 :
    Nat :=
  Nat.add ec76064_1803_1_368 ec76064_1803_1_312

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_598 :
    Nat :=
  Nat.add ec76064_1803_1_357 ec76064_1803_1_406

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_604 :
    Nat :=
  Nat.add ec76064_1803_1_362 ec76064_1803_1_434

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_606 :
    Nat :=
  Nat.add ec76064_1803_1_380 ec76064_1803_1_420

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_624 :
    Nat :=
  Nat.add ec76064_1803_1_300 ec76064_1803_1_477

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_626 :
    Nat :=
  Nat.add ec76064_1803_1_364 ec76064_1803_1_473

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_631 :
    Nat :=
  Nat.add ec76064_1803_1_481 ec76064_1803_1_320

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_632 :
    Nat :=
  Nat.add ec76064_1803_1_396 ec76064_1803_1_432

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_641 :
    Nat :=
  ec76064_1803_1_6 ec76064_1803_1_598

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_644 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 593)) ec76064_1803_1_604

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_653 :
    Nat :=
  Nat.add ec76064_1803_1_421 ec76064_1803_1_469

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_657 :
    Nat :=
  ec76064_1803_1_32 ec76064_1803_1_631

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_659 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_632

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_661 :
    Nat :=
  ec76064_1803_1_22 ec76064_1803_1_624

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_666 :
    Nat :=
  ec76064_1803_1_5 ec76064_1803_1_626

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_672 :
    Nat :=
  Nat.add ec76064_1803_1_503 ec76064_1803_1_433

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_679 :
    Nat :=
  Nat.add ec76064_1803_1_401 ec76064_1803_1_520

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_685 :
    Nat :=
  ec76064_1803_1_6 ec76064_1803_1_653

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_697 :
    Nat :=
  Nat.add ec76064_1803_1_518 ec76064_1803_1_487

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_699 :
    Nat :=
  Nat.add ec76064_1803_1_456 ec76064_1803_1_539

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_706 :
    Nat :=
  ec76064_1803_1_6 ec76064_1803_1_679

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_709 :
    Nat :=
  Nat.add ec76064_1803_1_541 ec76064_1803_1_466

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_719 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 12799)) ec76064_1803_1_699

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_733 :
    Nat :=
  Nat.add ec76064_1803_1_476 ec76064_1803_1_578

omit [Fintype I] in
theorem ec76064_1803_1_738 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713 ec76064_1803_1_66 ec76064_1803_1_713 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713

omit [Fintype I] in
theorem ec76064_1803_1_741 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713

omit [Fintype I] in
theorem ec76064_1803_1_742 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 44) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 44) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 44) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_66 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_745 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 63)) ec76064_1803_1_733

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_778 :
    Nat :=
  Nat.add ec76064_1803_1_460 ec76064_1803_1_697

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_790 :
    Nat :=
  Nat.add ec76064_1803_1_709 ec76064_1803_1_438

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_800 :
    Nat :=
  ec76064_1803_1_8 ec76064_1803_1_778

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_808 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1279999)) ec76064_1803_1_790

omit [Fintype I] in
theorem ec76064_1803_1_814 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B)

omit [Fintype I] in
theorem ec76064_1803_1_816 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_260 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767

omit [Fintype I] in
theorem ec76064_1803_1_819 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_134 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B)

omit [Fintype I] in
theorem ec76064_1803_1_821 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B) ec76064_1803_1_134 (ec76064_1803_1_770 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B)

omit [Fintype I] in
theorem ec76064_1803_1_823 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767 ec76064_1803_1_260 ec76064_1803_1_767 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767

omit [Fintype I] in
theorem ec76064_1803_1_828 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 55968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 55968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 55968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_134 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B)

omit [Fintype I] in
theorem ec76064_1803_1_829 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767

omit [Fintype I] in
theorem ec76064_1803_1_832 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 27090000) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 27090000) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 27090000) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_260 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767

omit [Fintype I] in
theorem ec76064_1803_1_839 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 (ec76064_1803_1_776 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125 (ec76064_1803_1_776 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_125 d) :=
  fun (B : Real) ↦ ec76064_1803_1_248 (ec76064_1803_1_776 B)

omit [Fintype I] in
theorem ec76064_1803_1_841 :
    ∀ (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_831 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_831 y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_831 (Nat.add k l) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_831

omit [Fintype I] in
theorem ec76064_1803_1_843 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_831 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_831 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_831

omit [Fintype I] in
theorem ec76064_1803_1_844 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_817 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_817 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_817 B)

omit [Fintype I] in
theorem ec76064_1803_1_845 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_831 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_831 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_831

omit [Fintype I] in
theorem ec76064_1803_1_846 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 (ec76064_1803_1_776 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125 (ec76064_1803_1_776 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_125 d) :=
  fun (B : Real) ↦ ec76064_1803_1_274 (ec76064_1803_1_776 B)

omit [Fintype I] in
theorem ec76064_1803_1_847 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_831 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_831 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_831

omit [Fintype I] in
theorem ec76064_1803_1_850 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_817 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_817 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_817 B)

omit [Fintype I] in
theorem ec76064_1803_1_853 :
    ∀ (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_831 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_831 l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_831 (Nat.add k l) (Bool.or s t) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_831

omit [Fintype I] in
theorem ec76064_1803_1_854 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_817 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_817 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_817 B)

omit [Fintype I] in
theorem ec76064_1803_1_857 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_849 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_849 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_849 B)

omit [Fintype I] in
theorem ec76064_1803_1_858 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_153 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780

omit [Fintype I] in
theorem ec76064_1803_1_861 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782

omit [Fintype I] in
theorem ec76064_1803_1_862 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780 ec76064_1803_1_153 ec76064_1803_1_780 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780

omit [Fintype I] in
theorem ec76064_1803_1_863 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782

omit [Fintype I] in
theorem ec76064_1803_1_865 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780 d t :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780

omit [Fintype I] in
theorem ec76064_1803_1_866 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 ec76064_1803_1_781 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125 ec76064_1803_1_781) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_125 d) :=
  ec76064_1803_1_274 ec76064_1803_1_781

omit [Fintype I] in
theorem ec76064_1803_1_871 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 503944) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 503944) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 503944) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_114 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782

omit [Fintype I] in
theorem ec76064_1803_1_875 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_849 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_849 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_849 B)

omit [Fintype I] in
theorem ec76064_1803_1_876 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8788) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8788) ec76064_1803_1_125 ec76064_1803_1_781 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8788) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8788) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8788) ec76064_1803_1_125 ec76064_1803_1_781) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_125 d) :=
  ec76064_1803_1_248 ec76064_1803_1_781

omit [Fintype I] in
theorem ec76064_1803_1_877 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782 ec76064_1803_1_114 ec76064_1803_1_782 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782

omit [Fintype I] in
theorem ec76064_1803_1_878 :
    ∀ (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1076) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1076) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1076) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_153 d) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780

omit [Fintype I] in
theorem ec76064_1803_1_882 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_874 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_874 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_874

omit [Fintype I] in
theorem ec76064_1803_1_883 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_864 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_864

omit [Fintype I] in
theorem ec76064_1803_1_884 :
    ∀ (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_874 k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_874 (Nat.mul (Nat.succ n) k) s :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_874

omit [Fintype I] in
theorem ec76064_1803_1_885 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_879 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_879 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_879

omit [Fintype I] in
theorem ec76064_1803_1_889 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_879 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_879 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_879

omit [Fintype I] in
theorem ec76064_1803_1_890 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_864 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_864

omit [Fintype I] in
theorem ec76064_1803_1_892 :
    ∀ (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_874 x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_874 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP ec76064_1803_1_874

omit [Fintype I] in
theorem ec76064_1803_1_907 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 199962525716) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 199962525716) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 199962525716) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_83 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_913 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_914 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_902 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_902 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_902 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_902 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_918 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_902 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_902 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_902 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_922 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_53 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_121 (ec76064_1803_1_860 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_924 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_53 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_157 (ec76064_1803_1_860 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_926 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_921 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_921 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_921 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_921 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_937 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324272384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324272384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324272384) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B) d t :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B)

omit [Fintype I] in
theorem ec76064_1803_1_939 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B) ec76064_1803_1_117 (ec76064_1803_1_900 B) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B)

omit [Fintype I] in
theorem ec76064_1803_1_940 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324272384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324272384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324272384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_117 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B)

omit [Fintype I] in
theorem ec76064_1803_1_941 :
    ∀ (B : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 324272384) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 324272384) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 324272384) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_117 d) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B)

omit [Fintype I] in
theorem ec76064_1803_1_943 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_942 B) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_942 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_942 B)

omit [Fintype I] in
theorem ec76064_1803_1_944 :
    ∀ (B : Real) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_942 B) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_942 B) (Nat.mul (Nat.succ n) k) s :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_942 B)

omit [Fintype I] in
theorem ec76064_1803_1_945 :
    ∀ (B x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_942 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_942 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_942 B)

omit [Fintype I] in
theorem ec76064_1803_1_946 :
    ∀ (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_942 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_942 B) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_942 B) (Nat.add k l) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_942 B)

omit [Fintype I] in
theorem ec76064_1803_1_954 :
    ∀ (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_831 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_1803_1_95) ec76064_1803_1_376 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word ec76064_1803_1_831 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95)) (Nat.mul n ec76064_1803_1_376) :=
  ec76064_1803_1_845 ec76064_1803_1_95 ec76064_1803_1_376

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_960 :
    Nat :=
  Nat.add ec76064_1803_1_659 ec76064_1803_1_800

omit [Fintype I] in
theorem ec76064_1803_1_982 :
    ∀ (B : Real) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_942 B) ec76064_1803_1_95 ec76064_1803_1_232 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_942 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95) (Nat.mul n ec76064_1803_1_232) :=
  fun (B : Real) ↦ ec76064_1803_1_943 B ec76064_1803_1_95 ec76064_1803_1_232

omit [Fintype I] in
@[reducible] noncomputable def ec76064_1803_1_983 :
    Nat :=
  Nat.add ec76064_1803_1_706 ec76064_1803_1_808

omit [Fintype I] in
theorem ec76064_1803_1_1026 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1027 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 399969615912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 399969615912) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1032 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 399969615912) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 399969615912) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 399969615912) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_112 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1033 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1024 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1024 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1024 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1037 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1019 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1039 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1019 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1019 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1042 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1019 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1019 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1019 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1051 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713 ec76064_1803_1_29 ec76064_1803_1_317 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713 ec76064_1803_1_29 ec76064_1803_1_533 ec76064_1803_1_317 ec76064_1803_1_738

omit [Fintype I] in
theorem ec76064_1803_1_1076 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_224 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1078 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1080 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_267 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1082 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_224 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1083 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103160) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) d t :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1084 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_267 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1087 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1077 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1088 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_1079 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1089 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_1079 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1090 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_1079 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1091 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec76064_1803_1_1079 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1095 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767 ec76064_1803_1_131 ec76064_1803_1_668 :=
  ec76064_1803_1_829 ec76064_1803_1_131 ec76064_1803_1_42 ec76064_1803_1_668 ec76064_1803_1_823

omit [Fintype I] in
theorem ec76064_1803_1_1096 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B) ec76064_1803_1_54 (ec76064_1803_1_716 B) :=
  fun (B : Real) ↦ ec76064_1803_1_814 B ec76064_1803_1_54 (ec76064_1803_1_13 B) (ec76064_1803_1_716 B) (ec76064_1803_1_821 B)

omit [Fintype I] in
theorem ec76064_1803_1_1101 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780 ec76064_1803_1_72 ec76064_1803_1_724 :=
  ec76064_1803_1_865 ec76064_1803_1_72 ec76064_1803_1_42 ec76064_1803_1_724 ec76064_1803_1_862

omit [Fintype I] in
theorem ec76064_1803_1_1103 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782 ec76064_1803_1_55 ec76064_1803_1_723 :=
  ec76064_1803_1_863 ec76064_1803_1_55 ec76064_1803_1_43 ec76064_1803_1_723 ec76064_1803_1_877

omit [Fintype I] in
theorem ec76064_1803_1_1105 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_314 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95) (Nat.mul n ec76064_1803_1_314) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1079 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_314

omit [Fintype I] in
theorem ec76064_1803_1_1106 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95) (Nat.mul n ec76064_1803_1_324) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec76064_1803_1_1077 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_324

omit [Fintype I] in
theorem ec76064_1803_1_1110 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) ec76064_1803_1_4 ec76064_1803_1_356 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) ec76064_1803_1_4 (ec76064_1803_1_732 I ec_h0) ec76064_1803_1_356 (ec76064_1803_1_913 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1118 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B) ec76064_1803_1_59 (ec76064_1803_1_708 B) :=
  fun (B : Real) ↦ ec76064_1803_1_937 B ec76064_1803_1_59 (ec76064_1803_1_550 B) (ec76064_1803_1_708 B) (ec76064_1803_1_939 B)

omit [Fintype I] in
theorem ec76064_1803_1_1125 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767 ec76064_1803_1_61 ec76064_1803_1_552 :=
  ec76064_1803_1_829 ec76064_1803_1_61 ec76064_1803_1_43 ec76064_1803_1_552 ec76064_1803_1_1095

omit [Fintype I] in
theorem ec76064_1803_1_1134 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.add k l) Bool.false :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1803_1_1128 I ec_h0 B)

omit [Fintype I] in
theorem ec76064_1803_1_1138 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B) ec76064_1803_1_19 ec76064_1803_1_332 :=
  fun (B : Real) ↦ ec76064_1803_1_814 B ec76064_1803_1_19 (ec76064_1803_1_550 B) ec76064_1803_1_332 (ec76064_1803_1_1096 B)

omit [Fintype I] in
theorem ec76064_1803_1_1143 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_83 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_907 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 199962525716)) (ec76064_1803_1_1110 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1145 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780 ec76064_1803_1_27 ec76064_1803_1_322 :=
  ec76064_1803_1_865 ec76064_1803_1_27 ec76064_1803_1_562 ec76064_1803_1_322 ec76064_1803_1_1101

omit [Fintype I] in
theorem ec76064_1803_1_1146 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782 ec76064_1803_1_15 ec76064_1803_1_340 :=
  ec76064_1803_1_863 ec76064_1803_1_15 ec76064_1803_1_562 ec76064_1803_1_340 ec76064_1803_1_1103

omit [Fintype I] in
theorem ec76064_1803_1_1152 :
    ∀ (B : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B) ec76064_1803_1_26 ec76064_1803_1_307 :=
  fun (B : Real) ↦ ec76064_1803_1_937 B ec76064_1803_1_26 (ec76064_1803_1_525 B) ec76064_1803_1_307 (ec76064_1803_1_1118 B)

omit [Fintype I] in
theorem ec76064_1803_1_1154 :
    @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767 ec76064_1803_1_28 ec76064_1803_1_338 :=
  ec76064_1803_1_829 ec76064_1803_1_28 ec76064_1803_1_45 ec76064_1803_1_338 ec76064_1803_1_1125

omit [Fintype I] in
theorem ec76064_1803_1_1158 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) ec76064_1803_1_57 (ec76064_1803_1_833 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1027 I ec_h0 ec76064_1803_1_57 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_833 I ec_h0) (ec76064_1803_1_1026 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1174 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec76064_1803_1_95) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_260 (nat_lit 1)) :=
  ec76064_1803_1_832 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec76064_1803_1_1154

omit [Fintype I] in
theorem ec76064_1803_1_1175 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_117 (nat_lit 1)) :=
  fun (B : Real) ↦ ec76064_1803_1_941 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 324272384)) (ec76064_1803_1_1152 B)

omit [Fintype I] in
theorem ec76064_1803_1_1179 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) ec76064_1803_1_144 (ec76064_1803_1_966 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1083 I ec_h0 ec76064_1803_1_144 (ec76064_1803_1_735 I ec_h0) (ec76064_1803_1_966 I ec_h0) (ec76064_1803_1_1078 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1181 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) ec76064_1803_1_23 ec76064_1803_1_328 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1027 I ec_h0 ec76064_1803_1_23 (ec76064_1803_1_732 I ec_h0) ec76064_1803_1_328 (ec76064_1803_1_1158 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1194 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) ec76064_1803_1_51 (ec76064_1803_1_949 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1083 I ec_h0 ec76064_1803_1_51 ec76064_1803_1_42 (ec76064_1803_1_949 I ec_h0) (ec76064_1803_1_1179 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1198 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) ec76064_1803_1_3 ec76064_1803_1_299 :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1083 I ec_h0 ec76064_1803_1_3 (ec76064_1803_1_852 I ec_h0) ec76064_1803_1_299 (ec76064_1803_1_1194 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1202 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_224 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1082 I ec_h0 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 6103160)) (ec76064_1803_1_1198 I ec_h0)

omit [Fintype I] in
theorem ec76064_1803_1_1205 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_533 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec76064_1803_1_66 ec76064_1803_1_713 (Nat.add ec76064_1803_1_385 ec76064_1803_1_531) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_533 (nat_lit 0) (ec76064_1803_1_107 ec76064_1803_1_29) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec76064_1803_1_740) (ec76064_1803_1_741 ec76064_1803_1_29 ec76064_1803_1_533 ec76064_1803_1_317 ec76064_1803_1_738) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_740 ec76064_1803_1_385 ec76064_1803_1_531 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_740 ec76064_1803_1_230 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_740 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_95 (nat_lit 0) ec76064_1803_1_132 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec76064_1803_1_740) (ec76064_1803_1_742 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_1803_1_1051) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1803_1_740 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 10) ec76064_1803_1_95) ec76064_1803_1_533 ec76064_1803_1_276 ec76064_1803_1_223 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec76064_1803_1_740 ec76064_1803_1_95 ec76064_1803_1_150 (nat_lit 10) (ec76064_1803_1_741 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec76064_1803_1_1051)) (ec76064_1803_1_742 ec76064_1803_1_29 ec76064_1803_1_533 ec76064_1803_1_317 ec76064_1803_1_738) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec76064_1803_1_533 ec76064_1803_1_95 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec76064_1803_1_1206 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1803_1_79) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ (ec76064_1803_1_382 B).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec76064_1803_1_533 B ec76064_1803_1_1205 hB)

omit [Fintype I] in
theorem ec76064_1803_1_1227 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_879 (Nat.add ec76064_1803_1_359 ec76064_1803_1_484) Bool.true :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_879 ec76064_1803_1_164 ec76064_1803_1_105 ec76064_1803_1_359 ec76064_1803_1_484 (ec76064_1803_1_889 ec76064_1803_1_95 ec76064_1803_1_243 (nat_lit 1173) (ec76064_1803_1_866 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec76064_1803_1_1147)) (ec76064_1803_1_885 ec76064_1803_1_45 ec76064_1803_1_459 (nat_lit 512) (ec76064_1803_1_876 ec76064_1803_1_82 ec76064_1803_1_45 ec76064_1803_1_728 ec76064_1803_1_859)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 27090000) ec76064_1803_1_260 ec76064_1803_1_767 (Nat.add ec76064_1803_1_719 ec76064_1803_1_983) ec76064_1803_1_164 ec76064_1803_1_105 (Nat.mul (nat_lit 1173) ec76064_1803_1_346) (Nat.mul (nat_lit 512) ec76064_1803_1_405) (ec76064_1803_1_847 ec76064_1803_1_95 ec76064_1803_1_346 (nat_lit 1173) (ec76064_1803_1_816 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 27090000)) ec76064_1803_1_1154)) (ec76064_1803_1_845 ec76064_1803_1_45 ec76064_1803_1_405 (nat_lit 512) (ec76064_1803_1_832 ec76064_1803_1_28 ec76064_1803_1_45 ec76064_1803_1_338 ec76064_1803_1_1125)) (nat_lit 2499) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_853 ec76064_1803_1_719 ec76064_1803_1_983 Bool.true Bool.true (ec76064_1803_1_843 ec76064_1803_1_699 Bool.true (nat_lit 12799) (ec76064_1803_1_841 ec76064_1803_1_190 ec76064_1803_1_106 ec76064_1803_1_456 ec76064_1803_1_539 (ec76064_1803_1_954 (nat_lit 69) ec76064_1803_1_1174) (ec76064_1803_1_847 ec76064_1803_1_42 ec76064_1803_1_516 (nat_lit 100) (ec76064_1803_1_816 ec76064_1803_1_131 ec76064_1803_1_42 ec76064_1803_1_668 ec76064_1803_1_823)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 1076) ec76064_1803_1_153 ec76064_1803_1_780 (Nat.add ec76064_1803_1_606 ec76064_1803_1_641) ec76064_1803_1_190 ec76064_1803_1_106 (Nat.mul (nat_lit 69) ec76064_1803_1_249) (Nat.mul (nat_lit 100) ec76064_1803_1_441) (ec76064_1803_1_883 ec76064_1803_1_95 ec76064_1803_1_249 (nat_lit 69) (ec76064_1803_1_858 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec76064_1803_1_1145)) (ec76064_1803_1_890 ec76064_1803_1_42 ec76064_1803_1_441 (nat_lit 100) (ec76064_1803_1_878 ec76064_1803_1_72 ec76064_1803_1_42 ec76064_1803_1_724 ec76064_1803_1_862)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_864 ec76064_1803_1_606 ec76064_1803_1_641 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_864 ec76064_1803_1_190 ec76064_1803_1_575 ec76064_1803_1_380 ec76064_1803_1_420 (ec76064_1803_1_890 ec76064_1803_1_95 ec76064_1803_1_216 (nat_lit 69) (ec76064_1803_1_878 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1076)) ec76064_1803_1_1145)) (ec76064_1803_1_883 ec76064_1803_1_562 ec76064_1803_1_350 (nat_lit 100) (ec76064_1803_1_858 ec76064_1803_1_27 ec76064_1803_1_562 ec76064_1803_1_322 ec76064_1803_1_1101)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_864 ec76064_1803_1_598 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1803_1_864 ec76064_1803_1_562 ec76064_1803_1_42 ec76064_1803_1_357 ec76064_1803_1_406 (ec76064_1803_1_878 ec76064_1803_1_27 ec76064_1803_1_562 ec76064_1803_1_322 ec76064_1803_1_1101) (ec76064_1803_1_858 ec76064_1803_1_72 ec76064_1803_1_42 ec76064_1803_1_724 ec76064_1803_1_862) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.false))))))) (ec76064_1803_1_853 ec76064_1803_1_706 ec76064_1803_1_808 Bool.true Bool.false (ec76064_1803_1_843 ec76064_1803_1_679 Bool.true (nat_lit 99) (ec76064_1803_1_841 ec76064_1803_1_180 ec76064_1803_1_102 ec76064_1803_1_401 ec76064_1803_1_520 (ec76064_1803_1_954 (nat_lit 20493) ec76064_1803_1_1174) (ec76064_1803_1_847 ec76064_1803_1_43 ec76064_1803_1_478 (nat_lit 12800) (ec76064_1803_1_816 ec76064_1803_1_61 ec76064_1803_1_43 ec76064_1803_1_552 ec76064_1803_1_1095)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 503944) ec76064_1803_1_114 ec76064_1803_1_782 (Nat.add ec76064_1803_1_644 ec76064_1803_1_685) ec76064_1803_1_180 ec76064_1803_1_102 (Nat.mul (nat_lit 20493) ec76064_1803_1_259) (Nat.mul (nat_lit 12800) ec76064_1803_1_435) (ec76064_1803_1_892 ec76064_1803_1_95 ec76064_1803_1_259 (nat_lit 20493) (ec76064_1803_1_871 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec76064_1803_1_1146)) (ec76064_1803_1_882 ec76064_1803_1_43 ec76064_1803_1_435 (nat_lit 12800) (ec76064_1803_1_861 ec76064_1803_1_55 ec76064_1803_1_43 ec76064_1803_1_723 ec76064_1803_1_877)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_874 ec76064_1803_1_644 ec76064_1803_1_685 Bool.true Bool.false (ec76064_1803_1_884 ec76064_1803_1_604 Bool.true (nat_lit 593) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec76064_1803_1_874 ec76064_1803_1_190 ec76064_1803_1_575 ec76064_1803_1_362 ec76064_1803_1_434 (ec76064_1803_1_882 ec76064_1803_1_95 ec76064_1803_1_217 (nat_lit 69) (ec76064_1803_1_861 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 503944)) ec76064_1803_1_1146)) (ec76064_1803_1_892 ec76064_1803_1_562 ec76064_1803_1_358 (nat_lit 100) (ec76064_1803_1_871 ec76064_1803_1_15 ec76064_1803_1_562 ec76064_1803_1_340 ec76064_1803_1_1103)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_two_false.1)) (ec76064_1803_1_884 ec76064_1803_1_653 Bool.false (nat_lit 99) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec76064_1803_1_874 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 594) ec76064_1803_1_562) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 256) ec76064_1803_1_43) ec76064_1803_1_421 ec76064_1803_1_469 (ec76064_1803_1_882 ec76064_1803_1_562 ec76064_1803_1_366 (nat_lit 594) (ec76064_1803_1_861 ec76064_1803_1_15 ec76064_1803_1_562 ec76064_1803_1_340 ec76064_1803_1_1103)) (ec76064_1803_1_892 ec76064_1803_1_43 ec76064_1803_1_451 (nat_lit 256) (ec76064_1803_1_871 ec76064_1803_1_55 ec76064_1803_1_43 ec76064_1803_1_723 ec76064_1803_1_877)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.enclose Bool.false (nat_lit 5) (nat_lit 256) (nat_lit 594) (nat_lit 595) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)).1)))))) (ec76064_1803_1_843 ec76064_1803_1_790 Bool.false (nat_lit 1279999) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1803_1_831 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec76064_1803_1_90 ec76064_1803_1_43) ec76064_1803_1_45 ec76064_1803_1_709 ec76064_1803_1_438 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec76064_1803_1_831 ec76064_1803_1_90 ec76064_1803_1_43 ec76064_1803_1_541 ec76064_1803_1_466 (ec76064_1803_1_845 ec76064_1803_1_42 ec76064_1803_1_515 (nat_lit 1) (ec76064_1803_1_832 ec76064_1803_1_131 ec76064_1803_1_42 ec76064_1803_1_668 ec76064_1803_1_823)) (ec76064_1803_1_832 ec76064_1803_1_61 ec76064_1803_1_43 ec76064_1803_1_552 ec76064_1803_1_1095)) (ec76064_1803_1_816 ec76064_1803_1_28 ec76064_1803_1_45 ec76064_1803_1_338 ec76064_1803_1_1125) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.Kproduct Bool.false (nat_lit 10) (nat_lit 1) (nat_lit 2) (nat_lit 5) (@Eq.refl.{1} Bool Bool.true) (@Eq.refl.{1} Bool Bool.true)))))))

omit [Fintype I] in
theorem ec76064_1803_1_1228 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_879 ec76064_1803_1_637 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_879 (Nat.add ec76064_1803_1_627 ec76064_1803_1_637) (Bool.or Bool.true Bool.false) :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec76064_1803_1_879 ec76064_1803_1_627 ec76064_1803_1_637 Bool.true Bool.false ec76064_1803_1_1227

omit [Fintype I] in
theorem ec76064_1803_1_1235 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec76064_1803_1_879 (Nat.add ec76064_1803_1_627 ec76064_1803_1_637) (Bool.or Bool.true Bool.false) :=
  ec76064_1803_1_1228 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec76064_1803_1_879 ec76064_1803_1_599 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec76064_1803_1_879 ec76064_1803_1_45 ec76064_1803_1_558 ec76064_1803_1_455 ec76064_1803_1_330 (ec76064_1803_1_866 ec76064_1803_1_82 ec76064_1803_1_45 ec76064_1803_1_728 ec76064_1803_1_859) (ec76064_1803_1_876 ec76064_1803_1_18 ec76064_1803_1_558 ec76064_1803_1_339 ec76064_1803_1_1102) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.liftUnit Bool.false ec76064_1803_1_533 Bool.false (nat_lit 10) (nat_lit 1) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] in
theorem ec76064_1803_1_1239 :
    @LT.lt.{0} Real Real.instLT ec76064_1803_1_164 ec76064_1803_1_586 :=
  ec76064_1803_1_214 ec76064_1803_1_781 (Nat.add ec76064_1803_1_627 ec76064_1803_1_637) ec76064_1803_1_164 ec76064_1803_1_586 ec76064_1803_1_381 (Nat.mul (nat_lit 512) ec76064_1803_1_310) (ec76064_1803_1_885 ec76064_1803_1_95 ec76064_1803_1_204 (nat_lit 1173) (ec76064_1803_1_876 (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) ec76064_1803_1_1147)) (ec76064_1803_1_889 ec76064_1803_1_558 ec76064_1803_1_310 (nat_lit 512) (ec76064_1803_1_866 ec76064_1803_1_18 ec76064_1803_1_558 ec76064_1803_1_339 ec76064_1803_1_1102)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) ec76064_1803_1_1235

omit [Fintype I] in
theorem ec76064_1803_1_1240 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_849 B) (Nat.add ec76064_1803_1_359 ec76064_1803_1_410) Bool.true :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_849 B) ec76064_1803_1_164 ec76064_1803_1_586 ec76064_1803_1_359 ec76064_1803_1_410 (ec76064_1803_1_875 B ec76064_1803_1_95 ec76064_1803_1_243 (nat_lit 1173) (ec76064_1803_1_846 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec76064_1803_1_1141 B))) (ec76064_1803_1_857 B ec76064_1803_1_558 ec76064_1803_1_330 (nat_lit 512) (ec76064_1803_1_839 B ec76064_1803_1_18 ec76064_1803_1_558 ec76064_1803_1_339 (ec76064_1803_1_1099 B))) ec76064_1803_1_1239

omit [Fintype I] in
theorem ec76064_1803_1_1241 :
    ∀ (B : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_849 B) ec76064_1803_1_638 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_849 B) (Nat.add ec76064_1803_1_603 ec76064_1803_1_638) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_849 B) ec76064_1803_1_603 ec76064_1803_1_638 Bool.true Bool.false (ec76064_1803_1_1240 B)

omit [Fintype I] in
theorem ec76064_1803_1_1242 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_849 B) (Nat.add ec76064_1803_1_603 ec76064_1803_1_638) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_1241 B (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec76064_1803_1_849 B) ec76064_1803_1_609 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec76064_1803_1_849 B) ec76064_1803_1_558 (ec76064_1803_1_13 B) ec76064_1803_1_310 ec76064_1803_1_459 (ec76064_1803_1_846 B ec76064_1803_1_18 ec76064_1803_1_558 ec76064_1803_1_339 (ec76064_1803_1_1099 B)) (ec76064_1803_1_839 B ec76064_1803_1_82 (ec76064_1803_1_13 B) ec76064_1803_1_728 (ec76064_1803_1_840 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.false ec76064_1803_1_533 B hB ec76064_1803_1_1205)))

omit [Fintype I] in
theorem ec76064_1803_1_1243 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT ec76064_1803_1_164 (ec76064_1803_1_52 B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_214 (ec76064_1803_1_776 B) (Nat.add ec76064_1803_1_603 ec76064_1803_1_638) ec76064_1803_1_164 (ec76064_1803_1_52 B) ec76064_1803_1_381 (Nat.mul (nat_lit 512) ec76064_1803_1_455) (ec76064_1803_1_857 B ec76064_1803_1_95 ec76064_1803_1_204 (nat_lit 1173) (ec76064_1803_1_839 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8788)) (ec76064_1803_1_1141 B))) (ec76064_1803_1_875 B (ec76064_1803_1_13 B) ec76064_1803_1_455 (nat_lit 512) (ec76064_1803_1_846 B ec76064_1803_1_82 (ec76064_1803_1_13 B) ec76064_1803_1_728 (ec76064_1803_1_840 B))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_1242 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1244 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_817 B) (Nat.add ec76064_1803_1_364 ec76064_1803_1_473) Bool.true :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec76064_1803_1_817 B) ec76064_1803_1_164 (ec76064_1803_1_52 B) ec76064_1803_1_364 ec76064_1803_1_473 (ec76064_1803_1_850 B ec76064_1803_1_95 ec76064_1803_1_210 (nat_lit 1173) (ec76064_1803_1_828 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55968)) (ec76064_1803_1_1138 B))) (ec76064_1803_1_854 B (ec76064_1803_1_13 B) ec76064_1803_1_400 (nat_lit 512) (ec76064_1803_1_819 B ec76064_1803_1_54 (ec76064_1803_1_13 B) (ec76064_1803_1_716 B) (ec76064_1803_1_821 B))) (ec76064_1803_1_1243 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1246 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_817 B) (Nat.mul (Nat.succ (nat_lit 7)) ec76064_1803_1_626) Bool.true :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_844 B ec76064_1803_1_626 Bool.true (nat_lit 7) (ec76064_1803_1_1244 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1247 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_817 B) ec76064_1803_1_657 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_817 B) (Nat.add ec76064_1803_1_666 ec76064_1803_1_657) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_817 B) ec76064_1803_1_666 ec76064_1803_1_657 Bool.true Bool.false (ec76064_1803_1_1246 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1250 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_817 B) (Nat.add ec76064_1803_1_666 ec76064_1803_1_657) (Bool.or Bool.true Bool.false) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_1247 B hB (ec76064_1803_1_844 B ec76064_1803_1_631 Bool.false (nat_lit 511) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec76064_1803_1_817 B) (ec76064_1803_1_76 B) (ec76064_1803_1_550 B) ec76064_1803_1_481 ec76064_1803_1_320 (ec76064_1803_1_850 B (ec76064_1803_1_13 B) ec76064_1803_1_454 (nat_lit 8) (ec76064_1803_1_828 B ec76064_1803_1_54 (ec76064_1803_1_13 B) (ec76064_1803_1_716 B) (ec76064_1803_1_821 B))) (ec76064_1803_1_819 B ec76064_1803_1_19 (ec76064_1803_1_550 B) ec76064_1803_1_332 (ec76064_1803_1_1096 B)) (ec76064_1803_1_395 B)))

omit [Fintype I] in
theorem ec76064_1803_1_1251 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT ec76064_1803_1_164 (ec76064_1803_1_569 B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 55968) ec76064_1803_1_134 (ec76064_1803_1_770 B) (Nat.add ec76064_1803_1_666 ec76064_1803_1_657) ec76064_1803_1_164 (ec76064_1803_1_569 B) (Nat.mul (nat_lit 1173) ec76064_1803_1_206) (Nat.mul (nat_lit 64) ec76064_1803_1_378) (ec76064_1803_1_854 B ec76064_1803_1_95 ec76064_1803_1_206 (nat_lit 1173) (ec76064_1803_1_819 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 55968)) (ec76064_1803_1_1138 B))) (ec76064_1803_1_850 B (ec76064_1803_1_550 B) ec76064_1803_1_378 (nat_lit 64) (ec76064_1803_1_828 B ec76064_1803_1_19 (ec76064_1803_1_550 B) ec76064_1803_1_332 (ec76064_1803_1_1096 B))) (nat_lit 7) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_1250 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1254 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_942 B) (Nat.add ec76064_1803_1_300 ec76064_1803_1_477) Bool.true :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_946 B ec76064_1803_1_164 (ec76064_1803_1_569 B) ec76064_1803_1_300 ec76064_1803_1_477 (ec76064_1803_1_945 B ec76064_1803_1_95 ec76064_1803_1_207 (nat_lit 1173) (ec76064_1803_1_940 B (nat_lit 1) ec76064_1803_1_95 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 324272384)) (ec76064_1803_1_1152 B))) (ec76064_1803_1_943 B (ec76064_1803_1_550 B) ec76064_1803_1_413 (nat_lit 64) (ec76064_1803_1_941 B ec76064_1803_1_59 (ec76064_1803_1_550 B) (ec76064_1803_1_708 B) (ec76064_1803_1_939 B))) (ec76064_1803_1_1251 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1255 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_942 B) (Nat.mul (Nat.succ (nat_lit 65535)) ec76064_1803_1_624) Bool.true :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_944 B ec76064_1803_1_624 Bool.true (nat_lit 65535) (ec76064_1803_1_1254 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1256 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_942 B) ec76064_1803_1_745 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_942 B) (Nat.add ec76064_1803_1_661 ec76064_1803_1_745) (Bool.or Bool.true Bool.true) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec76064_1803_1_942 B) ec76064_1803_1_661 ec76064_1803_1_745 Bool.true Bool.true (ec76064_1803_1_1255 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1257 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_942 B) (Nat.add ec76064_1803_1_661 ec76064_1803_1_745) (Bool.or Bool.true Bool.true) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_1256 B hB (ec76064_1803_1_944 B ec76064_1803_1_733 Bool.true (nat_lit 63) (ec76064_1803_1_946 B (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec76064_1803_1_550 B)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec76064_1803_1_525 B) ec76064_1803_1_168) ec76064_1803_1_476 ec76064_1803_1_578 (ec76064_1803_1_945 B (ec76064_1803_1_550 B) ec76064_1803_1_440 (nat_lit 65536) (ec76064_1803_1_940 B ec76064_1803_1_59 (ec76064_1803_1_550 B) (ec76064_1803_1_708 B) (ec76064_1803_1_939 B))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec76064_1803_1_942 B) (ec76064_1803_1_525 B) ec76064_1803_1_168 ec76064_1803_1_368 ec76064_1803_1_312 (ec76064_1803_1_941 B ec76064_1803_1_26 (ec76064_1803_1_525 B) ec76064_1803_1_307 (ec76064_1803_1_1118 B)) (ec76064_1803_1_982 B (nat_lit 1048576) (ec76064_1803_1_1175 B))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.false (ec76064_1803_1_525 B)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules B ec76064_1803_1_79 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 4))).1)))

omit [Fintype I] in
theorem ec76064_1803_1_1258 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT ec76064_1803_1_192 (ec76064_1803_1_525 B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 324272384) ec76064_1803_1_117 (ec76064_1803_1_900 B) (Nat.add ec76064_1803_1_661 ec76064_1803_1_745) ec76064_1803_1_192 (ec76064_1803_1_525 B) (Nat.mul (nat_lit 152576) ec76064_1803_1_232) (ec76064_1803_1_159 ec76064_1803_1_26) (ec76064_1803_1_982 B (nat_lit 152576) (ec76064_1803_1_1175 B)) (ec76064_1803_1_940 B ec76064_1803_1_26 (ec76064_1803_1_525 B) ec76064_1803_1_307 (ec76064_1803_1_1118 B)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec76064_1803_1_1257 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1259 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (ec76064_1803_1_525 B) (ec76064_1803_1_567 B) → @LT.lt.{0} Real Real.instLT ec76064_1803_1_192 (ec76064_1803_1_567 B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_265 (ec76064_1803_1_525 B) (ec76064_1803_1_567 B) (ec76064_1803_1_1258 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1261 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT ec76064_1803_1_192 (ec76064_1803_1_567 B) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_1259 B hB (ec76064_1803_1_894 B)

omit [Fintype I] in
theorem ec76064_1803_1_1262 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LE.le.{0} Real Real.instLE (ec76064_1803_1_567 B) (ec76064_1803_1_852 I ec_h0) → @LT.lt.{0} Real Real.instLT ec76064_1803_1_192 (ec76064_1803_1_852 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_265 (ec76064_1803_1_567 B) (ec76064_1803_1_852 I ec_h0) (ec76064_1803_1_1261 B hB)

omit [Fintype I] in
theorem ec76064_1803_1_1272 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_224 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1076 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1274 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_224 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1202 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1276 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1078 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1278 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 399969615912) ec76064_1803_1_112 (ec76064_1803_1_1016 I ec_h0) ec76064_1803_1_57 (ec76064_1803_1_833 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1158 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1287 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1091 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1295 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_913 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1304 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103160) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103160) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103160) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_224 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1082 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1308 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_314 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95) (Nat.mul n ec76064_1803_1_314) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1105 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1315 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_53 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_924 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1319 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 199962525716) ec76064_1803_1_83 (ec76064_1803_1_825 I ec_h0)) ec76064_1803_1_95 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_83 (nat_lit 1)) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1143 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1320 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_921 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_921 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_921 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_926 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1324 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1019 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1019 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1039 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1327 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1019 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1019 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1042 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1340 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1079 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1090 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1343 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 6103052) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 6103052) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 6103052) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 6103052) ec76064_1803_1_53 (ec76064_1803_1_860 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_53 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_922 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1363 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_902 I ec_h0) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_902 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_918 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1364 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1024 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1024 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1033 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1366 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1088 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1372 :
    ∀ (B : Real), @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) B ec76064_1803_1_79) :=
  fun (B : Real) (hB : @LE.le.{0} Real Real.instLE (@OfNat.ofNat.{0} Real (nat_lit 10) (@instOfNatAtLeastTwo.{0} Real (nat_lit 10) Real.instNatCast (@Nat.instAtLeastTwoHAddOfNat (@OfNat.ofNat.{0} Nat (nat_lit 9) (instOfNatNat (nat_lit 9))) (@Nat.instNeZeroSucc (@OfNat.ofNat.{0} Nat (nat_lit 8) (instOfNatNat (nat_lit 8))))))) B) ↦ ec76064_1803_1_1206 B hB

omit [Fintype I] in
theorem ec76064_1803_1_1375 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) ec76064_1803_1_51 (ec76064_1803_1_949 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1194 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1379 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_902 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_902 I ec_h0) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_902 I ec_h0) (Nat.add k l) Bool.true :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_914 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1380 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec76064_1803_1_267 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1084 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1386 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1079 I ec_h0) (Nat.mul (Nat.succ n) k) s :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1089 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1393 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 737869762948382064760) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 737869762948382064760) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 737869762948382064760) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 737869762948382064760) ec76064_1803_1_267 (ec76064_1803_1_1070 I ec_h0)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec76064_1803_1_267 d) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1080 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1394 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1077 I ec_h0) (Nat.add k l) (Bool.or s t) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1087 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1397 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) ec76064_1803_1_95 ec76064_1803_1_324 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1077 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n ec76064_1803_1_95) (Nat.mul n ec76064_1803_1_324) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1106 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1399 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 6103160) ec76064_1803_1_224 (ec76064_1803_1_1069 I ec_h0) ec76064_1803_1_144 (ec76064_1803_1_966 I ec_h0) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec76064_1803_1_1179 I ec_h0

omit [Fintype I] in
theorem ec76064_1803_1_1417 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (B x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec76064_1803_1_1128 I ec_h0 B) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec76064_1803_1_1128 I ec_h0 B) (Nat.add k l) Bool.false :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (B : Real) ↦ ec76064_1803_1_1134 I ec_h0 B

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Integer Jacobian estimate from absence of gluing seeds

A counterexample on a family of charts over the rationals yields a seed
with explicit degree and height bounds.
-/

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts

open OAI.NumberTheory.Vojta.Geometry.Jacobian OAI.NumberTheory.Transcendence.Arith MvPolynomial
open Real (exp)

section
variable {n c H : ℝ}

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1003 :
    ∀ (n : Real), @LT.lt.{0} Real Real.instLT (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 65536) (instOfNatNat (nat_lit 65536))) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_743 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_743 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (@OfNat.ofNat.{0} Nat (nat_lit 1048576) (instOfNatNat (nat_lit 1048576))) (@OfNat.ofNat.{0} Real (nat_lit 1) (@One.toOfNat1.{0} Real Real.instOne)))) :=
  fun (n : Real) ↦ (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec97860_2686_1_743 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec97860_2686_1_139 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_DerivativeIdealFiltration
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommRingZ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instCommRingDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instCommMonoidOver _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.OAI.NumberTheory.ABC.Witt.Jet.refl _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Filtration by certified membership in a derivative ideal

Fix a polynomial `F` and generate an ideal by selected invariant derivatives
of `F`. At degree bound `d`, index `r` and Frobenius power `q`, we require
that for every multi-index `m` of weight below `r`, the polynomial
`(invDeriv p m f) ^ q` belong to the ideal with multiplier degrees at most `q * d`.

Certificates compose under products and determinants. Differentiation lowers
the index by the derivative weight, and taking a Frobenius root replaces
`q` by `p * q`.
-/

noncomputable section
namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination

open OAI.NumberTheory.ABC.Witt MvPolynomial

variable {σ K : Type*} [Field K] {p s : ℕ} [Fact p.Prime]
variable {F f g : WP σ s K} {d d' r r' : ℝ} {e : ℕ}

namespace DerivativeCertificate

/-! ## Products and determinants -/

variable [CharP K p]

theorem prod {ι : Type*} {t : Finset ι} {a : ι → WP σ s K} {d r : ι → ℝ}
    (ha : ∀ i ∈ t, DerivativeCertificate p F e (d i) (r i) (a i)) :
    DerivativeCertificate p F e (∑ i ∈ t, d i) (∑ i ∈ t, r i) (∏ i ∈ t, a i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty, Finset.sum_empty]
    exact index_zero (Deg.one le_rfl)
  | @insert i t hit ih =>
    rw [Finset.prod_insert hit, Finset.sum_insert hit, Finset.sum_insert hit]
    exact (ha i (by simp)).mul (ih fun j hj => ha j (by simp [hj]))

/-- Powers scale the degree and index bounds. -/
theorem pow (hf : DerivativeCertificate p F e d r f) (n : ℕ) :
    DerivativeCertificate p F e (n * d) (n * r) (f ^ n) := by
  simpa [nsmul_eq_mul] using prod (t := Finset.range n) (fun _ _ => hf)

/-- In a determinant of bounded-degree entries, certification on a single
column is sufficient to carry over to the output at the same index. -/
theorem det {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι (WP σ s K)}
    (hdeg : ∀ i j, Deg (wt p) d (M i j))
    (j₀ : ι) (hcert : ∀ i, DerivativeCertificate p F e d r (M i j₀)) :
    DerivativeCertificate p F e (Fintype.card ι * d) r M.det := by
  rw [Matrix.det_apply']
  apply sum
  intro τ _
  have sign (n : ℤ) : DerivativeCertificate p F e 0 0 (n : WP σ s K) :=
    index_zero (by simpa using Deg.C (w := wt p) (r := (n : K)) (d := 0) le_rfl)
  have col (j : ι) : DerivativeCertificate p F e d (if j = j₀ then r else 0) (M (τ j) j) := by
    split
    · subst j; exact hcert _
    · exact index_zero (hdeg _ _)
  simpa [nsmul_eq_mul] using (sign τ.sign).mul (prod (t := Finset.univ) fun j _ => col j)

/-! ## Differentiation and root -/

end DerivativeCertificate
end OAI.NumberTheory.EffectiveVojta.Jacobian.Elimination
end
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

@[reducible] noncomputable def ec74239_1292_1_61 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec74239_1292_1_51

@[reducible] noncomputable def ec74239_1451_1_150 :
    Real :=
  ec74239_1451_1_45 ec74239_1451_1_131

end OAI.NumberTheory.EffectiveVojta.Obstruction.PrimeTransport
end
end
end


