-- Prove2me | Definitions.hex_dd.hex_f5.Def_OAIQ844VE314
-- name    : OAIQ844VE314
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T20:27:50.586098+00:00
-- url     : https://prove2.me/theorems/ddf502ed-ed15-577c-9fcd-40a079551176
-- title:
--   Definitions bundle OAIQ844VE314 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 305 declarations of OpenAI's Lean: 125 definitions and 180 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1027`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1032`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1053`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1068`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1087`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1098`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1113`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1128`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1134`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1137`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1160`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1166`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1190`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1194`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1304`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1308`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1371`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1476`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1539`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1543`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1554`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1562`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1604`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1632`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1654`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1679`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1715`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1722`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1723`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1727`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1731`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1739`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1784`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1838`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1843`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1872`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1884`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1888`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1893`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.ec97860_2686_1_1895` and 85 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ChartBound`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ChartBound.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE299`, `OAIQ844VE300` and `OAIQ844VE302` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE333` and `OAIQ844VE334`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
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
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finsupp.Multiset
import Mathlib.Data.Finsupp.Option
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Data.Sym.Card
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
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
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
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_8f.hex_0e.Def_OAIQ844VE299
import Definitions.hex_e0.hex_42.Def_OAIQ844VE300
import Definitions.hex_3c.hex_9b.Def_OAIQ844VE302

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ChartBound
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.Cost.instLattice _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instCommSemiringN _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldQ _root_.OAI.NumberTheory.EffectiveVojta.ManySortedModel.instFieldR _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instIntCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec97860_2686_1_718 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_698

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_762 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_718

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_784 :
    Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_762

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_805 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_784

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_807 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_784

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_821 :
    Nat :=
  ec97860_2686_1_805 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_830 :
    Nat :=
  ec97860_2686_1_807 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_882 :
    Nat :=
  ec97860_2686_1_807 ec97860_2686_1_1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_885 :
    Nat :=
  ec97860_2686_1_805 ec97860_2686_1_1

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_912 :
    Nat :=
  ec97860_2686_1_807 ec97860_2686_1_148

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_919 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec97860_2686_1_885

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_922 :
    Nat :=
  Nat.add (nat_lit 0) ec97860_2686_1_882

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_930 :
    Nat :=
  Nat.mul (nat_lit 4) ec97860_2686_1_882

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_934 :
    Nat :=
  ec97860_2686_1_805 ec97860_2686_1_148

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_974 :
    Nat :=
  ec97860_2686_1_805 ec97860_2686_1_191

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_984 :
    Nat :=
  ec97860_2686_1_807 ec97860_2686_1_191

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_994 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 18446744073709551603)) ec97860_2686_1_922

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1027 :
    Nat :=
  ec97860_2686_1_807 ec97860_2686_1_337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1032 :
    Nat :=
  ec97860_2686_1_805 ec97860_2686_1_337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1053 :
    Nat :=
  ec97860_2686_1_805 ec97860_2686_1_501

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1068 :
    Nat :=
  ec97860_2686_1_807 ec97860_2686_1_501

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1087 :
    Nat :=
  ec97860_2686_1_805 ec97860_2686_1_590

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1098 :
    Nat :=
  ec97860_2686_1_807 ec97860_2686_1_590

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1113 :
    Nat :=
  Nat.mul (nat_lit 4) ec97860_2686_1_1053

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1128 :
    Nat :=
  ec97860_2686_1_807 ec97860_2686_1_698

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1134 :
    Nat :=
  ec97860_2686_1_805 ec97860_2686_1_698

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1137 :
    Nat :=
  Nat.mul (nat_lit 4) ec97860_2686_1_1087

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1160 :
    Nat :=
  ec97860_2686_1_807 ec97860_2686_1_718

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1166 :
    Nat :=
  ec97860_2686_1_805 ec97860_2686_1_718

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1190 :
    Nat :=
  ec97860_2686_1_805 ec97860_2686_1_762

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1194 :
    Nat :=
  ec97860_2686_1_807 ec97860_2686_1_762

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1304 :
    Nat :=
  Nat.add ec97860_2686_1_830 ec97860_2686_1_912

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1308 :
    Nat :=
  Nat.add ec97860_2686_1_919 ec97860_2686_1_830

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1371 :
    Nat :=
  Nat.add ec97860_2686_1_934 ec97860_2686_1_930

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1476 :
    Nat :=
  ec97860_2686_1_49 ec97860_2686_1_1371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1539 :
    Nat :=
  Nat.add ec97860_2686_1_1032 ec97860_2686_1_1068

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1543 :
    Nat :=
  Nat.add ec97860_2686_1_984 ec97860_2686_1_1128

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1554 :
    Nat :=
  Nat.add ec97860_2686_1_1098 ec97860_2686_1_1027

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1562 :
    Nat :=
  ec97860_2686_1_64 ec97860_2686_1_1539

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1604 :
    Nat :=
  Nat.add ec97860_2686_1_1113 ec97860_2686_1_1160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1632 :
    Nat :=
  Nat.add ec97860_2686_1_1137 ec97860_2686_1_1160

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1654 :
    Nat :=
  Nat.add ec97860_2686_1_1166 ec97860_2686_1_1194

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1679 :
    Nat :=
  ec97860_2686_1_49 ec97860_2686_1_1654

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1715 :
    Nat :=
  Nat.add ec97860_2686_1_821 ec97860_2686_1_1543

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1722 :
    Nat :=
  Nat.add ec97860_2686_1_1190 ec97860_2686_1_1304

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1723 :
    Nat :=
  ec97860_2686_1_64 ec97860_2686_1_1715

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1727 :
    Nat :=
  ec97860_2686_1_49 ec97860_2686_1_1722

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1731 :
    Nat :=
  Nat.add ec97860_2686_1_974 ec97860_2686_1_1554

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1739 :
    Nat :=
  ec97860_2686_1_64 ec97860_2686_1_1731

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1784 :
    Nat :=
  Nat.add ec97860_2686_1_1679 ec97860_2686_1_994

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1838 :
    Nat :=
  Nat.add ec97860_2686_1_1723 ec97860_2686_1_1476

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1843 :
    Nat :=
  Nat.add ec97860_2686_1_1604 ec97860_2686_1_1632

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1872 :
    Nat :=
  Nat.add ec97860_2686_1_1739 ec97860_2686_1_1562

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1884 :
    Real → (A : Type) → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_737) :=
  fun (n : Real) (A : Type) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_832 (ec97860_2686_1_1849 n A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1888 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_590) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) ec97860_2686_1_590 (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_1862 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1893 :
    Real → (I : Type) → Fintype.{0} I → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_737) :=
  fun (n : Real) (I : Type) (ec_h0 : Fintype.{0} I) ↦ ec97860_2686_1_832 (ec97860_2686_1_1869 n I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1895 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_723) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_723 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1874 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1899 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_682) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) ec97860_2686_1_682 (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_1881 n I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1900 :
    Nat :=
  Nat.add ec97860_2686_1_1308 ec97860_2686_1_1843

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1901 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_698) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) ec97860_2686_1_698 (ec97860_2686_1_157 A ec_h2) (ec97860_2686_1_1888 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1902 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_736) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_736 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1864 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1904 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_722) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_722 (ec97860_2686_1_801 I A ec_h0 ec_h2) (ec97860_2686_1_1880 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1906 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) ec97860_2686_1_142 (ec97860_2686_1_1109 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1607 I A C ec97860_2686_1_142 ec97860_2686_1_888 (ec97860_2686_1_1109 I A C) (ec97860_2686_1_1618 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1907 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) ec97860_2686_1_192 (ec97860_2686_1_1292 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1626 I A C ec97860_2686_1_192 ec97860_2686_1_234 (ec97860_2686_1_1292 I A C) (ec97860_2686_1_1628 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1908 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_717) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) ec97860_2686_1_717 (ec97860_2686_1_157 A ec_h2) (ec97860_2686_1_1899 n I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1909 :
    Real → (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_749) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1272 I A C (ec97860_2686_1_1884 n A ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1927 :
    Real → (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_749) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1272 I A C (ec97860_2686_1_1893 n I ec_h0)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1928 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_756) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_756 ec97860_2686_1_790 (ec97860_2686_1_1895 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1930 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_750) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_750 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1902 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1935 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_755) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_755 (ec97860_2686_1_287 A ec_h2) (ec97860_2686_1_1904 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1939 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_718) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) ec97860_2686_1_718 (ec97860_2686_1_842 I A C) (ec97860_2686_1_1901 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1940 :
    Nat :=
  Nat.add ec97860_2686_1_1727 ec97860_2686_1_1838

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1945 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_199 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1270 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4509704)) (ec97860_2686_1_1894 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1947 :
    Real → (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_797) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1045 I A C (ec97860_2686_1_1909 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1950 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C) ec97860_2686_1_50 (ec97860_2686_1_557 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1495 I A C ec97860_2686_1_50 (ec97860_2686_1_763 I A C) (ec97860_2686_1_557 I A C) (ec97860_2686_1_1873 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1954 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_752) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) ec97860_2686_1_752 (ec97860_2686_1_842 I A C) (ec97860_2686_1_1908 n I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1955 :
    Real → (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_793) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2416112) ec97860_2686_1_793 (ec97860_2686_1_263 I ec_h0) (ec97860_2686_1_1928 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1957 :
    Real → (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) ec97860_2686_1_797) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1045 I A C (ec97860_2686_1_1927 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1959 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_785) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_785 (ec97860_2686_1_263 I ec_h0) (ec97860_2686_1_1935 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1961 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) d t :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_889 (ec97860_2686_1_1947 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1962 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2414064) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2414064) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2414064) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836 d) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_856 (ec97860_2686_1_1947 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1963 :
    Real → (I A : Type) → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_865 (ec97860_2686_1_1947 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1964 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_884 (ec97860_2686_1_1947 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1968 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_1963 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1970 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1963 n I A ec_h2 C) (Nat.add k l) Bool.true :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1963 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1971 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) ec97860_2686_1_789) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) ec97860_2686_1_789 ec97860_2686_1_790 (ec97860_2686_1_1930 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_1972 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1963 n I A ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec97860_2686_1_1963 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1975 :
    Real → (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2416112) ec97860_2686_1_817 (ec97860_2686_1_1955 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_1977 :
    Real → (I A : Type) → Fintype.{0} I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_865 (ec97860_2686_1_1957 n I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2000 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_203 (nat_lit 1)) :=
  fun (n : Real) ↦ ec97860_2686_1_1368 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 741605376)) (ec97860_2686_1_1932 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2004 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_823 d) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2005 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2007 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2009 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_823 d) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2011 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) d t :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2013 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_2007 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2014 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_2007 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2015 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add k l) Bool.true :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_2007 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2016 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_2686_1_2007 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2017 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_2007 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2018 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2007 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_2007 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2019 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_2007 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2022 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) ec97860_2686_1_762) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) ec97860_2686_1_762 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1939 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2023 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_826) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_826 ec97860_2686_1_790 (ec97860_2686_1_1959 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2025 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) ec97860_2686_1_28 ec97860_2686_1_469 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1607 I A C ec97860_2686_1_28 (ec97860_2686_1_763 I A C) ec97860_2686_1_469 (ec97860_2686_1_1906 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2026 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec97860_2686_1_223 (ec97860_2686_1_1309 I A C)) (ec97860_2686_1_204 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_223 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1503 I A C (nat_lit 1) (ec97860_2686_1_204 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec97860_2686_1_1950 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2027 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2028 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2029 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_784 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2030 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2031 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 73786976294838206596) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 73786976294838206596) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 73786976294838206596) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_784 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2032 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_2030 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2033 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) ec97860_2686_1_794) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) ec97860_2686_1_794 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1954 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2034 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_2686_1_2030 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2035 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_2030 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2036 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_2030 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2037 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec97860_2686_1_2030 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2038 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ n) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_2030 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2039 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) ec97860_2686_1_142 (ec97860_2686_1_809 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1626 I A C ec97860_2686_1_142 (ec97860_2686_1_763 I A C) (ec97860_2686_1_809 I A C) (ec97860_2686_1_1907 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2044 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1202608) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1202608) ec97860_2686_1_869) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1202608) ec97860_2686_1_869 ec97860_2686_1_94 (ec97860_2686_1_2023 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2046 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_833 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2047 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_833 d) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2048 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2049 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 221360928884514619532) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 221360928884514619532) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 221360928884514619532) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) d t :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2050 :
    Nat :=
  Nat.add ec97860_2686_1_1784 ec97860_2686_1_1940

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2051 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2054 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2055 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2056 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add k l) Bool.false :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2057 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add k l) Bool.true :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2062 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 3236) ec97860_2686_1_364 ec97860_2686_1_1235) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_364 (nat_lit 1)) :=
  ec97860_2686_1_1340 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec97860_2686_1_2008

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2063 :
    Nat :=
  Nat.add ec97860_2686_1_1872 ec97860_2686_1_1900

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2064 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_212 (nat_lit 1)) :=
  fun (n : Real) ↦ ec97860_2686_1_1572 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8456444)) (ec97860_2686_1_1998 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2065 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_196 (nat_lit 1)) :=
  fun (n : Real) ↦ ec97860_2686_1_1575 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573833472)) (ec97860_2686_1_1999 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2070 :
    Real → (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1202608) ec97860_2686_1_932 (ec97860_2686_1_2044 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2081 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) ec97860_2686_1_160 ec97860_2686_1_927 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec97860_2686_1_160) (Nat.mul n_1 ec97860_2686_1_927) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) ec97860_2686_1_160 ec97860_2686_1_927

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2083 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_192 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1619 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)) (ec97860_2686_1_2025 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2087 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) ec97860_2686_1_28 ec97860_2686_1_469 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1626 I A C ec97860_2686_1_28 (ec97860_2686_1_204 I A C) ec97860_2686_1_469 (ec97860_2686_1_2039 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2099 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_361 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1629 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)) (ec97860_2686_1_2087 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2109 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE ec97860_2686_1_259 (ec97860_2686_1_113 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_440 ec97860_2686_1_679) Bool.false :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1331 n) ec97860_2686_1_259 (ec97860_2686_1_113 n) ec97860_2686_1_440 ec97860_2686_1_679 (ec97860_2686_1_1413 n ec97860_2686_1_160 ec97860_2686_1_398 (nat_lit 425) (ec97860_2686_1_1364 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22632)) (ec97860_2686_1_1933 n))) (ec97860_2686_1_1399 n (ec97860_2686_1_37 n) ec97860_2686_1_620 (nat_lit 128) (ec97860_2686_1_1352 n ec97860_2686_1_110 (ec97860_2686_1_37 n) (ec97860_2686_1_1122 n) (ec97860_2686_1_1362 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2113 :
    ∀ (n : Real), @LE.le.{0} Real Real.instLE ec97860_2686_1_259 ec97860_2686_1_829 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1384 n) (Nat.add ec97860_2686_1_471 ec97860_2686_1_694) Bool.false :=
  fun (n : Real) ↦ ec97860_2686_1_1447 n ec97860_2686_1_259 ec97860_2686_1_829 ec97860_2686_1_471 ec97860_2686_1_694 (ec97860_2686_1_1449 n ec97860_2686_1_160 ec97860_2686_1_323 (nat_lit 425) (ec97860_2686_1_1397 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec97860_2686_1_1910 n))) (ec97860_2686_1_1423 n ec97860_2686_1_790 ec97860_2686_1_625 (nat_lit 128) (ec97860_2686_1_1406 n ec97860_2686_1_136 ec97860_2686_1_790 (ec97860_2686_1_759 n) (ec97860_2686_1_1395 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2116 :
    @LE.le.{0} Real Real.instLE ec97860_2686_1_259 ec97860_2686_1_168 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass ec97860_2686_1_1421 (Nat.add ec97860_2686_1_471 ec97860_2686_1_570) Bool.false :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec97860_2686_1_1421 ec97860_2686_1_259 ec97860_2686_1_168 ec97860_2686_1_471 ec97860_2686_1_570 (ec97860_2686_1_1467 ec97860_2686_1_160 ec97860_2686_1_323 (nat_lit 425) (ec97860_2686_1_1439 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec97860_2686_1_1919)) (ec97860_2686_1_1462 ec97860_2686_1_94 ec97860_2686_1_453 (nat_lit 128) (ec97860_2686_1_1424 ec97860_2686_1_18 ec97860_2686_1_94 ec97860_2686_1_448 ec97860_2686_1_1857))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2117 :
    OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 ec97860_2686_1_1285) ec97860_2686_1_1326 Bool.false → @LE.le.{0} Real Real.instLE ec97860_2686_1_259 ec97860_2686_1_829 :=
  ec97860_2686_1_381 ec97860_2686_1_1285 ec97860_2686_1_1326 ec97860_2686_1_259 ec97860_2686_1_829 ec97860_2686_1_548 ec97860_2686_1_672 (ec97860_2686_1_1462 ec97860_2686_1_160 ec97860_2686_1_316 (nat_lit 425) (ec97860_2686_1_1424 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec97860_2686_1_1919)) (ec97860_2686_1_1467 ec97860_2686_1_790 ec97860_2686_1_602 (nat_lit 128) (ec97860_2686_1_1439 ec97860_2686_1_136 ec97860_2686_1_790 ec97860_2686_1_779 ec97860_2686_1_1458)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2118 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_797 (ec97860_2686_1_1909 n I A ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_797 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1909 n I A ec_h2 C) (ec97860_2686_1_1964 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2119 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2724) ec97860_2686_1_231 (ec97860_2686_1_1278 n)) ec97860_2686_1_1410 Bool.false → @LE.le.{0} Real Real.instLE ec97860_2686_1_259 (ec97860_2686_1_113 n) :=
  fun (n : Real) ↦ ec97860_2686_1_381 (ec97860_2686_1_1278 n) ec97860_2686_1_1410 ec97860_2686_1_259 (ec97860_2686_1_113 n) ec97860_2686_1_548 ec97860_2686_1_589 (ec97860_2686_1_1423 n ec97860_2686_1_160 ec97860_2686_1_316 (nat_lit 425) (ec97860_2686_1_1406 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec97860_2686_1_1910 n))) (ec97860_2686_1_1449 n (ec97860_2686_1_37 n) ec97860_2686_1_466 (nat_lit 128) (ec97860_2686_1_1397 n ec97860_2686_1_18 (ec97860_2686_1_37 n) ec97860_2686_1_448 (ec97860_2686_1_1853 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2126 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n)) (Nat.add ec97860_2686_1_992 ec97860_2686_1_1000) Bool.false → @LE.le.{0} Real Real.instLE ec97860_2686_1_244 (ec97860_2686_1_802 n) :=
  fun (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 22632) ec97860_2686_1_202 (ec97860_2686_1_1259 n) (Nat.add ec97860_2686_1_992 ec97860_2686_1_1000) ec97860_2686_1_244 (ec97860_2686_1_802 n) (Nat.mul (nat_lit 2125) ec97860_2686_1_368) (Nat.mul (nat_lit 64) ec97860_2686_1_522) (ec97860_2686_1_1399 n ec97860_2686_1_160 ec97860_2686_1_368 (nat_lit 2125) (ec97860_2686_1_1352 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22632)) (ec97860_2686_1_1933 n))) (ec97860_2686_1_1413 n (ec97860_2686_1_766 n) ec97860_2686_1_522 (nat_lit 64) (ec97860_2686_1_1364 n ec97860_2686_1_12 (ec97860_2686_1_766 n) ec97860_2686_1_525 (ec97860_2686_1_1847 n))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2128 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_789 (ec97860_2686_1_1930 n I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_789 ec97860_2686_1_790 (ec97860_2686_1_1930 n I A C) (ec97860_2686_1_2005 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2130 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_762 (ec97860_2686_1_1939 I A ec_h0 ec_h2 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2027 I A ec_h0 ec_h2 C ec97860_2686_1_762 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1939 I A ec_h0 ec_h2 C) (ec97860_2686_1_2028 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2133 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_794 (ec97860_2686_1_1954 n I A ec_h0 ec_h2 C) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_794 (ec97860_2686_1_1283 I A ec_h0 ec_h2) (ec97860_2686_1_1954 n I A ec_h0 ec_h2 C) (ec97860_2686_1_2051 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2135 :
    @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_757 :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 44) ec97860_2686_1_130 ec97860_2686_1_1101 (Nat.add ec97860_2686_1_562 ec97860_2686_1_748) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_757 (nat_lit 0) (ec97860_2686_1_175 ec97860_2686_1_69) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP ec97860_2686_1_1216) (ec97860_2686_1_1218 ec97860_2686_1_69 ec97860_2686_1_757 ec97860_2686_1_544 ec97860_2686_1_1219) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1216 ec97860_2686_1_562 ec97860_2686_1_748 Bool.true Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1216 ec97860_2686_1_343 Bool.true (nat_lit 9) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT ec97860_2686_1_1216 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 (nat_lit 0) ec97860_2686_1_195 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM ec97860_2686_1_1216) (ec97860_2686_1_1215 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec97860_2686_1_1789) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec97860_2686_1_1216 ec97860_2686_1_262 ec97860_2686_1_757 ec97860_2686_1_399 ec97860_2686_1_373 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM ec97860_2686_1_1216 ec97860_2686_1_160 ec97860_2686_1_205 (nat_lit 10) (ec97860_2686_1_1218 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 44)) ec97860_2686_1_1789)) (ec97860_2686_1_1215 ec97860_2686_1_69 ec97860_2686_1_757 ec97860_2686_1_544 ec97860_2686_1_1219) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec97860_2686_1_757 ec97860_2686_1_160 Bool.false (nat_lit 10) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat (nat_lit 10)))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2136 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true ec97860_2686_1_757) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true ec97860_2686_1_757 n (ec97860_2686_1_1096 n c H I A ec_h0 ec_h2 C h) ec97860_2686_1_2135

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2137 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) n ec97860_2686_1_139) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ (ec97860_2686_1_551 n).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_757 n ec97860_2686_1_2135 (ec97860_2686_1_1096 n c H I A ec_h0 ec_h2 C h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2138 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_743 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.L Bool.true (ec97860_2686_1_204 I A C)) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.liftLe Bool.true (ec97860_2686_1_743 n) (ec97860_2686_1_204 I A C) (ec97860_2686_1_1099 n c H I A ec_h0 ec_h2 C h) (ec97860_2686_1_2137 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2139 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (@HPow.hPow.{0, 0, 0} Real Nat Real (@instHPow.{0, 0} Real Nat (@NPow.toPow.{0} Real (@Monoid.toNPow.{0} Real Real.instMonoid))) (ec97860_2686_1_204 I A C) ec97860_2686_1_145) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ (ec97860_2686_1_740 I A C).1 (OAI.NumberTheory.Transcendence.Arith.Scl.chainSW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec97860_2686_1_743 n) (ec97860_2686_1_204 I A C) (ec97860_2686_1_2137 n c H I A ec_h0 ec_h2 C h) (ec97860_2686_1_1099 n c H I A ec_h0 ec_h2 C h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2140 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_749 (ec97860_2686_1_1884 n A ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_749 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1884 n A ec_h2) (ec97860_2686_1_2118 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2143 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)) (ec97860_2686_1_396 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_823 ec97860_2686_1_750) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2004 n I A C ec97860_2686_1_750 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1902 n I A C) (ec97860_2686_1_2128 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2144 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_750 (ec97860_2686_1_1902 n I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_750 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1902 n I A C) (ec97860_2686_1_2128 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2145 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_718 (ec97860_2686_1_1901 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2027 I A ec_h0 ec_h2 C ec97860_2686_1_718 (ec97860_2686_1_842 I A C) (ec97860_2686_1_1901 I A ec_h0 ec_h2) (ec97860_2686_1_2130 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2147 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_752 (ec97860_2686_1_1908 n I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_752 (ec97860_2686_1_842 I A C) (ec97860_2686_1_1908 n I A ec_h0 ec_h2) (ec97860_2686_1_2133 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2148 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1384 n) (Nat.mul (Nat.succ (nat_lit 127)) ec97860_2686_1_855) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1384 n) ec97860_2686_1_855 Bool.false (nat_lit 127) (ec97860_2686_1_1447 n ec97860_2686_1_790 (ec97860_2686_1_37 n) ec97860_2686_1_602 ec97860_2686_1_453 (ec97860_2686_1_1397 n ec97860_2686_1_136 ec97860_2686_1_790 (ec97860_2686_1_759 n) (ec97860_2686_1_1395 n)) (ec97860_2686_1_1406 n ec97860_2686_1_18 (ec97860_2686_1_37 n) ec97860_2686_1_448 (ec97860_2686_1_1853 n)) (ec97860_2686_1_2136 n c H I A ec_h0 ec_h2 C h))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2149 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_737 (ec97860_2686_1_1849 n A ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_737 ec97860_2686_1_94 (ec97860_2686_1_1849 n A ec_h2) (ec97860_2686_1_2140 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2154 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_736 (ec97860_2686_1_1864 n I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_736 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1864 n I A C) (ec97860_2686_1_2144 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2155 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_698 (ec97860_2686_1_1888 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2027 I A ec_h0 ec_h2 C ec97860_2686_1_698 (ec97860_2686_1_157 A ec_h2) (ec97860_2686_1_1888 I A ec_h0 ec_h2) (ec97860_2686_1_2145 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2156 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C)) (ec97860_2686_1_37 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836 ec97860_2686_1_696) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1962 n I A ec_h2 C ec97860_2686_1_696 (ec97860_2686_1_37 n) (ec97860_2686_1_1816 n A ec_h2) (ec97860_2686_1_2149 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2157 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_696 (ec97860_2686_1_1816 n A ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_696 (ec97860_2686_1_37 n) (ec97860_2686_1_1816 n A ec_h2) (ec97860_2686_1_2149 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2158 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_717 (ec97860_2686_1_1899 n I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_717 (ec97860_2686_1_157 A ec_h2) (ec97860_2686_1_1899 n I A ec_h0 ec_h2) (ec97860_2686_1_2147 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2163 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_681 (ec97860_2686_1_1823 n I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_681 (ec97860_2686_1_37 n) (ec97860_2686_1_1823 n I A C) (ec97860_2686_1_2154 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2165 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_609 (ec97860_2686_1_1741 A ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_609 (ec97860_2686_1_766 n) (ec97860_2686_1_1741 A ec_h2) (ec97860_2686_1_2157 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2166 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_590 (ec97860_2686_1_1862 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2027 I A ec_h0 ec_h2 C ec97860_2686_1_590 (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_1862 I A ec_h0 ec_h2) (ec97860_2686_1_2155 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2170 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_682 (ec97860_2686_1_1881 n I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_682 (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_1881 n I A ec_h0 ec_h2) (ec97860_2686_1_2158 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2171 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_569 (ec97860_2686_1_1768 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_569 (ec97860_2686_1_766 n) (ec97860_2686_1_1768 I A C) (ec97860_2686_1_2163 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2172 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_431 ec97860_2686_1_1650 :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_431 (ec97860_2686_1_287 A ec_h2) ec97860_2686_1_1650 (ec97860_2686_1_2165 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2174 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_501 (ec97860_2686_1_1806 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2027 I A ec_h0 ec_h2 C ec97860_2686_1_501 (ec97860_2686_1_751 I A ec_h0 ec_h2) (ec97860_2686_1_1806 I A ec_h0 ec_h2) (ec97860_2686_1_2166 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2177 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_434 (ec97860_2686_1_1721 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_434 ec97860_2686_1_83 (ec97860_2686_1_1721 I A C) (ec97860_2686_1_2171 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2179 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C) ec97860_2686_1_370 ec97860_2686_1_1284 :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1961 n I A ec_h2 C ec97860_2686_1_370 ec97860_2686_1_783 ec97860_2686_1_1284 (ec97860_2686_1_2172 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2180 :
    ∀ (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2414064) ec97860_2686_1_836 (ec97860_2686_1_1947 n I A ec_h2 C)) ec97860_2686_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_836 ec97860_2686_1_370) :=
  fun (n : Real) (I A : Type) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1962 n I A ec_h2 C ec97860_2686_1_370 ec97860_2686_1_783 ec97860_2686_1_1284 (ec97860_2686_1_2172 n I A ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2181 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_595 (ec97860_2686_1_1861 I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_595 n (ec97860_2686_1_1861 I A ec_h0 ec_h2) (ec97860_2686_1_2170 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2186 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_337 (ec97860_2686_1_1742 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2027 I A ec_h0 ec_h2 C ec97860_2686_1_337 (ec97860_2686_1_709 I A ec_h0 ec_h2) (ec97860_2686_1_1742 I A ec_h0 ec_h2) (ec97860_2686_1_2174 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2188 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_783) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_823 ec97860_2686_1_331) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2009 n I A C ec97860_2686_1_331 ec97860_2686_1_783 (ec97860_2686_1_1513 I A C) (ec97860_2686_1_2177 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2189 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_331 (ec97860_2686_1_1513 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_331 ec97860_2686_1_783 (ec97860_2686_1_1513 I A C) (ec97860_2686_1_2177 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2190 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)) ec97860_2686_1_783 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_823 ec97860_2686_1_331) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2004 n I A C ec97860_2686_1_331 ec97860_2686_1_783 (ec97860_2686_1_1513 I A C) (ec97860_2686_1_2177 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2196 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_463 (ec97860_2686_1_1807 I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_463 (ec97860_2686_1_751 I A ec_h0 ec_h2) (ec97860_2686_1_1807 I A ec_h0 ec_h2) (ec97860_2686_1_2181 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2198 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_191 (ec97860_2686_1_1546 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2027 I A ec_h0 ec_h2 C ec97860_2686_1_191 (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_1546 I A ec_h0 ec_h2) (ec97860_2686_1_2186 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2199 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_211 (ec97860_2686_1_1287 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_211 ec97860_2686_1_85 (ec97860_2686_1_1287 I A C) (ec97860_2686_1_2189 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2204 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_403 (ec97860_2686_1_1743 I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_403 (ec97860_2686_1_709 I A ec_h0 ec_h2) (ec97860_2686_1_1743 I A ec_h0 ec_h2) (ec97860_2686_1_2196 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2206 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_127 (ec97860_2686_1_1135 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_127 ec97860_2686_1_94 (ec97860_2686_1_1135 I A C) (ec97860_2686_1_2199 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2207 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_148 (ec97860_2686_1_1321 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2027 I A ec_h0 ec_h2 C ec97860_2686_1_148 ec97860_2686_1_283 (ec97860_2686_1_1321 I A ec_h0 ec_h2) (ec97860_2686_1_2198 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2213 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) ec97860_2686_1_61 (ec97860_2686_1_894 I A C) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2011 n I A C ec97860_2686_1_61 ec97860_2686_1_160 (ec97860_2686_1_894 I A C) (ec97860_2686_1_2206 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2214 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C) ec97860_2686_1_1 (ec97860_2686_1_1208 I A ec_h0 ec_h2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2027 I A ec_h0 ec_h2 C ec97860_2686_1_1 ec97860_2686_1_160 (ec97860_2686_1_1208 I A ec_h0 ec_h2) (ec97860_2686_1_2207 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2215 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_784 ec97860_2686_1_1) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2029 I A ec_h0 ec_h2 C ec97860_2686_1_1 ec97860_2686_1_160 (ec97860_2686_1_1208 I A ec_h0 ec_h2) (ec97860_2686_1_2207 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2216 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_221 (ec97860_2686_1_1544 I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_221 (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_1544 I A ec_h0 ec_h2) (ec97860_2686_1_2204 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2217 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 73786976294838206596) ec97860_2686_1_784 (ec97860_2686_1_2022 I A ec_h0 ec_h2 C)) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_784 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2029 I A ec_h0 ec_h2 C (nat_lit 1) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 73786976294838206596)) (ec97860_2686_1_2214 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2220 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_123 (ec97860_2686_1_1314 I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_123 ec97860_2686_1_283 (ec97860_2686_1_1314 I A ec_h0 ec_h2) (ec97860_2686_1_2216 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2222 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) ec97860_2686_1_14 (ec97860_2686_1_1192 I A ec_h0 ec_h2) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2049 n I A ec_h0 ec_h2 C ec97860_2686_1_14 ec97860_2686_1_160 (ec97860_2686_1_1192 I A ec_h0 ec_h2) (ec97860_2686_1_2220 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2223 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) ec97860_2686_1_160 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_833 ec97860_2686_1_14) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2046 n I A ec_h0 ec_h2 C ec97860_2686_1_14 ec97860_2686_1_160 (ec97860_2686_1_1192 I A ec_h0 ec_h2) (ec97860_2686_1_2220 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2224 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_833 (nat_lit 1)) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2046 n I A ec_h0 ec_h2 C (nat_lit 1) (ec97860_2686_1_1123 I A ec_h0 ec_h2) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 221360928884514619532)) (ec97860_2686_1_2222 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2246 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT ec97860_2686_1_296 (ec97860_2686_1_1123 I A ec_h0 ec_h2) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_919 ec97860_2686_1_830) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2032 I A ec_h0 ec_h2 C ec97860_2686_1_296 (ec97860_2686_1_1123 I A ec_h0 ec_h2) ec97860_2686_1_919 ec97860_2686_1_830 (ec97860_2686_1_2035 I A ec_h0 ec_h2 C ec97860_2686_1_160 ec97860_2686_1_885 (nat_lit 18446744073709551616) (ec97860_2686_1_2031 I A ec_h0 ec_h2 C ec97860_2686_1_1 ec97860_2686_1_160 (ec97860_2686_1_1208 I A ec_h0 ec_h2) (ec97860_2686_1_2207 I A ec_h0 ec_h2 C))) (ec97860_2686_1_2217 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2253 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_835 I A ec_h0 ec_h2) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_974 ec97860_2686_1_1554) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2037 I A ec_h0 ec_h2 C (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_835 I A ec_h0 ec_h2) ec97860_2686_1_974 ec97860_2686_1_1554 (ec97860_2686_1_2031 I A ec_h0 ec_h2 C ec97860_2686_1_191 (ec97860_2686_1_895 I A ec_h0 ec_h2) (ec97860_2686_1_1546 I A ec_h0 ec_h2) (ec97860_2686_1_2186 I A ec_h0 ec_h2 C)) (ec97860_2686_1_2034 I A ec_h0 ec_h2 C (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_709 I A ec_h0 ec_h2) ec97860_2686_1_1098 ec97860_2686_1_1027 (ec97860_2686_1_2029 I A ec_h0 ec_h2 C ec97860_2686_1_590 (ec97860_2686_1_165 I ec_h0) (ec97860_2686_1_1862 I A ec_h0 ec_h2) (ec97860_2686_1_2155 I A ec_h0 ec_h2 C)) (ec97860_2686_1_2029 I A ec_h0 ec_h2 C ec97860_2686_1_337 (ec97860_2686_1_709 I A ec_h0 ec_h2) (ec97860_2686_1_1742 I A ec_h0 ec_h2) (ec97860_2686_1_2174 I A ec_h0 ec_h2 C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2254 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_974 ec97860_2686_1_1554) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2253 I A ec_h0 ec_h2 C (ec97860_2686_1_728 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2255 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1712 ec97860_2686_1_1638) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2014 n I A C ec97860_2686_1_1712 ec97860_2686_1_1638 Bool.false Bool.false (ec97860_2686_1_2019 n I A C ec97860_2686_1_1703 Bool.false (nat_lit 127) (ec97860_2686_1_2016 n I A C (ec97860_2686_1_454 I A C) (ec97860_2686_1_897 I A C) ec97860_2686_1_1250 ec97860_2686_1_1198 (ec97860_2686_1_2017 n I A C (ec97860_2686_1_396 I A C) ec97860_2686_1_1227 (nat_lit 20) (ec97860_2686_1_2009 n I A C ec97860_2686_1_750 (ec97860_2686_1_396 I A C) (ec97860_2686_1_1902 n I A C) (ec97860_2686_1_2128 n I A C))) (ec97860_2686_1_2004 n I A C ec97860_2686_1_736 (ec97860_2686_1_897 I A C) (ec97860_2686_1_1864 n I A C) (ec97860_2686_1_2144 n I A C)) (ec97860_2686_1_746 I A C))) (ec97860_2686_1_2019 n I A C ec97860_2686_1_1606 Bool.false (nat_lit 24319) (ec97860_2686_1_2016 n I A C ec97860_2686_1_94 ec97860_2686_1_790 ec97860_2686_1_962 ec97860_2686_1_1244 (ec97860_2686_1_2009 n I A C ec97860_2686_1_127 ec97860_2686_1_94 (ec97860_2686_1_1135 I A C) (ec97860_2686_1_2199 n I A C)) (ec97860_2686_1_2004 n I A C ec97860_2686_1_789 ec97860_2686_1_790 (ec97860_2686_1_1930 n I A C) (ec97860_2686_1_2005 n I A C)) ec97860_2686_1_896))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2256 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 221360928884514619532) ec97860_2686_1_833 (Nat.add (Nat.add ec97860_2686_1_2078 ec97860_2686_1_2094) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 1) ec97860_2686_1_1127) (Nat.mul (nat_lit 10) ec97860_2686_1_927))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) (Nat.add ec97860_2686_1_2078 ec97860_2686_1_2094) Bool.true → @LT.lt.{0} Real Real.instLT ec97860_2686_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) n) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_2078 ec97860_2686_1_2094) ec97860_2686_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) n) (Nat.mul (nat_lit 10) ec97860_2686_1_927) (Nat.mul (nat_lit 1) ec97860_2686_1_1127) (ec97860_2686_1_2081 n I A ec_h0 ec_h2 C (nat_lit 10) (ec97860_2686_1_2223 n I A ec_h0 ec_h2 C)) (ec97860_2686_1_2054 n I A ec_h0 ec_h2 C n ec97860_2686_1_1127 (nat_lit 1) (ec97860_2686_1_2047 n I A ec_h0 ec_h2 C ec97860_2686_1_595 n (ec97860_2686_1_1861 I A ec_h0 ec_h2) (ec97860_2686_1_2170 n I A ec_h0 ec_h2 C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2257 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 221360928884514619532) ec97860_2686_1_833 (Nat.add (Nat.add ec97860_2686_1_2078 ec97860_2686_1_2094) (Nat.mul (Nat.succ (nat_lit 7)) (Nat.add (Nat.mul (nat_lit 1) ec97860_2686_1_1127) (Nat.mul (nat_lit 10) ec97860_2686_1_927))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) (Nat.add ec97860_2686_1_2078 ec97860_2686_1_2094) Bool.true → @LT.lt.{0} Real Real.instLT ec97860_2686_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) n) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2256 n I A ec_h0 ec_h2 C (nat_lit 7)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2258 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 221360928884514619532) ec97860_2686_1_833 (ec97860_2686_1_2033 n I A ec_h0 ec_h2 C)) (Nat.add ec97860_2686_1_2078 ec97860_2686_1_2094) Bool.true → @LT.lt.{0} Real Real.instLT ec97860_2686_1_262 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) n) :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2257 n I A ec_h0 ec_h2 C (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2262 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1384 n) (Nat.add ec97860_2686_1_913 ec97860_2686_1_955) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1782 n (ec97860_2686_1_2113 n (ec97860_2686_1_2117 (ec97860_2686_1_1781 (ec97860_2686_1_2116 (ec97860_2686_1_432 ec97860_2686_1_1235 (Nat.add ec97860_2686_1_986 ec97860_2686_1_1697) ec97860_2686_1_259 ec97860_2686_1_168 ec97860_2686_1_579 (Nat.mul (nat_lit 128) ec97860_2686_1_615) (ec97860_2686_1_1402 ec97860_2686_1_160 ec97860_2686_1_508 (nat_lit 425) (ec97860_2686_1_1370 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec97860_2686_1_2008)) (ec97860_2686_1_1400 ec97860_2686_1_94 ec97860_2686_1_615 (nat_lit 128) (ec97860_2686_1_1340 ec97860_2686_1_51 ec97860_2686_1_94 ec97860_2686_1_509 ec97860_2686_1_1921)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec97860_2686_1_1411 ec97860_2686_1_986 ec97860_2686_1_1697 Bool.false Bool.false (ec97860_2686_1_1387 ec97860_2686_1_915 Bool.false (nat_lit 127) (ec97860_2686_1_1394 ec97860_2686_1_160 ec97860_2686_1_85 ec97860_2686_1_523 ec97860_2686_1_676 ec97860_2686_1_2062 (ec97860_2686_1_1370 ec97860_2686_1_103 ec97860_2686_1_85 ec97860_2686_1_774 ec97860_2686_1_1834) ec97860_2686_1_1798)) (ec97860_2686_1_1411 ec97860_2686_1_1071 ec97860_2686_1_1315 Bool.false Bool.false (ec97860_2686_1_1394 ec97860_2686_1_280 ec97860_2686_1_177 ec97860_2686_1_591 ec97860_2686_1_761 (ec97860_2686_1_1400 ec97860_2686_1_160 ec97860_2686_1_523 (nat_lit 297) ec97860_2686_1_2062) (ec97860_2686_1_1402 ec97860_2686_1_83 ec97860_2686_1_739 (nat_lit 128) (ec97860_2686_1_1370 ec97860_2686_1_182 ec97860_2686_1_83 ec97860_2686_1_1009 ec97860_2686_1_1339)) (ec97860_2686_1_375 ec97860_2686_1_1289 (Nat.add ec97860_2686_1_847 ec97860_2686_1_972) ec97860_2686_1_280 ec97860_2686_1_177 ec97860_2686_1_475 (Nat.mul (nat_lit 128) ec97860_2686_1_594) (ec97860_2686_1_1465 ec97860_2686_1_160 ec97860_2686_1_406 (nat_lit 297) (ec97860_2686_1_1455 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec97860_2686_1_1942)) (ec97860_2686_1_1475 ec97860_2686_1_83 ec97860_2686_1_594 (nat_lit 128) (ec97860_2686_1_1427 ec97860_2686_1_105 ec97860_2686_1_83 ec97860_2686_1_1131 ec97860_2686_1_1452)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec97860_2686_1_1457 ec97860_2686_1_847 ec97860_2686_1_972 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec97860_2686_1_1457 ec97860_2686_1_788 Bool.false (nat_lit 593) (ec97860_2686_1_1461 ec97860_2686_1_160 ec97860_2686_1_783 ec97860_2686_1_386 ec97860_2686_1_519 (ec97860_2686_1_1427 (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec97860_2686_1_1942) (ec97860_2686_1_1455 ec97860_2686_1_56 ec97860_2686_1_783 ec97860_2686_1_459 ec97860_2686_1_1856) ec97860_2686_1_1494)) (ec97860_2686_1_1461 ec97860_2686_1_816 ec97860_2686_1_169 ec97860_2686_1_641 ec97860_2686_1_699 (ec97860_2686_1_1475 ec97860_2686_1_783 ec97860_2686_1_460 (nat_lit 594) (ec97860_2686_1_1427 ec97860_2686_1_56 ec97860_2686_1_783 ec97860_2686_1_459 ec97860_2686_1_1856)) (ec97860_2686_1_1465 ec97860_2686_1_83 ec97860_2686_1_640 (nat_lit 256) (ec97860_2686_1_1455 ec97860_2686_1_105 ec97860_2686_1_83 ec97860_2686_1_1131 ec97860_2686_1_1452)) ec97860_2686_1_563)))) (ec97860_2686_1_1387 ec97860_2686_1_1293 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec97860_2686_1_1357 ec97860_2686_1_511 ec97860_2686_1_94 ec97860_2686_1_1088 ec97860_2686_1_643 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec97860_2686_1_1357 ec97860_2686_1_178 ec97860_2686_1_83 ec97860_2686_1_713 ec97860_2686_1_730 (ec97860_2686_1_1400 ec97860_2686_1_85 ec97860_2686_1_656 (nat_lit 1) (ec97860_2686_1_1340 ec97860_2686_1_103 ec97860_2686_1_85 ec97860_2686_1_774 ec97860_2686_1_1834)) (ec97860_2686_1_1340 ec97860_2686_1_182 ec97860_2686_1_83 ec97860_2686_1_1009 ec97860_2686_1_1339)) (ec97860_2686_1_1370 ec97860_2686_1_51 ec97860_2686_1_94 ec97860_2686_1_509 ec97860_2686_1_1921) ec97860_2686_1_559)))))) ec97860_2686_1_2104))) (ec97860_2686_1_2148 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2264 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LE.le.{0} Real Real.instLE (ec97860_2686_1_799 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_396 I A C) ec97860_2686_1_819) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_863 ec97860_2686_1_1646) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2013 n I A C (ec97860_2686_1_799 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_396 I A C) ec97860_2686_1_819) ec97860_2686_1_863 ec97860_2686_1_1646 (ec97860_2686_1_2009 n I A C (nat_lit 1) (ec97860_2686_1_799 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1152880)) (ec97860_2686_1_2213 n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_2686_1_2007 n I A C) (ec97860_2686_1_396 I A C) ec97860_2686_1_819 ec97860_2686_1_1229 ec97860_2686_1_1090 (ec97860_2686_1_2143 n I A C) (ec97860_2686_1_2018 n I A C ec97860_2686_1_783 ec97860_2686_1_1067 (nat_lit 1) (ec97860_2686_1_2190 n I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2269 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.mul (Nat.succ (nat_lit 3)) ec97860_2686_1_1731) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2038 I A ec_h0 ec_h2 C ec97860_2686_1_1731 Bool.false (nat_lit 3) (ec97860_2686_1_2254 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2283 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) ec97860_2686_1_1562 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1739 ec97860_2686_1_1562) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2036 I A ec_h0 ec_h2 C ec97860_2686_1_1739 ec97860_2686_1_1562 Bool.false Bool.false (ec97860_2686_1_2269 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2287 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_259 (ec97860_2686_1_113 n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2119 n (ec97860_2686_1_2262 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2297 :
    ∀ (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @LT.lt.{0} Real Real.instLT ec97860_2686_1_296 (ec97860_2686_1_1123 I A ec_h0 ec_h2) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2048 n I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_969 ec97860_2686_1_862) Bool.true :=
  fun (n : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2057 n I A ec_h0 ec_h2 C ec97860_2686_1_296 (ec97860_2686_1_1123 I A ec_h0 ec_h2) ec97860_2686_1_969 ec97860_2686_1_862 (ec97860_2686_1_2054 n I A ec_h0 ec_h2 C ec97860_2686_1_160 ec97860_2686_1_936 (nat_lit 18446744073709551616) (ec97860_2686_1_2047 n I A ec_h0 ec_h2 C ec97860_2686_1_14 ec97860_2686_1_160 (ec97860_2686_1_1192 I A ec_h0 ec_h2) (ec97860_2686_1_2220 n I A ec_h0 ec_h2 C))) (ec97860_2686_1_2224 n I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2303 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @Eq.{1} Real ec97860_2686_1_94 ec97860_2686_1_511 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1569 ec97860_2686_1_958) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2016 n I A C ec97860_2686_1_511 ec97860_2686_1_94 ec97860_2686_1_1569 ec97860_2686_1_958 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec97860_2686_1_2007 n I A C) ec97860_2686_1_178 ec97860_2686_1_83 ec97860_2686_1_1056 ec97860_2686_1_1092 (ec97860_2686_1_2017 n I A C ec97860_2686_1_85 ec97860_2686_1_1020 (nat_lit 1) (ec97860_2686_1_2009 n I A C ec97860_2686_1_211 ec97860_2686_1_85 (ec97860_2686_1_1287 I A C) (ec97860_2686_1_2189 n I A C))) (ec97860_2686_1_2009 n I A C ec97860_2686_1_434 ec97860_2686_1_83 (ec97860_2686_1_1721 I A C) (ec97860_2686_1_2171 n I A C))) (ec97860_2686_1_2004 n I A C ec97860_2686_1_127 ec97860_2686_1_94 (ec97860_2686_1_1135 I A C) (ec97860_2686_1_2199 n I A C))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2305 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1569 ec97860_2686_1_958) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2303 n I A C ec97860_2686_1_559

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2307 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) (Nat.add ec97860_2686_1_527 ec97860_2686_1_663) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1351 n) ec97860_2686_1_259 (ec97860_2686_1_113 n) ec97860_2686_1_527 ec97860_2686_1_663 (ec97860_2686_1_1409 n ec97860_2686_1_160 ec97860_2686_1_393 (nat_lit 425) (ec97860_2686_1_1358 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 741605376)) (ec97860_2686_1_1932 n))) (ec97860_2686_1_1382 n (ec97860_2686_1_37 n) ec97860_2686_1_635 (nat_lit 128) (ec97860_2686_1_1368 n ec97860_2686_1_102 (ec97860_2686_1_37 n) (ec97860_2686_1_1125 n) (ec97860_2686_1_1336 n))) (ec97860_2686_1_2287 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2308 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_440 ec97860_2686_1_679) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2109 n (ec97860_2686_1_2287 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2312 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) (Nat.mul (Nat.succ (nat_lit 327679)) ec97860_2686_1_908) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1377 n ec97860_2686_1_908 Bool.false (nat_lit 327679) (ec97860_2686_1_2307 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2313 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.mul (Nat.succ (nat_lit 9)) ec97860_2686_1_924) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1682 n (ec97860_2686_1_2308 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2319 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) ec97860_2686_1_941 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1351 n) (Nat.add ec97860_2686_1_997 ec97860_2686_1_941) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1405 n ec97860_2686_1_997 ec97860_2686_1_941 Bool.false Bool.true (ec97860_2686_1_2312 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2320 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) ec97860_2686_1_1000 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_992 ec97860_2686_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1797 n (ec97860_2686_1_2313 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2324 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.mul (Nat.succ (nat_lit 24319)) ec97860_2686_1_1735) Bool.false :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2019 n I A C ec97860_2686_1_1735 Bool.false (nat_lit 24319) (ec97860_2686_1_2305 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2333 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1331 n) (Nat.add ec97860_2686_1_992 ec97860_2686_1_1000) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2320 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2107 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2334 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) ec97860_2686_1_1850 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1746 ec97860_2686_1_1850) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2014 n I A C ec97860_2686_1_1746 ec97860_2686_1_1850 Bool.false Bool.false (ec97860_2686_1_2324 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2346 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1564 ec97860_2686_1_1706) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2014 n I A C ec97860_2686_1_1564 ec97860_2686_1_1706 Bool.false Bool.false (ec97860_2686_1_2019 n I A C ec97860_2686_1_1537 Bool.false (nat_lit 24319) (ec97860_2686_1_2016 n I A C ec97860_2686_1_783 ec97860_2686_1_85 ec97860_2686_1_1063 ec97860_2686_1_1023 (ec97860_2686_1_2188 n I A C) (ec97860_2686_1_2004 n I A C ec97860_2686_1_211 ec97860_2686_1_85 (ec97860_2686_1_1287 I A C) (ec97860_2686_1_2189 n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec97860_2686_1_2019 n I A C ec97860_2686_1_1683 Bool.false (nat_lit 24319) (ec97860_2686_1_2013 n I A C ec97860_2686_1_790 (ec97860_2686_1_37 n) ec97860_2686_1_1257 ec97860_2686_1_1162 (ec97860_2686_1_2009 n I A C ec97860_2686_1_789 ec97860_2686_1_790 (ec97860_2686_1_1930 n I A C) (ec97860_2686_1_2005 n I A C)) (ec97860_2686_1_2004 n I A C ec97860_2686_1_681 (ec97860_2686_1_37 n) (ec97860_2686_1_1823 n I A C) (ec97860_2686_1_2154 n I A C)) (ec97860_2686_1_2136 n c H I A ec_h0 ec_h2 C h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2354 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_244 (ec97860_2686_1_802 n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2126 n (ec97860_2686_1_2333 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2361 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1036 ec97860_2686_1_1534) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2014 n I A C ec97860_2686_1_1036 ec97860_2686_1_1534 Bool.true Bool.false (ec97860_2686_1_2019 n I A C ec97860_2686_1_963 Bool.true (nat_lit 80621) (ec97860_2686_1_2015 n I A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 (nat_lit 0) ec97860_2686_1_926 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_2686_1_2007 n I A C)) (ec97860_2686_1_2004 n I A C ec97860_2686_1_61 ec97860_2686_1_160 (ec97860_2686_1_894 I A C) (ec97860_2686_1_2206 n I A C)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec97860_2686_1_2019 n I A C ec97860_2686_1_1510 Bool.false (nat_lit 80621) (ec97860_2686_1_2016 n I A C ec97860_2686_1_160 ec97860_2686_1_783 ec97860_2686_1_898 ec97860_2686_1_1067 (ec97860_2686_1_2009 n I A C ec97860_2686_1_61 ec97860_2686_1_160 (ec97860_2686_1_894 I A C) (ec97860_2686_1_2206 n I A C)) (ec97860_2686_1_2190 n I A C) ec97860_2686_1_1040))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2364 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1579 n) (Nat.add ec97860_2686_1_499 ec97860_2686_1_700) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1579 n) ec97860_2686_1_244 (ec97860_2686_1_802 n) ec97860_2686_1_499 ec97860_2686_1_700 (ec97860_2686_1_1585 n ec97860_2686_1_160 ec97860_2686_1_328 (nat_lit 2125) (ec97860_2686_1_1577 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573833472)) (ec97860_2686_1_1999 n))) (ec97860_2686_1_1588 n (ec97860_2686_1_766 n) ec97860_2686_1_617 (nat_lit 64) (ec97860_2686_1_1575 n ec97860_2686_1_153 (ec97860_2686_1_766 n) (ec97860_2686_1_1077 n) (ec97860_2686_1_1583 n))) (ec97860_2686_1_2354 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2366 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1579 n) (Nat.mul (Nat.succ (nat_lit 65535)) ec97860_2686_1_910) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1587 n ec97860_2686_1_910 Bool.false (nat_lit 65535) (ec97860_2686_1_2364 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2368 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1579 n) ec97860_2686_1_1211 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1579 n) (Nat.add ec97860_2686_1_991 ec97860_2686_1_1211) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1579 n) ec97860_2686_1_991 ec97860_2686_1_1211 Bool.false Bool.true (ec97860_2686_1_2366 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2380 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1579 n) (Nat.add ec97860_2686_1_991 ec97860_2686_1_1211) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2368 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_1587 n ec97860_2686_1_1163 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1579 n) (ec97860_2686_1_803 n) (ec97860_2686_1_911 n) ec97860_2686_1_674 ec97860_2686_1_822 (ec97860_2686_1_1585 n (ec97860_2686_1_766 n) ec97860_2686_1_599 (nat_lit 65536) (ec97860_2686_1_1577 n ec97860_2686_1_153 (ec97860_2686_1_766 n) (ec97860_2686_1_1077 n) (ec97860_2686_1_1583 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_2686_1_1579 n) (ec97860_2686_1_743 n) ec97860_2686_1_248 ec97860_2686_1_537 ec97860_2686_1_507 (ec97860_2686_1_1575 n ec97860_2686_1_63 (ec97860_2686_1_743 n) ec97860_2686_1_512 (ec97860_2686_1_1896 n)) (ec97860_2686_1_1694 n (nat_lit 1048576) (ec97860_2686_1_2065 n))) (ec97860_2686_1_1003 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2386 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1661 ec97860_2686_1_1871) (Bool.or Bool.false Bool.false) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2014 n I A C ec97860_2686_1_1661 ec97860_2686_1_1871 Bool.false Bool.false (ec97860_2686_1_2019 n I A C ec97860_2686_1_1643 Bool.false (nat_lit 2431) (ec97860_2686_1_2016 n I A C (ec97860_2686_1_98 n) (ec97860_2686_1_766 n) ec97860_2686_1_1205 ec97860_2686_1_1129 (ec97860_2686_1_2017 n I A C (ec97860_2686_1_37 n) ec97860_2686_1_1175 (nat_lit 10) (ec97860_2686_1_2009 n I A C ec97860_2686_1_681 (ec97860_2686_1_37 n) (ec97860_2686_1_1823 n I A C) (ec97860_2686_1_2154 n I A C))) (ec97860_2686_1_2004 n I A C ec97860_2686_1_569 (ec97860_2686_1_766 n) (ec97860_2686_1_1768 I A C) (ec97860_2686_1_2163 n I A C)) (ec97860_2686_1_564 n))) (ec97860_2686_1_2255 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2387 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LT.lt.{0} Real Real.instLT ec97860_2686_1_278 (ec97860_2686_1_743 n) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 573833472) ec97860_2686_1_196 (ec97860_2686_1_1516 n) (Nat.add ec97860_2686_1_991 ec97860_2686_1_1211) ec97860_2686_1_278 (ec97860_2686_1_743 n) (Nat.mul (nat_lit 1127424) ec97860_2686_1_371) (ec97860_2686_1_294 ec97860_2686_1_63) (ec97860_2686_1_1694 n (nat_lit 1127424) (ec97860_2686_1_2065 n)) (ec97860_2686_1_1577 n ec97860_2686_1_63 (ec97860_2686_1_743 n) ec97860_2686_1_512 (ec97860_2686_1_1896 n)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec97860_2686_1_2380 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2389 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (ec97860_2686_1_743 n) (ec97860_2686_1_204 I A C) → @LT.lt.{0} Real Real.instLT ec97860_2686_1_278 (ec97860_2686_1_204 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec97860_2686_1_278 (ec97860_2686_1_743 n) (ec97860_2686_1_204 I A C) (ec97860_2686_1_2387 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2390 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LT.lt.{0} Real Real.instLT ec97860_2686_1_278 (ec97860_2686_1_204 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2389 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_1099 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2393 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1264 I A C) (Nat.add ec97860_2686_1_445 ec97860_2686_1_488) Bool.true :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1282 I A C ec97860_2686_1_278 (ec97860_2686_1_204 I A C) ec97860_2686_1_445 ec97860_2686_1_488 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1264 I A C) ec97860_2686_1_160 ec97860_2686_1_327 (nat_lit 1127424) (ec97860_2686_1_1268 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4509704)) (ec97860_2686_1_1894 I A C))) (ec97860_2686_1_1270 I A C ec97860_2686_1_21 (ec97860_2686_1_204 I A C) ec97860_2686_1_550 (ec97860_2686_1_1808 I A C)) (ec97860_2686_1_2390 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2394 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1264 I A C) ec97860_2686_1_653 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1264 I A C) (Nat.add ec97860_2686_1_838 ec97860_2686_1_653) (Bool.or Bool.true Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1286 I A C ec97860_2686_1_838 ec97860_2686_1_653 Bool.true Bool.true (ec97860_2686_1_2393 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2400 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1264 I A C) (Nat.add ec97860_2686_1_838 ec97860_2686_1_653) (Bool.or Bool.true Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2394 n c H I A ec_h0 ec_h2 C h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec97860_2686_1_1264 I A C) ec97860_2686_1_533 Bool.true (nat_lit 1127422) (ec97860_2686_1_1282 I A C OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 (nat_lit 0) ec97860_2686_1_372 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_2686_1_1264 I A C)) (ec97860_2686_1_1945 I A C) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2402 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1739 ec97860_2686_1_1562) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2283 I A ec_h0 ec_h2 C (ec97860_2686_1_2038 I A ec_h0 ec_h2 C ec97860_2686_1_1539 Bool.false (nat_lit 3) (ec97860_2686_1_2037 I A ec_h0 ec_h2 C (ec97860_2686_1_709 I A ec_h0 ec_h2) (ec97860_2686_1_751 I A ec_h0 ec_h2) ec97860_2686_1_1032 ec97860_2686_1_1068 (ec97860_2686_1_2031 I A ec_h0 ec_h2 C ec97860_2686_1_337 (ec97860_2686_1_709 I A ec_h0 ec_h2) (ec97860_2686_1_1742 I A ec_h0 ec_h2) (ec97860_2686_1_2174 I A ec_h0 ec_h2 C)) (ec97860_2686_1_2029 I A ec_h0 ec_h2 C ec97860_2686_1_501 (ec97860_2686_1_751 I A ec_h0 ec_h2) (ec97860_2686_1_1806 I A ec_h0 ec_h2) (ec97860_2686_1_2166 I A ec_h0 ec_h2 C)) (ec97860_2686_1_213 I A ec_h0 ec_h2)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2404 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1264 I A C) (Nat.add ec97860_2686_1_812 ec97860_2686_1_1155) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_1286 I A C ec97860_2686_1_812 ec97860_2686_1_1155 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1264 I A C) ec97860_2686_1_234 ec97860_2686_1_160 ec97860_2686_1_610 ec97860_2686_1_372 (ec97860_2686_1_1268 I A C ec97860_2686_1_147 ec97860_2686_1_234 (ec97860_2686_1_837 I A C) (ec97860_2686_1_1269 I A C)) (ec97860_2686_1_1945 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec97860_2686_1_234 ec97860_2686_1_160 ec97860_2686_1_848)) (ec97860_2686_1_2400 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2408 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) ec97860_2686_1_1900 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2030 I A ec_h0 ec_h2 C) (Nat.add ec97860_2686_1_1872 ec97860_2686_1_1900) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2036 I A ec_h0 ec_h2 C ec97860_2686_1_1872 ec97860_2686_1_1900 Bool.false Bool.true (ec97860_2686_1_2402 I A ec_h0 ec_h2 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2409 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE ec97860_2686_1_234 (ec97860_2686_1_204 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4509704) ec97860_2686_1_199 (ec97860_2686_1_1152 I A C) (Nat.add ec97860_2686_1_812 ec97860_2686_1_1155) ec97860_2686_1_234 (ec97860_2686_1_204 I A C) (ec97860_2686_1_297 ec97860_2686_1_147) (ec97860_2686_1_281 ec97860_2686_1_21) (ec97860_2686_1_1270 I A C ec97860_2686_1_147 ec97860_2686_1_234 (ec97860_2686_1_837 I A C) (ec97860_2686_1_1269 I A C)) (ec97860_2686_1_1268 I A C ec97860_2686_1_21 (ec97860_2686_1_204 I A C) ec97860_2686_1_550 (ec97860_2686_1_1808 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.true (ec97860_2686_1_2404 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2413 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1502 I A C) (Nat.add ec97860_2686_1_601 ec97860_2686_1_382) Bool.false :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1502 I A C) ec97860_2686_1_234 (ec97860_2686_1_204 I A C) ec97860_2686_1_601 ec97860_2686_1_382 (ec97860_2686_1_1489 I A C ec97860_2686_1_120 ec97860_2686_1_234 (ec97860_2686_1_1120 I A C) (ec97860_2686_1_1498 I A C)) (ec97860_2686_1_2026 I A C) (ec97860_2686_1_2409 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2418 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1502 I A C) (Nat.add ec97860_2686_1_1086 ec97860_2686_1_828) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1502 I A C) ec97860_2686_1_1086 ec97860_2686_1_828 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec97860_2686_1_1502 I A C) (ec97860_2686_1_763 I A C) (ec97860_2686_1_707 I A C) ec97860_2686_1_505 ec97860_2686_1_824 (ec97860_2686_1_1489 I A C ec97860_2686_1_50 (ec97860_2686_1_763 I A C) (ec97860_2686_1_557 I A C) (ec97860_2686_1_1873 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_2686_1_1502 I A C) (ec97860_2686_1_204 I A C) ec97860_2686_1_234 ec97860_2686_1_382 ec97860_2686_1_612 (ec97860_2686_1_2026 I A C) (ec97860_2686_1_1503 I A C ec97860_2686_1_120 ec97860_2686_1_234 (ec97860_2686_1_1120 I A C) (ec97860_2686_1_1498 I A C))) (ec97860_2686_1_420 I A C)) (ec97860_2686_1_2413 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2427 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (ec97860_2686_1_763 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec97860_2686_1_204 I A C)) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_391 (ec97860_2686_1_1309 I A C) (Nat.add ec97860_2686_1_1086 ec97860_2686_1_828) (ec97860_2686_1_763 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec97860_2686_1_204 I A C)) ec97860_2686_1_452 ec97860_2686_1_468 (ec97860_2686_1_1503 I A C ec97860_2686_1_50 (ec97860_2686_1_763 I A C) (ec97860_2686_1_557 I A C) (ec97860_2686_1_1873 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_1502 I A C) (ec97860_2686_1_204 I A C) ec97860_2686_1_315 (nat_lit 2) (ec97860_2686_1_1489 I A C (nat_lit 1) (ec97860_2686_1_204 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec97860_2686_1_1950 I A C))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec97860_2686_1_2418 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2433 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1609 ec97860_2686_1_1732) (Bool.or Bool.false Bool.true) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2014 n I A C ec97860_2686_1_1609 ec97860_2686_1_1732 Bool.false Bool.true (ec97860_2686_1_2019 n I A C ec97860_2686_1_1594 Bool.false (nat_lit 94) (ec97860_2686_1_2013 n I A C ec97860_2686_1_816 ec97860_2686_1_169 ec97860_2686_1_1095 ec97860_2686_1_1143 (ec97860_2686_1_2017 n I A C ec97860_2686_1_783 ec97860_2686_1_1063 (nat_lit 594) (ec97860_2686_1_2188 n I A C)) (ec97860_2686_1_2018 n I A C ec97860_2686_1_83 ec97860_2686_1_1111 (nat_lit 256) (ec97860_2686_1_2004 n I A C ec97860_2686_1_434 ec97860_2686_1_83 (ec97860_2686_1_1721 I A C) (ec97860_2686_1_2171 n I A C))) ec97860_2686_1_563)) (ec97860_2686_1_2361 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2435 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) ec97860_2686_1_1943 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1879 ec97860_2686_1_1943) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2014 n I A C ec97860_2686_1_1879 ec97860_2686_1_1943 Bool.true Bool.false (ec97860_2686_1_2433 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2440 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_28) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1109 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2441 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_192 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1610 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2442 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_204 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2443 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_361 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2099 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2444 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1608 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2445 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1622 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1622 I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1622 I A C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1637 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2446 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) ec97860_2686_1_192 (ec97860_2686_1_1292 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1907 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2447 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_361 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1629 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2448 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1618 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2449 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_763 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2450 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_142) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1292 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2451 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1622 I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1622 I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1622 I A C) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1639 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2452 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec97860_2686_1_160) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_192 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2083 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2453 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1628 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2454 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) ec97860_2686_1_28) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_809 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2455 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1622 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2456 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) ec97860_2686_1_142 (ec97860_2686_1_1109 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1906 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2457 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) ec97860_2686_1_142 (ec97860_2686_1_809 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2039 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2458 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_192 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1619 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2459 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 4000008) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 4000008) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 4000008) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec97860_2686_1_361 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1633 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2460 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1608 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec97860_2686_1_1608 I A C) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_1608 I A C) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1634 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2461 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → Not (@LE.le.{0} Nat instLENat ec97860_2686_1_806 (ec97860_2686_1_708 I A C)) → False :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) (h_1 : Not (@LE.le.{0} Nat instLENat ec97860_2686_1_806 (ec97860_2686_1_708 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 741605376) ec97860_2686_1_203 (ec97860_2686_1_1260 n) (Nat.add ec97860_2686_1_1478 ec97860_2686_1_1251) (ec97860_2686_1_1405 n ec97860_2686_1_1478 ec97860_2686_1_1251 Bool.true Bool.true (ec97860_2686_1_2319 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_1377 n ec97860_2686_1_883 Bool.true (nat_lit 127) (ec97860_2686_1_1381 n (ec97860_2686_1_804 n) ec97860_2686_1_261 ec97860_2686_1_645 ec97860_2686_1_449 (ec97860_2686_1_1409 n (ec97860_2686_1_766 n) ec97860_2686_1_498 (nat_lit 32768) (ec97860_2686_1_1358 n ec97860_2686_1_24 (ec97860_2686_1_766 n) ec97860_2686_1_500 (ec97860_2686_1_1846 n))) (ec97860_2686_1_1382 n ec97860_2686_1_160 ec97860_2686_1_402 (nat_lit 1024287) (ec97860_2686_1_2000 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 8456444) ec97860_2686_1_212 (ec97860_2686_1_1515 n) (Nat.add ec97860_2686_1_815 ec97860_2686_1_1173) (ec97860_2686_1_804 n) ec97860_2686_1_261 (Nat.mul (nat_lit 32768) ec97860_2686_1_571) (Nat.mul (nat_lit 1024287) ec97860_2686_1_347) (ec97860_2686_1_1589 n (ec97860_2686_1_766 n) ec97860_2686_1_571 (nat_lit 32768) (ec97860_2686_1_1572 n ec97860_2686_1_141 (ec97860_2686_1_766 n) (ec97860_2686_1_1079 n) (ec97860_2686_1_1581 n))) (ec97860_2686_1_1590 n ec97860_2686_1_160 ec97860_2686_1_347 (nat_lit 1024287) (ec97860_2686_1_1576 n (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8456444)) (ec97860_2686_1_1998 n))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_1584 n) ec97860_2686_1_815 ec97860_2686_1_1173 Bool.false Bool.true (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec97860_2686_1_1584 n) (ec97860_2686_1_743 n) ec97860_2686_1_253 ec97860_2686_1_428 ec97860_2686_1_447 (ec97860_2686_1_1576 n ec97860_2686_1_29 (ec97860_2686_1_743 n) ec97860_2686_1_547 (ec97860_2686_1_1898 n)) (ec97860_2686_1_1702 n (nat_lit 999998) (ec97860_2686_1_2064 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW (ec97860_2686_1_743 n) (ec97860_2686_1_2442 I A C) ec97860_2686_1_253 (ec97860_2686_1_1099 n c H I A ec_h0 ec_h2 C h) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4000008) ec97860_2686_1_361 (ec97860_2686_1_1540 I A C) (Nat.add ec97860_2686_1_976 ec97860_2686_1_1623) (ec97860_2686_1_2442 I A C) ec97860_2686_1_253 (ec97860_2686_1_409 ec97860_2686_1_28) (Nat.mul (nat_lit 999998) ec97860_2686_1_487) (ec97860_2686_1_2459 I A C ec97860_2686_1_28 (ec97860_2686_1_2442 I A C) ec97860_2686_1_469 (ec97860_2686_1_2457 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_2455 I A C) ec97860_2686_1_160 ec97860_2686_1_487 (nat_lit 999998) (ec97860_2686_1_2443 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec97860_2686_1_2451 I A C ec97860_2686_1_976 ec97860_2686_1_1623 Bool.false Bool.false (ec97860_2686_1_2445 I A C ec97860_2686_1_160 ec97860_2686_1_234 ec97860_2686_1_487 ec97860_2686_1_738 (ec97860_2686_1_2443 I A C) (ec97860_2686_1_2459 I A C ec97860_2686_1_192 ec97860_2686_1_234 (ec97860_2686_1_2450 I A C) (ec97860_2686_1_2453 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe ec97860_2686_1_234 ec97860_2686_1_160 ec97860_2686_1_848)) (ec97860_2686_1_2451 I A C ec97860_2686_1_970 ec97860_2686_1_1277 Bool.false Bool.false (ec97860_2686_1_2445 I A C (ec97860_2686_1_2449 I A C) ec97860_2686_1_282 ec97860_2686_1_667 ec97860_2686_1_592 (ec97860_2686_1_2447 I A C ec97860_2686_1_142 (ec97860_2686_1_2449 I A C) (ec97860_2686_1_2454 I A C) (ec97860_2686_1_2446 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_2455 I A C) ec97860_2686_1_160 ec97860_2686_1_446 (nat_lit 999999) (ec97860_2686_1_2459 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)) (ec97860_2686_1_2087 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 4000008) ec97860_2686_1_192 (ec97860_2686_1_1551 I A C) (Nat.add ec97860_2686_1_864 ec97860_2686_1_1102) (ec97860_2686_1_2449 I A C) ec97860_2686_1_282 (ec97860_2686_1_303 ec97860_2686_1_28) (Nat.mul (nat_lit 999999) ec97860_2686_1_318) (ec97860_2686_1_2441 I A C ec97860_2686_1_28 (ec97860_2686_1_2449 I A C) ec97860_2686_1_469 (ec97860_2686_1_2456 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec97860_2686_1_2444 I A C) ec97860_2686_1_160 ec97860_2686_1_318 (nat_lit 999999) (ec97860_2686_1_2452 I A C)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec97860_2686_1_2444 I A C) ec97860_2686_1_864 ec97860_2686_1_1102 Bool.false Bool.false (ec97860_2686_1_2460 I A C ec97860_2686_1_888 ec97860_2686_1_242 ec97860_2686_1_619 ec97860_2686_1_542 (ec97860_2686_1_2458 I A C ec97860_2686_1_142 ec97860_2686_1_888 (ec97860_2686_1_2440 I A C) (ec97860_2686_1_2448 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec97860_2686_1_2444 I A C) ec97860_2686_1_160 ec97860_2686_1_308 (nat_lit 1000000) (ec97860_2686_1_2441 I A C (nat_lit 1) ec97860_2686_1_160 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 4000008)) (ec97860_2686_1_2025 I A C))) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqLe ec97860_2686_1_888 ec97860_2686_1_242 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.linear ec97860_2686_1_888 ec97860_2686_1_160 Bool.false (nat_lit 1000000) (nat_lit 0) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.nat ec97860_2686_1_806)))) (ec97860_2686_1_2460 I A C (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec97860_2686_1_2449 I A C) ec97860_2686_1_160) ec97860_2686_1_888 ec97860_2686_1_787 ec97860_2686_1_631 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec97860_2686_1_2444 I A C) (ec97860_2686_1_2449 I A C) ec97860_2686_1_160 ec97860_2686_1_443 ec97860_2686_1_318 (ec97860_2686_1_2458 I A C ec97860_2686_1_28 (ec97860_2686_1_2449 I A C) ec97860_2686_1_469 (ec97860_2686_1_2456 I A C)) (ec97860_2686_1_2452 I A C)) (ec97860_2686_1_2441 I A C ec97860_2686_1_142 ec97860_2686_1_888 (ec97860_2686_1_2440 I A C) (ec97860_2686_1_2448 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Asym.natNLe ec97860_2686_1_806 (ec97860_2686_1_708 I A C) h_1).2)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_2686_1_2455 I A C) (ec97860_2686_1_707 I A C) (ec97860_2686_1_2449 I A C) ec97860_2686_1_1011 ec97860_2686_1_666 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec97860_2686_1_2455 I A C) (ec97860_2686_1_2442 I A C) ec97860_2686_1_234 ec97860_2686_1_581 ec97860_2686_1_714 (ec97860_2686_1_2447 I A C ec97860_2686_1_28 (ec97860_2686_1_2442 I A C) ec97860_2686_1_469 (ec97860_2686_1_2457 I A C)) (ec97860_2686_1_2447 I A C ec97860_2686_1_192 ec97860_2686_1_234 (ec97860_2686_1_2450 I A C) (ec97860_2686_1_2453 I A C))) (ec97860_2686_1_2459 I A C ec97860_2686_1_142 (ec97860_2686_1_2449 I A C) (ec97860_2686_1_2454 I A C) (ec97860_2686_1_2446 I A C)) (ec97860_2686_1_420 I A C))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec97860_2686_1_1584 n) (ec97860_2686_1_803 n) (ec97860_2686_1_911 n) ec97860_2686_1_689 ec97860_2686_1_831 (ec97860_2686_1_1590 n (ec97860_2686_1_766 n) ec97860_2686_1_624 (nat_lit 65536) (ec97860_2686_1_1576 n ec97860_2686_1_141 (ec97860_2686_1_766 n) (ec97860_2686_1_1079 n) (ec97860_2686_1_1581 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec97860_2686_1_1584 n) (ec97860_2686_1_743 n) ec97860_2686_1_248 ec97860_2686_1_461 ec97860_2686_1_442 (ec97860_2686_1_1572 n ec97860_2686_1_29 (ec97860_2686_1_743 n) ec97860_2686_1_547 (ec97860_2686_1_1898 n)) (ec97860_2686_1_1702 n (nat_lit 1048576) (ec97860_2686_1_2064 n))) (ec97860_2686_1_1003 n))))))) (ec97860_2686_1_1405 n ec97860_2686_1_650 ec97860_2686_1_1001 Bool.true Bool.false (ec97860_2686_1_1377 n ec97860_2686_1_543 Bool.true (nat_lit 8155263) (ec97860_2686_1_1381 n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec97860_2686_1_160 (nat_lit 0) ec97860_2686_1_402 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec97860_2686_1_1351 n)) (ec97860_2686_1_2000 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec97860_2686_1_1377 n ec97860_2686_1_929 Bool.false (nat_lit 4194303) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec97860_2686_1_1351 n) (ec97860_2686_1_98 n) (ec97860_2686_1_766 n) ec97860_2686_1_701 ec97860_2686_1_450 (ec97860_2686_1_1409 n (ec97860_2686_1_37 n) ec97860_2686_1_628 (nat_lit 10) (ec97860_2686_1_1358 n ec97860_2686_1_102 (ec97860_2686_1_37 n) (ec97860_2686_1_1125 n) (ec97860_2686_1_1336 n))) (ec97860_2686_1_1368 n ec97860_2686_1_24 (ec97860_2686_1_766 n) ec97860_2686_1_500 (ec97860_2686_1_1846 n)) (ec97860_2686_1_564 n))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2462 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Nat instLENat ec97860_2686_1_806 (ec97860_2686_1_708 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @Classical.byContradiction (@LE.le.{0} Nat instLENat ec97860_2686_1_806 (ec97860_2686_1_708 I A C)) (ec97860_2686_1_2461 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2463 :
    (n c H : Real) → (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (ec97860_2686_1_708 I A C)) (ec97860_2686_1_842 I A C) → (σ τ : Type) → (finσ : Fintype.{0} σ) → (finτ : Fintype.{0} τ) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} σ finσ)) (ec97860_2686_1_842 I A C) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} τ finτ)) (ec97860_2686_1_842 I A C) → (label : (σ → Int) → Prop) → (z₀ : σ → Int) → label z₀ → (∀ (i : σ), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z₀ i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H))) → (b : σ) → @Ne.{1} Int (z₀ b) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (d : σ) → @Ne.{1} Int (z₀ d) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (project : τ → σ) → (∀ (g : @MvPolynomial.{0, 0} τ Int Int.instCommSemiring), @Ne.{1} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) g (@OfNat.ofNat.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (@MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} τ Nat Nat.instAddMonoid)))))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int τ Int.instCommSemiring g)) (ec97860_2686_1_1047 I A C) → (∀ (i : @Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@DFunLike.coe.{1, 1, 1} (@Finsupp.{0, 0} (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (fun (x : @Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ↦ Int) (@Finsupp.instFunLike.{0, 0} (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@AddMonoidAlgebra.coeff.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) g) i))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H c))) → @Ne.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} τ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} τ Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} τ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int τ Int.instCommSemiring (@Function.comp.{1, 1, 1} τ σ Int z₀ project)) g) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) → (e : Int) → @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H)) → (∀ (ℓ : Nat), Nat.Prime ℓ → Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) e) → @Exists.{1} (σ → Int) fun (z : σ → Int) ↦ And (label z) (And (∀ (i : σ), @Dvd.dvd.{0} Int Int.instDvd (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt ℓ) (ec97860_2686_1_708 I A C)) (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (z i) (z₀ i))) (∀ (i : σ), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_1261 n c) H))))))) → (∀ (Z : Finset.{0} (σ → Int)), (∀ (z : σ → Int), @Membership.mem.{0, 0} (σ → Int) (Finset.{0} (σ → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (σ → Int)) (σ → Int) (@Finset.instSetLike.{0} (σ → Int))) Z z → label z) → @Filter.Frequently.{0} Nat (fun (p : Nat) ↦ @Exists.{0} (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} τ (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} τ (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedPolynomial σ τ (ec97860_2686_1_708 I A C) p (@instNeZeroNatHAdd_1 (ec97860_2686_1_86 I A C) ec97860_2686_1_150 ec97860_2686_1_164) x (ec97860_2686_1_842 I A C) project (fun (i : σ) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (Real.log (@Int.cast.{0} Real Real.instIntCast (z₀ i))) H) b d Z f) (@Filter.atTop.{0} Nat Nat.instPreorder)) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData (ec97860_2686_1_842 I A C) (ec97860_2686_1_1047 I A C) (ec97860_2686_1_1261 n c) H c :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData.mk (ec97860_2686_1_842 I A C) (ec97860_2686_1_1047 I A C) (ec97860_2686_1_1261 n c) H c (ec97860_2686_1_708 I A C) (@instNeZeroNatHAdd_1 (ec97860_2686_1_86 I A C) ec97860_2686_1_150 ec97860_2686_1_164) (ec97860_2686_1_2462 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2465 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1746 ec97860_2686_1_1850) (Bool.or Bool.false Bool.false) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2334 n I A C (ec97860_2686_1_2346 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2468 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) ec97860_2686_1_1951 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1949 ec97860_2686_1_1951) (Bool.or Bool.false Bool.true) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2014 n I A C ec97860_2686_1_1949 ec97860_2686_1_1951 Bool.false Bool.true (ec97860_2686_1_2465 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2481 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_897 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2497 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_1879 ec97860_2686_1_1943) (Bool.or Bool.true Bool.false) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2435 n I A C (ec97860_2686_1_2386 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2498 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) ec97860_2686_1_2098 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add ec97860_2686_1_2085 ec97860_2686_1_2098) (Bool.or Bool.true Bool.true) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2014 n I A C ec97860_2686_1_2085 ec97860_2686_1_2098 Bool.true Bool.true (ec97860_2686_1_2497 n I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2506 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_897 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2507 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_396 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2508 :
    Real → (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2416112) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2416112) ec97860_2686_1_756) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1928 n I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2523 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_897 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2524 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_799 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2525 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_763 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2526 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.mul (Nat.succ n_1) k) s :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2019 n I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2527 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec97860_2686_1_2007 n I A C) (Nat.add k l) (Bool.or s t) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2014 n I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2528 :
    ∀ (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 1152880) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 1152880) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 1152880) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec97860_2686_1_823 d) :=
  fun (n : Real) (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2009 n I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2529 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_763 I A C) (ec97860_2686_1_842 I A C)) → @LT.lt.{0} Real Real.instLT (ec97860_2686_1_842 I A C) (ec97860_2686_1_2525 I A C) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_763 I A C) (ec97860_2686_1_842 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec97860_2686_1_2525 I A C) (ec97860_2686_1_842 I A C) h

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2530 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_763 I A C) (ec97860_2686_1_842 I A C)) → False :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) (h_1 : Not (@LE.le.{0} Real Real.instLE (ec97860_2686_1_763 I A C) (ec97860_2686_1_842 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.finish (nat_lit 1152880) ec97860_2686_1_823 (ec97860_2686_1_1971 n I A C) (Nat.add ec97860_2686_1_2085 ec97860_2686_1_2098) (ec97860_2686_1_2498 n I A C (ec97860_2686_1_2468 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2527 n I A C ec97860_2686_1_1680 ec97860_2686_1_1886 Bool.false Bool.true (ec97860_2686_1_2526 n I A C ec97860_2686_1_1656 Bool.false (nat_lit 2431) (ec97860_2686_1_2013 n I A C (ec97860_2686_1_766 n) (ec97860_2686_1_396 I A C) ec97860_2686_1_1130 ec97860_2686_1_1229 (ec97860_2686_1_2528 n I A C ec97860_2686_1_569 (ec97860_2686_1_766 n) (ec97860_2686_1_1768 I A C) (ec97860_2686_1_2163 n I A C)) (ec97860_2686_1_2143 n I A C) (ec97860_2686_1_2138 n c H I A ec_h0 ec_h2 C h))) (ec97860_2686_1_2527 n I A C ec97860_2686_1_1580 ec97860_2686_1_1756 Bool.true Bool.false (ec97860_2686_1_2526 n I A C ec97860_2686_1_1556 Bool.true (nat_lit 127) (ec97860_2686_1_2015 n I A C (ec97860_2686_1_2523 I A C) (ec97860_2686_1_2524 I A C) ec97860_2686_1_1199 ec97860_2686_1_877 (ec97860_2686_1_2528 n I A C ec97860_2686_1_736 (ec97860_2686_1_2523 I A C) (ec97860_2686_1_1864 n I A C) (ec97860_2686_1_2144 n I A C)) (ec97860_2686_1_2004 n I A C (nat_lit 1) (ec97860_2686_1_2524 I A C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1152880)) (ec97860_2686_1_2213 n I A C)) (ec97860_2686_1_891 I A C (ec97860_2686_1_2525 I A C) (ec97860_2686_1_2529 I A C h_1) (ec97860_2686_1_2139 n c H I A ec_h0 ec_h2 C h)))) (ec97860_2686_1_2526 n I A C ec97860_2686_1_1752 Bool.false (nat_lit 127) (ec97860_2686_1_2264 n I A C (ec97860_2686_1_159 (ec97860_2686_1_2525 I A C) (ec97860_2686_1_204 I A C) (ec97860_2686_1_893 I A C (ec97860_2686_1_2525 I A C) (ec97860_2686_1_704 I A C) (ec97860_2686_1_2529 I A C h_1)) (ec97860_2686_1_2427 n c H I A ec_h0 ec_h2 C h)))))))) (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec97860_2686_1_2531 :
    ∀ (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (ec97860_2686_1_763 I A C) (ec97860_2686_1_842 I A C) :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ @Classical.byContradiction (@LE.le.{0} Real Real.instLE (ec97860_2686_1_763 I A C) (ec97860_2686_1_842 I A C)) (ec97860_2686_1_2530 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2532 :
    (n c H : Real) → (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → (σ τ : Type) → (finσ : Fintype.{0} σ) → (finτ : Fintype.{0} τ) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} σ finσ)) (ec97860_2686_1_842 I A C) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} τ finτ)) (ec97860_2686_1_842 I A C) → (label : (σ → Int) → Prop) → (z₀ : σ → Int) → label z₀ → (∀ (i : σ), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z₀ i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H))) → (b : σ) → @Ne.{1} Int (z₀ b) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (d : σ) → @Ne.{1} Int (z₀ d) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (project : τ → σ) → (∀ (g : @MvPolynomial.{0, 0} τ Int Int.instCommSemiring), @Ne.{1} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) g (@OfNat.ofNat.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (@MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} τ Nat Nat.instAddMonoid)))))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int τ Int.instCommSemiring g)) (ec97860_2686_1_1047 I A C) → (∀ (i : @Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@DFunLike.coe.{1, 1, 1} (@Finsupp.{0, 0} (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (fun (x : @Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ↦ Int) (@Finsupp.instFunLike.{0, 0} (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@AddMonoidAlgebra.coeff.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) g) i))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H c))) → @Ne.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} τ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} τ Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} τ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int τ Int.instCommSemiring (@Function.comp.{1, 1, 1} τ σ Int z₀ project)) g) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) → (e : Int) → @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H)) → (∀ (ℓ : Nat), Nat.Prime ℓ → Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) e) → @Exists.{1} (σ → Int) fun (z : σ → Int) ↦ And (label z) (And (∀ (i : σ), @Dvd.dvd.{0} Int Int.instDvd (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt ℓ) (ec97860_2686_1_708 I A C)) (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (z i) (z₀ i))) (∀ (i : σ), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_1261 n c) H))))))) → (∀ (Z : Finset.{0} (σ → Int)), (∀ (z : σ → Int), @Membership.mem.{0, 0} (σ → Int) (Finset.{0} (σ → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (σ → Int)) (σ → Int) (@Finset.instSetLike.{0} (σ → Int))) Z z → label z) → @Filter.Frequently.{0} Nat (fun (p : Nat) ↦ @Exists.{0} (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} τ (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} τ (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedPolynomial σ τ (ec97860_2686_1_708 I A C) p (@instNeZeroNatHAdd_1 (ec97860_2686_1_86 I A C) ec97860_2686_1_150 ec97860_2686_1_164) x (ec97860_2686_1_842 I A C) project (fun (i : σ) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (Real.log (@Int.cast.{0} Real Real.instIntCast (z₀ i))) H) b d Z f) (@Filter.atTop.{0} Nat Nat.instPreorder)) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData (ec97860_2686_1_842 I A C) (ec97860_2686_1_1047 I A C) (ec97860_2686_1_1261 n c) H c :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2463 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_2531 n c H I A ec_h0 ec_h2 C h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2533 :
    (n c H : Real) → (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → (τ : Type) → (finσ : Fintype.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A)) → (finτ : Fintype.{0} τ) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) finσ)) (ec97860_2686_1_842 I A C) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} τ finτ)) (ec97860_2686_1_842 I A C) → (label : (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) → Prop) → (z₀ : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) → label z₀ → (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z₀ i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H))) → (b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → @Ne.{1} Int (z₀ b) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (d : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → @Ne.{1} Int (z₀ d) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (project : τ → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → (∀ (g : @MvPolynomial.{0, 0} τ Int Int.instCommSemiring), @Ne.{1} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) g (@OfNat.ofNat.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (@MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} τ Nat Nat.instAddMonoid)))))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int τ Int.instCommSemiring g)) (ec97860_2686_1_1047 I A C) → (∀ (i : @Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@DFunLike.coe.{1, 1, 1} (@Finsupp.{0, 0} (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (fun (x : @Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ↦ Int) (@Finsupp.instFunLike.{0, 0} (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@AddMonoidAlgebra.coeff.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) g) i))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H c))) → @Ne.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} τ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} τ Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} τ Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} τ Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} τ Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int τ Int.instCommSemiring (@Function.comp.{1, 1, 1} τ (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) Int z₀ project)) g) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) → (e : Int) → @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H)) → (∀ (ℓ : Nat), Nat.Prime ℓ → Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) e) → @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) fun (z : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) ↦ And (label z) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt ℓ) (ec97860_2686_1_708 I A C)) (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (z i) (z₀ i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_1261 n c) H))))))) → (∀ (Z : Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)), (∀ (z : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int), @Membership.mem.{0, 0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (@Finset.instSetLike.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int))) Z z → label z) → @Filter.Frequently.{0} Nat (fun (p : Nat) ↦ @Exists.{0} (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} τ (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} τ (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedPolynomial (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) τ (ec97860_2686_1_708 I A C) p (@instNeZeroNatHAdd_1 (ec97860_2686_1_86 I A C) ec97860_2686_1_150 ec97860_2686_1_164) x (ec97860_2686_1_842 I A C) project (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (Real.log (@Int.cast.{0} Real Real.instIntCast (z₀ i))) H) b d Z f) (@Filter.atTop.{0} Nat Nat.instPreorder)) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData (ec97860_2686_1_842 I A C) (ec97860_2686_1_1047 I A C) (ec97860_2686_1_1261 n c) H c :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2532 n c H I A ec_h0 ec_h2 C h (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2534 :
    (n c H : Real) → (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → (finσ : Fintype.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A)) → (finτ : Fintype.{0} I) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) finσ)) (ec97860_2686_1_842 I A C) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I finτ)) (ec97860_2686_1_842 I A C) → (label : (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) → Prop) → (z₀ : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) → label z₀ → (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z₀ i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H))) → (b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → @Ne.{1} Int (z₀ b) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (d : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → @Ne.{1} Int (z₀ d) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (project : I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → (∀ (g : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Ne.{1} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) g (@OfNat.ofNat.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} I Nat Nat.instAddMonoid)))))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int I Int.instCommSemiring g)) (ec97860_2686_1_1047 I A C) → (∀ (i : @Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@DFunLike.coe.{1, 1, 1} (@Finsupp.{0, 0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (fun (x : @Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ↦ Int) (@Finsupp.instFunLike.{0, 0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@AddMonoidAlgebra.coeff.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) g) i))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H c))) → @Ne.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (@Function.comp.{1, 1, 1} I (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) Int z₀ project)) g) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) → (e : Int) → @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H)) → (∀ (ℓ : Nat), Nat.Prime ℓ → Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) e) → @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) fun (z : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) ↦ And (label z) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt ℓ) (ec97860_2686_1_708 I A C)) (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (z i) (z₀ i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_1261 n c) H))))))) → (∀ (Z : Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)), (∀ (z : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int), @Membership.mem.{0, 0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (@Finset.instSetLike.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int))) Z z → label z) → @Filter.Frequently.{0} Nat (fun (p : Nat) ↦ @Exists.{0} (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} I (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} I (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedPolynomial (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) I (ec97860_2686_1_708 I A C) p (@instNeZeroNatHAdd_1 (ec97860_2686_1_86 I A C) ec97860_2686_1_150 ec97860_2686_1_164) x (ec97860_2686_1_842 I A C) project (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (Real.log (@Int.cast.{0} Real Real.instIntCast (z₀ i))) H) b d Z f) (@Filter.atTop.{0} Nat Nat.instPreorder)) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData (ec97860_2686_1_842 I A C) (ec97860_2686_1_1047 I A C) (ec97860_2686_1_1261 n c) H c :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2533 n c H I A ec_h0 ec_h2 C h I

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2535 :
    (n c H : Real) → (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → (finτ : Fintype.{0} I) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) (ec97860_2686_1_134 I A ec_h0 ec_h2))) (ec97860_2686_1_842 I A C) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I finτ)) (ec97860_2686_1_842 I A C) → (label : (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) → Prop) → (z₀ : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) → label z₀ → (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z₀ i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H))) → (b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → @Ne.{1} Int (z₀ b) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (d : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → @Ne.{1} Int (z₀ d) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (project : I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → (∀ (g : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Ne.{1} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) g (@OfNat.ofNat.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} I Nat Nat.instAddMonoid)))))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int I Int.instCommSemiring g)) (ec97860_2686_1_1047 I A C) → (∀ (i : @Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@DFunLike.coe.{1, 1, 1} (@Finsupp.{0, 0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (fun (x : @Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ↦ Int) (@Finsupp.instFunLike.{0, 0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@AddMonoidAlgebra.coeff.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) g) i))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H c))) → @Ne.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (@Function.comp.{1, 1, 1} I (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) Int z₀ project)) g) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) → (e : Int) → @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H)) → (∀ (ℓ : Nat), Nat.Prime ℓ → Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) e) → @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) fun (z : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) ↦ And (label z) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt ℓ) (ec97860_2686_1_708 I A C)) (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (z i) (z₀ i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_1261 n c) H))))))) → (∀ (Z : Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)), (∀ (z : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int), @Membership.mem.{0, 0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (@Finset.instSetLike.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int))) Z z → label z) → @Filter.Frequently.{0} Nat (fun (p : Nat) ↦ @Exists.{0} (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} I (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} I (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedPolynomial (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) I (ec97860_2686_1_708 I A C) p (@instNeZeroNatHAdd_1 (ec97860_2686_1_86 I A C) ec97860_2686_1_150 ec97860_2686_1_164) x (ec97860_2686_1_842 I A C) project (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (Real.log (@Int.cast.{0} Real Real.instIntCast (z₀ i))) H) b d Z f) (@Filter.atTop.{0} Nat Nat.instPreorder)) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData (ec97860_2686_1_842 I A C) (ec97860_2686_1_1047 I A C) (ec97860_2686_1_1261 n c) H c :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2534 n c H I A ec_h0 ec_h2 C h (ec97860_2686_1_134 I A ec_h0 ec_h2)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2536 :
    (n c H : Real) → (I A : Type) → (ec_h0 : Fintype.{0} I) → (ec_h2 : Fintype.{0} A) → (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) → @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) (ec97860_2686_1_134 I A ec_h0 ec_h2))) (ec97860_2686_1_842 I A C) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@Fintype.card.{0} I ec_h0)) (ec97860_2686_1_842 I A C) → (label : (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) → Prop) → (z₀ : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) → label z₀ → (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z₀ i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H))) → (b : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → @Ne.{1} Int (z₀ b) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (d : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → @Ne.{1} Int (z₀ d) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → (project : I → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) → (∀ (g : @MvPolynomial.{0, 0} I Int Int.instCommSemiring), @Ne.{1} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) g (@OfNat.ofNat.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (nat_lit 0) (@Zero.toOfNat0.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@MulZeroClass.toZero.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@instMulZeroClassOfSemiring.{0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (@AddMonoidAlgebra.semiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddMonoid.{0, 0} I Nat Nat.instAddMonoid)))))) → @LE.le.{0} Real Real.instLE (@Nat.cast.{0} Real Real.instNatCast (@MvPolynomial.totalDegree.{0, 0} Int I Int.instCommSemiring g)) (ec97860_2686_1_1047 I A C) → (∀ (i : @Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (@DFunLike.coe.{1, 1, 1} (@Finsupp.{0, 0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (fun (x : @Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) ↦ Int) (@Finsupp.instFunLike.{0, 0} (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) Int (@MulZeroClass.toZero.{0} Int (@instMulZeroClassOfSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring)))) (@AddMonoidAlgebra.coeff.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) g) i))) (Real.exp (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H c))) → @Ne.{1} Int (@DFunLike.coe.{1, 1, 1} (@RingHom.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) (fun (x : @MvPolynomial.{0, 0} I Int Int.instCommSemiring) ↦ Int) (@RingHom.instFunLike.{0, 0} (@MvPolynomial.{0, 0} I Int Int.instCommSemiring) Int (@AddMonoidAlgebra.nonAssocSemiring.{0, 0} Int (@Finsupp.{0, 0} I Nat (@MulZeroClass.toZero.{0} Nat Nat.instMulZeroClass)) (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring) (@Finsupp.instAddZeroClass.{0, 0} I Nat (@AddMonoid.toAddZeroClass.{0} Nat Nat.instAddMonoid))) (@Semiring.toNonAssocSemiring.{0} Int (@CommSemiring.toSemiring.{0} Int Int.instCommSemiring))) (@MvPolynomial.eval.{0, 0} Int I Int.instCommSemiring (@Function.comp.{1, 1, 1} I (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) Int z₀ project)) g) (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0)))) → (e : Int) → @Ne.{1} Int e (@OfNat.ofNat.{0} Int (nat_lit 0) (@instOfNat (nat_lit 0))) → @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast e)) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) H)) → (∀ (ℓ : Nat), Nat.Prime ℓ → Not (@Dvd.dvd.{0} Int Int.instDvd (@Nat.cast.{0} Int instNatCastInt ℓ) e) → @Exists.{1} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) fun (z : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) ↦ And (label z) (And (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @Dvd.dvd.{0} Int Int.instDvd (@HPow.hPow.{0, 0, 0} Int Nat Int (@instHPow.{0, 0} Int Nat (@NPow.toPow.{0} Int (@Monoid.toNPow.{0} Int Int.instMonoid))) (@Nat.cast.{0} Int instNatCastInt ℓ) (ec97860_2686_1_708 I A C)) (@HSub.hSub.{0, 0, 0} Int Int Int (@instHSub.{0} Int Int.instSub) (z i) (z₀ i))) (∀ (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A), @LE.le.{0} Real Real.instLE (@abs.{0} Real Real.lattice Real.instAddGroup (@Int.cast.{0} Real Real.instIntCast (z i))) (Real.exp (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_842 I A C) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) (Real.log (@Nat.cast.{0} Real Real.instNatCast ℓ)) (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec97860_2686_1_1261 n c) H))))))) → (∀ (Z : Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)), (∀ (z : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int), @Membership.mem.{0, 0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)) (@SetLike.instMembership.{0, 0} (Finset.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int)) (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int) (@Finset.instSetLike.{0} (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A → Int))) Z z → label z) → @Filter.Frequently.{0} Nat (fun (p : Nat) ↦ @Exists.{0} (Fact (Nat.Prime p)) fun (x : Fact (Nat.Prime p)) ↦ @Exists.{1} (@OAI.NumberTheory.ABC.Witt.WP.{0, 0} I (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) fun (f : @OAI.NumberTheory.ABC.Witt.WP.{0, 0} I (ec97860_2686_1_708 I A C) (ZMod p) (@Semifield.toCommSemiring.{0} (ZMod p) (@Field.toSemifield.{0} (ZMod p) (@ZMod.instField p x)))) ↦ @OAI.NumberTheory.EffectiveVojta.Jacobian.SeedPolynomial (OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) I (ec97860_2686_1_708 I A C) p (@instNeZeroNatHAdd_1 (ec97860_2686_1_86 I A C) ec97860_2686_1_150 ec97860_2686_1_164) x (ec97860_2686_1_842 I A C) project (fun (i : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Index I A) ↦ @HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) (Real.log (@Int.cast.{0} Real Real.instIntCast (z₀ i))) H) b d Z f) (@Filter.atTop.{0} Nat Nat.instPreorder)) → OAI.NumberTheory.EffectiveVojta.Jacobian.SeedData (ec97860_2686_1_842 I A C) (ec97860_2686_1_1047 I A C) (ec97860_2686_1_1261 n c) H c :=
  fun (n c H : Real) (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n (@HDiv.hDiv.{0, 0, 0} Real Real Real (@instHDiv.{0} Real (@DivInvMonoid.toDiv.{0} Real Real.instDivInvMonoid)) H (@Nat.iterate.{1} Real Real.exp (@OfNat.ofNat.{0} Nat (nat_lit 100) (instOfNatNat (nat_lit 100))) (@HAdd.hAdd.{0, 0, 0} Real Real Real (@instHAdd.{0} Real Real.instAdd) n c)))) ↦ ec97860_2686_1_2535 n c H I A ec_h0 ec_h2 C h ec_h0

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2537 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_842 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2543 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1492 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2551 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_396 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2552 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_842 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2553 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_897 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2568 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1620 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2578 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1831 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2580 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1796 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2589 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1772 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2614 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1812 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2620 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) ↦ ec97860_2686_1_1479 I A ec_h0 ec_h2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2625 :
    (I A : Type) → Fintype.{0} I → Fintype.{0} A → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_1761 I A ec_h0 ec_h2 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2654 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2552 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2655 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2553 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec97860_2686_1_2656 :
    (I A : Type) → OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A → Real :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec97860_2686_1_2551 I A C

end

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ShortRows
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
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

variable {A D κ H c B K : ℝ} (S : SeedData A D κ H c)

variable (g : Setup A D κ H c B K)

/-! ## Monomial estimates -/

include g

/-! ## Target -/

omit g in
@[reducible] noncomputable def ec27162_8072_1_677 :
    Nat :=
  ec27162_8072_1_411 ec27162_8072_1_101

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


