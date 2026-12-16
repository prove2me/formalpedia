-- Prove2me | Definitions.hex_30.hex_65.Def_OAIQ844VE220
-- name    : OAIQ844VE220
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:44:55.038686+00:00
-- url     : https://prove2.me/theorems/3065f735-89dc-58e2-a7c1-fa84eaa0db9a
-- title:
--   Definitions bundle OAIQ844VE220 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 567 declarations of OpenAI's Lean: 274 definitions and 293 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1411`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1426`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1472`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1485`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1512`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1528`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1531`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1540`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1590`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1606`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1646`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1664`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1676`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1746`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1754`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1787`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1796`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1819`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1853`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1859`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1900`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1904`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1927`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1928`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1936`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1948`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1960`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1963`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1974`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1975`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1980`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1983`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1986`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1987`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1996`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1997`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2001`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2039`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2045`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2049` and 234 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_Jacobian_ShortRows`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ShortRows.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE204`, `OAIQ844VE206` and `OAIQ844VE210` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE232`, `OAIQ844VE233` and `OAIQ844VE236`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Algebra.Algebra.Hom.Rat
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
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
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
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.RCLike.Extend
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
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.Geometry.Manifold.IsManifold.Basic
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.Gershgorin
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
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
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_01.hex_de.Def_OAIQ844VE204
import Definitions.hex_40.hex_9d.Def_OAIQ844VE206
import Definitions.hex_77.hex_a1.Def_OAIQ844VE210

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instNatCastDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Gain at infinity

The product formula for the common divisor of the Jacobian powers
gives a strict weighted degree inequality if the volume estimate fails.
-/

noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame

open OAI.NumberTheory.Transcendence.Arith Gauge
open Real (log)

open OAI.NumberTheory.Vojta.Geometry.Boundary (logv hasMean_logv light_choice logv_intCast)

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A] {C : Frame I A}

variable {n H : ℝ} {u : LabelData I A}

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1411 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1426 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1472 :
    Nat :=
  ec1702_3440_1_1411 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1485 :
    Nat :=
  ec1702_3440_1_1426 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1512 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1528 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec1702_3440_1_1472

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1531 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_2

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1540 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1485

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1590 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1606 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_207

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1646 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 129127208515966861288)) ec1702_3440_1_1540

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1664 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_369

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1676 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_369

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1746 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_506

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1754 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_506

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1787 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_757

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1796 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_757

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1819 :
    Nat :=
  Nat.mul (nat_lit 11) ec1702_3440_1_1746

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1853 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_915

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1859 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_915

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1900 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1904 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1927 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_1095

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1928 :
    Nat :=
  ec1702_3440_1_1900 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1936 :
    Nat :=
  ec1702_3440_1_1904 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1948 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_1095

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1960 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1963 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1974 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_1195

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1975 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1928

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1980 :
    Nat :=
  Nat.mul (nat_lit 8) ec1702_3440_1_1948

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1983 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_87

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1986 :
    Nat :=
  ec1702_3440_1_1963 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1987 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_1195

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1996 :
    Nat :=
  ec1702_3440_1_1960 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1997 :
    Nat :=
  Nat.mul (nat_lit 18446744073709551616) ec1702_3440_1_1936

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2001 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_87

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2039 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1996

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2045 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_268

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2049 :
    Nat :=
  Nat.mul (nat_lit 8) ec1702_3440_1_2001

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2061 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_1281

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2062 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_268

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2065 :
    Nat :=
  Nat.mul (nat_lit 1048576) ec1702_3440_1_1996

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2069 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_57

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2071 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_57

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2072 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_1281

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2080 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 516508834063867445184)) ec1702_3440_1_1975

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2090 :
    Nat :=
  Nat.mul (nat_lit 524288) ec1702_3440_1_2069

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2096 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_275

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2100 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_275

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2104 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2106 :
    Nat :=
  ec1702_3440_1_1411 ec1702_3440_1_1339

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2112 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_337

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2122 :
    Nat :=
  ec1702_3440_1_1426 ec1702_3440_1_1339

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2135 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1138165809150)) ec1702_3440_1_2039

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2140 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_632

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2171 :
    Nat :=
  Nat.mul (nat_lit 11) ec1702_3440_1_2112

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2179 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_340

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2182 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_632

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2186 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_340

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2240 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_577

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2249 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_781

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2257 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_577

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2268 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_781

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2286 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_947

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2294 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_742

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2295 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_742

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2311 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_947

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2340 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1084

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2341 :
    Nat :=
  Nat.mul (nat_lit 65536) ec1702_3440_1_2294

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2348 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_972

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2357 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_972

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2364 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1084

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2391 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1201

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2392 :
    Nat :=
  Nat.add ec1702_3440_1_1590 ec1702_3440_1_1485

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2393 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2348

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2399 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_2348

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2404 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1093

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2411 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_2357

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2417 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1093

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2425 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1201

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2473 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_2417

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2497 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2501 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1273

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2522 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1210

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2523 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1273

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2546 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1258

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2553 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1305

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2555 :
    Nat :=
  Nat.add ec1702_3440_1_1676 ec1702_3440_1_1512

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2556 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1258

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2561 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1305

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2608 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1321

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2632 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1321

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2635 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1406

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2643 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1406

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2660 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1444

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2661 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1382

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2666 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1444

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2682 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1382

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2685 :
    Nat :=
  Nat.add ec1702_3440_1_1606 ec1702_3440_1_1754

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2713 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1463

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2714 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1533

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2715 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1533

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2719 :
    Nat :=
  Nat.mul (nat_lit 20) ec1702_3440_1_2661

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2721 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_2682

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2740 :
    Nat :=
  ec1702_3440_1_155 ec1702_3440_1_2685

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2743 :
    Nat :=
  Nat.add ec1702_3440_1_1485 ec1702_3440_1_1987

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2745 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1553

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2746 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1553

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2756 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2768 :
    Nat :=
  Nat.add ec1702_3440_1_1819 ec1702_3440_1_1676

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2774 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2802 :
    Nat :=
  Nat.mul (nat_lit 8) ec1702_3440_1_2774

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2804 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1623

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2806 :
    Nat :=
  Nat.add ec1702_3440_1_1528 ec1702_3440_1_1987

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2808 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1681

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2809 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1681

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2810 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1623

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2815 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 3)) ec1702_3440_1_2768

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2826 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2804

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2827 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1691

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2830 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1741

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2832 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1741

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2837 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1691

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2855 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 6)) ec1702_3440_1_2806

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2861 :
    Nat :=
  Nat.add ec1702_3440_1_1927 ec1702_3440_1_1754

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2864 :
    Nat :=
  Nat.add ec1702_3440_1_1787 ec1702_3440_1_1859

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2865 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1744

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2867 :
    Nat :=
  ec1702_3440_1_1900 ec1702_3440_1_1806

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2871 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1744

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2875 :
    Nat :=
  ec1702_3440_1_1904 ec1702_3440_1_1806

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2903 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1802

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2906 :
    Nat :=
  Nat.mul (nat_lit 8) ec1702_3440_1_2875

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2918 :
    Nat :=
  ec1702_3440_1_31 ec1702_3440_1_2864

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2922 :
    Nat :=
  ec1702_3440_1_1963 ec1702_3440_1_1854

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2926 :
    Nat :=
  ec1702_3440_1_1960 ec1702_3440_1_1854

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2929 :
    Nat :=
  Nat.add ec1702_3440_1_1980 ec1702_3440_1_1796

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2955 :
    Nat :=
  ec1702_3440_1_31 ec1702_3440_1_2929

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2988 :
    Nat :=
  Nat.add ec1702_3440_1_2045 ec1702_3440_1_1928

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2997 :
    Nat :=
  Nat.add ec1702_3440_1_1531 ec1702_3440_1_2392

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3030 :
    Nat :=
  ec1702_3440_1_155 ec1702_3440_1_2997

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3046 :
    Nat :=
  Nat.add ec1702_3440_1_2090 ec1702_3440_1_1996

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3064 :
    Nat :=
  Nat.add ec1702_3440_1_2062 ec1702_3440_1_2104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3067 :
    Nat :=
  Nat.add ec1702_3440_1_2061 ec1702_3440_1_2122

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3071 :
    Nat :=
  Nat.add ec1702_3440_1_2100 ec1702_3440_1_2065

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3079 :
    Nat :=
  Nat.add ec1702_3440_1_1928 ec1702_3440_1_2286

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3084 :
    Nat :=
  Nat.add ec1702_3440_1_2049 ec1702_3440_1_2182

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3101 :
    Nat :=
  ec1702_3440_1_95 ec1702_3440_1_3064

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3128 :
    Nat :=
  ec1702_3440_1_94 ec1702_3440_1_3084

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3133 :
    Nat :=
  Nat.add ec1702_3440_1_1997 ec1702_3440_1_2340

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3142 :
    Nat :=
  Nat.add ec1702_3440_1_1986 ec1702_3440_1_2348

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3161 :
    Nat :=
  Nat.add ec1702_3440_1_2140 ec1702_3440_1_2249

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3167 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 27)) ec1702_3440_1_3133

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3172 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 1687922147327)) ec1702_3440_1_3142

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3200 :
    Nat :=
  ec1702_3440_1_143 ec1702_3440_1_3161

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3251 :
    Nat :=
  Nat.add ec1702_3440_1_1853 ec1702_3440_1_2743

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3253 :
    Nat :=
  Nat.add ec1702_3440_1_1664 ec1702_3440_1_2861

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3254 :
    Nat :=
  Nat.add ec1702_3440_1_2106 ec1702_3440_1_2555

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3264 :
    Nat :=
  Nat.add ec1702_3440_1_2546 ec1702_3440_1_2179

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3267 :
    Nat :=
  Nat.add ec1702_3440_1_2918 ec1702_3440_1_1646

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3270 :
    Nat :=
  ec1702_3440_1_155 ec1702_3440_1_3254

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3272 :
    Nat :=
  ec1702_3440_1_31 ec1702_3440_1_3251

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3273 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 23)) ec1702_3440_1_3253

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3274 :
    Nat :=
  Nat.add ec1702_3440_1_2340 ec1702_3440_1_2425

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3279 :
    Nat :=
  Nat.add ec1702_3440_1_2295 ec1702_3440_1_2522

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3293 :
    Nat :=
  Nat.add ec1702_3440_1_2171 ec1702_3440_1_2660

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3312 :
    Nat :=
  Nat.add ec1702_3440_1_2756 ec1702_3440_1_2104

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3316 :
    Nat :=
  Nat.add ec1702_3440_1_2830 ec1702_3440_1_1983

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3322 :
    Nat :=
  Nat.add ec1702_3440_1_2411 ec1702_3440_1_2473

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3326 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 7)) ec1702_3440_1_3293

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3339 :
    Nat :=
  ec1702_3440_1_140 ec1702_3440_1_3316

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3341 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 2147483647)) ec1702_3440_1_3322

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3349 :
    Nat :=
  Nat.add ec1702_3440_1_2501 ec1702_3440_1_2561

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3351 :
    Nat :=
  Nat.add ec1702_3440_1_2802 ec1702_3440_1_2182

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3359 :
    Nat :=
  Nat.add ec1702_3440_1_1996 ec1702_3440_1_2926

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3368 :
    Nat :=
  ec1702_3440_1_150 ec1702_3440_1_3351

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3371 :
    Nat :=
  Nat.add ec1702_3440_1_2922 ec1702_3440_1_2071

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3376 :
    Nat :=
  Nat.add ec1702_3440_1_2257 ec1702_3440_1_2827

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3394 :
    Nat :=
  Nat.add ec1702_3440_1_2523 ec1702_3440_1_2714

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3398 :
    Nat :=
  Nat.add ec1702_3440_1_2357 ec1702_3440_1_2810

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3400 :
    Nat :=
  ec1702_3440_1_64 ec1702_3440_1_3376

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3406 :
    Nat :=
  ec1702_3440_1_132 ec1702_3440_1_3371

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3408 :
    Nat :=
  Nat.add ec1702_3440_1_2556 ec1702_3440_1_2721

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3410 :
    Nat :=
  Nat.add ec1702_3440_1_2497 ec1702_3440_1_2745

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3414 :
    Nat :=
  Nat.add ec1702_3440_1_2660 ec1702_3440_1_2643

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3423 :
    Nat :=
  ec1702_3440_1_140 ec1702_3440_1_3394

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3425 :
    Nat :=
  ec1702_3440_1_64 ec1702_3440_1_3398

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3430 :
    Nat :=
  Nat.add ec1702_3440_1_2826 ec1702_3440_1_2404

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3433 :
    Nat :=
  Nat.add ec1702_3440_1_2719 ec1702_3440_1_2632

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3442 :
    Nat :=
  Nat.add ec1702_3440_1_2906 ec1702_3440_1_2286

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3445 :
    Nat :=
  ec1702_3440_1_26 ec1702_3440_1_3408

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3446 :
    Nat :=
  ec1702_3440_1_26 ec1702_3440_1_3410

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3453 :
    Nat :=
  Nat.add ec1702_3440_1_2553 ec1702_3440_1_2809

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3459 :
    Nat :=
  ec1702_3440_1_94 ec1702_3440_1_3442

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3463 :
    Nat :=
  ec1702_3440_1_26 ec1702_3440_1_3433

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3472 :
    Nat :=
  Nat.add ec1702_3440_1_2903 ec1702_3440_1_2393

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3473 :
    Nat :=
  Nat.add ec1702_3440_1_2746 ec1702_3440_1_2682

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3477 :
    Nat :=
  Nat.add ec1702_3440_1_1974 ec1702_3440_1_3067

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3487 :
    Nat :=
  ec1702_3440_1_140 ec1702_3440_1_3453

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3494 :
    Nat :=
  ec1702_3440_1_155 ec1702_3440_1_3477

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3496 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 584115552255)) ec1702_3440_1_3473

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3499 :
    Nat :=
  Nat.add ec1702_3440_1_3046 ec1702_3440_1_2135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3501 :
    Nat :=
  Nat.add ec1702_3440_1_2608 ec1702_3440_1_2871

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3514 :
    Nat :=
  ec1702_3440_1_26 ec1702_3440_1_3501

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3526 :
    Nat :=
  Nat.add ec1702_3440_1_2837 ec1702_3440_1_2745

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3538 :
    Nat :=
  Nat.add ec1702_3440_1_2268 ec1702_3440_1_3079

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3540 :
    Nat :=
  ec1702_3440_1_64 ec1702_3440_1_3526

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3544 :
    Nat :=
  Nat.add ec1702_3440_1_2341 ec1702_3440_1_3071

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3551 :
    Nat :=
  ec1702_3440_1_143 ec1702_3440_1_3538

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3553 :
    Nat :=
  Nat.add ec1702_3440_1_3200 ec1702_3440_1_2080

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3554 :
    Nat :=
  Nat.add ec1702_3440_1_2832 ec1702_3440_1_2867

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3559 :
    Nat :=
  Nat.add ec1702_3440_1_2635 ec1702_3440_1_2988

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3560 :
    Nat :=
  ec1702_3440_1_132 ec1702_3440_1_3544

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3569 :
    Nat :=
  ec1702_3440_1_95 ec1702_3440_1_3559

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3573 :
    Nat :=
  Nat.add ec1702_3440_1_2955 ec1702_3440_1_2815

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3598 :
    Nat :=
  Nat.add ec1702_3440_1_2186 ec1702_3440_1_3279

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3619 :
    Nat :=
  ec1702_3440_1_26 ec1702_3440_1_3598

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3621 :
    Nat :=
  Nat.add ec1702_3440_1_2311 ec1702_3440_1_3274

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3630 :
    Nat :=
  ec1702_3440_1_95 ec1702_3440_1_3621

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3634 :
    Nat :=
  Nat.add ec1702_3440_1_2096 ec1702_3440_1_3359

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3646 :
    Nat :=
  ec1702_3440_1_132 ec1702_3440_1_3634

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3656 :
    Nat :=
  Nat.add ec1702_3440_1_2364 ec1702_3440_1_3349

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3668 :
    Nat :=
  Nat.add ec1702_3440_1_2713 ec1702_3440_1_3264

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3670 :
    Nat :=
  ec1702_3440_1_140 ec1702_3440_1_3656

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3680 :
    Nat :=
  ec1702_3440_1_26 ec1702_3440_1_3668

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3682 :
    Nat :=
  Nat.add ec1702_3440_1_3430 ec1702_3440_1_2240

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3685 :
    Nat :=
  Nat.add ec1702_3440_1_2666 ec1702_3440_1_3312

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3688 :
    Nat :=
  ec1702_3440_1_64 ec1702_3440_1_3682

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3692 :
    Nat :=
  Nat.mul (Nat.succ (nat_lit 47)) ec1702_3440_1_3685

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3693 :
    Nat :=
  Nat.add ec1702_3440_1_2391 ec1702_3440_1_3414

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3708 :
    Nat :=
  ec1702_3440_1_95 ec1702_3440_1_3693

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3778 :
    Nat :=
  Nat.add ec1702_3440_1_2865 ec1702_3440_1_3472

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3785 :
    Nat :=
  ec1702_3440_1_26 ec1702_3440_1_3778

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3793 :
    Nat :=
  Nat.add ec1702_3440_1_2715 ec1702_3440_1_3554

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3799 :
    Nat :=
  ec1702_3440_1_140 ec1702_3440_1_3793

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3807 :
    Nat :=
  Nat.add ec1702_3440_1_3270 ec1702_3440_1_3273

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3827 :
    Nat :=
  Nat.add ec1702_3440_1_2855 ec1702_3440_1_3573

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3834 :
    Nat :=
  Nat.add ec1702_3440_1_3172 ec1702_3440_1_3463

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3835 :
    Nat :=
  Nat.add ec1702_3440_1_3167 ec1702_3440_1_3459

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3856 :
    Nat :=
  Nat.add ec1702_3440_1_3368 ec1702_3440_1_3326

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3866 :
    Nat :=
  Nat.add ec1702_3440_1_3101 ec1702_3440_1_3551

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3873 :
    Nat :=
  Nat.add ec1702_3440_1_3272 ec1702_3440_1_3494

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3885 :
    Nat :=
  Nat.add ec1702_3440_1_3425 ec1702_3440_1_3400

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3888 :
    Nat :=
  Nat.add ec1702_3440_1_3406 ec1702_3440_1_3445

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3931 :
    Nat :=
  Nat.add ec1702_3440_1_3496 ec1702_3440_1_3514

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3952 :
    Nat :=
  Nat.add ec1702_3440_1_3619 ec1702_3440_1_3446

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3969 :
    Nat :=
  Nat.add ec1702_3440_1_3688 ec1702_3440_1_3341

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3980 :
    Nat :=
  Nat.add ec1702_3440_1_3030 ec1702_3440_1_3807

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3994 :
    Nat :=
  Nat.add ec1702_3440_1_3423 ec1702_3440_1_3692

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4001 :
    Nat :=
  Nat.add ec1702_3440_1_2740 ec1702_3440_1_3873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4014 :
    Nat :=
  Nat.add ec1702_3440_1_3128 ec1702_3440_1_3835

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4021 :
    Nat :=
  Nat.add ec1702_3440_1_3799 ec1702_3440_1_3339

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4025 :
    Nat :=
  Nat.add ec1702_3440_1_3569 ec1702_3440_1_3708

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4038 :
    Nat :=
  Nat.add ec1702_3440_1_3630 ec1702_3440_1_3670

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4072 :
    Nat :=
  Nat.add ec1702_3440_1_3560 ec1702_3440_1_3785

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4090 :
    Nat :=
  Nat.add ec1702_3440_1_3499 ec1702_3440_1_3834

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4111 :
    Nat :=
  Nat.add ec1702_3440_1_3553 ec1702_3440_1_3866

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4131 :
    Nat :=
  Nat.add ec1702_3440_1_3540 ec1702_3440_1_3931

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4136 :
    Nat :=
  Nat.add ec1702_3440_1_3267 ec1702_3440_1_4001

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4138 :
    Nat :=
  Nat.add ec1702_3440_1_3646 ec1702_3440_1_3885

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4185 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4168 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4168 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4168 I A ec_h0 C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4196 :
    Nat :=
  Nat.add ec1702_3440_1_3680 ec1702_3440_1_3952

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4198 :
    Nat :=
  Nat.add ec1702_3440_1_3487 ec1702_3440_1_4025

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4205 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_385 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_516 (ec1702_3440_1_4201 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4206 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_525 (ec1702_3440_1_4201 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4207 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 12) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 12) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 12) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_385 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_605 (ec1702_3440_1_4201 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4208 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_591 (ec1702_3440_1_4201 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4210 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4209 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4209 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4209 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4209 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4211 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4209 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero) (@OfNat.ofNat.{0} Nat (nat_lit 0) (instOfNatNat (nat_lit 0))) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4209 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4260 :
    Nat :=
  Nat.add ec1702_3440_1_3980 ec1702_3440_1_3827

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4286 :
    Nat :=
  Nat.add ec1702_3440_1_3856 ec1702_3440_1_4014

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4298 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_619 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4299 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4301 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_619 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4302 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4303 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4300 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4307 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4300 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4300 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4321 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_312 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_545 (ec1702_3440_1_4311 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4323 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_569 (ec1702_3440_1_4311 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4324 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_348 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4325 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_312 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_588 (ec1702_3440_1_4311 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4326 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4327 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_509 (ec1702_3440_1_4311 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4328 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213704) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4329 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_348 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4342 :
    Nat :=
  Nat.add ec1702_3440_1_3994 ec1702_3440_1_4021

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4343 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_500 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4344 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4345 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4347 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_500 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4348 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4346 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4349 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4346 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4350 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4346 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4351 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4346 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4352 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4346 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4353 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n) ec1702_3440_1_214 (ec1702_3440_1_3547 I ec_h0 n) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_3814 I ec_h0 n ec1702_3440_1_214 (ec1702_3440_1_2562 I ec_h0 n) (ec1702_3440_1_3547 I ec_h0 n) (ec1702_3440_1_3812 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4362 :
    Nat :=
  Nat.add ec1702_3440_1_3888 ec1702_3440_1_4138

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4390 :
    Nat :=
  Nat.add ec1702_3440_1_3969 ec1702_3440_1_4131

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4401 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_1261 (ec1702_3440_1_3781 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3898 I A C n ec1702_3440_1_1261 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3781 I A C n) (ec1702_3440_1_3897 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4402 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)) (ec1702_3440_1_502 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1314 ec1702_3440_1_1261) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3899 I A C n ec1702_3440_1_1261 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3781 I A C n) (ec1702_3440_1_3897 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4414 :
    Nat :=
  Nat.add ec1702_3440_1_4038 ec1702_3440_1_4198

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4416 :
    Nat :=
  Nat.add ec1702_3440_1_4072 ec1702_3440_1_4196

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4429 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n) ec1702_3440_1_84 ec1702_3440_1_862 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n) ec1702_3440_1_84 (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_862 (ec1702_3440_1_3975 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4430 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3940 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_274 ec1702_3440_1_84) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3978 I A ec_h0 C n ec1702_3440_1_84 (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_862 (ec1702_3440_1_3975 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4431 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) ec1702_3440_1_334 ec1702_3440_1_2324 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3985 I A ec_h0 C n ec1702_3440_1_334 (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_2324 (ec1702_3440_1_3986 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4444 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3788 I ec_h0 n) ec1702_3440_1_96 (ec1702_3440_1_3242 I ec_h0 n) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_3814 I ec_h0 n ec1702_3440_1_96 (ec1702_3440_1_1771 n) (ec1702_3440_1_3242 I ec_h0 n) (ec1702_3440_1_4353 I ec_h0 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4456 :
    Nat :=
  Nat.add ec1702_3440_1_4090 ec1702_3440_1_4362

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4459 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) ec1702_3440_1_278 (ec1702_3440_1_4002 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4056 I A ec_h0 C n ec1702_3440_1_278 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_4002 I A ec_h0 C n) (ec1702_3440_1_4058 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4460 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) ec1702_3440_1_373 ec1702_3440_1_2331 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4062 I A ec_h0 C n ec1702_3440_1_373 (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_2331 (ec1702_3440_1_4059 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4483 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1379 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4484 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4485 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 516508834063867446040) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 516508834063867446040) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 516508834063867446040) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4486 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4488 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4487 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4489 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4487 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4490 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4487 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4491 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4487 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4492 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4487 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4493 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4487 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4494 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4487 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4508 :
    Nat :=
  Nat.add ec1702_3440_1_4111 ec1702_3440_1_4414

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4512 :
    Nat :=
  Nat.add ec1702_3440_1_4342 ec1702_3440_1_4286

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4513 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_274 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3977 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213696)) (ec1702_3440_1_4429 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4516 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_1174 (ec1702_3440_1_3660 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3898 I A C n ec1702_3440_1_1174 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_3660 I A C n) (ec1702_3440_1_4401 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4520 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) ec1702_3440_1_243 ec1702_3440_1_1413 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3985 I A ec_h0 C n ec1702_3440_1_243 ec1702_3440_1_1342 ec1702_3440_1_1413 (ec1702_3440_1_4431 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4538 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n) ec1702_3440_1_214 (ec1702_3440_1_4028 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4206 I A ec_h0 C n ec1702_3440_1_214 (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_4028 I A ec_h0 C n) (ec1702_3440_1_4208 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4540 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) ec1702_3440_1_199 ec1702_3440_1_1422 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4062 I A ec_h0 C n ec1702_3440_1_199 ec1702_3440_1_1342 ec1702_3440_1_1422 (ec1702_3440_1_4460 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4541 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4542 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4544 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4545 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 29033985212416) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 29033985212416) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 29033985212416) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4546 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4549 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4550 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4551 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4553 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4554 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4571 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_1342 ec1702_3440_1_2348 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec1702_3440_1_1342) (Nat.mul n_1 ec1702_3440_1_2348) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4550 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_2348

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4572 :
    Nat :=
  Nat.add ec1702_3440_1_4390 ec1702_3440_1_4416

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4575 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16692) ec1702_3440_1_584 (ec1702_3440_1_3960 I A ec_h0 C n) ec1702_3440_1_8 ec1702_3440_1_768 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3985 I A ec_h0 C n ec1702_3440_1_8 ec1702_3440_1_493 ec1702_3440_1_768 (ec1702_3440_1_4520 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4581 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_1130 (ec1702_3440_1_3448 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3898 I A C n ec1702_3440_1_1130 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3448 n) (ec1702_3440_1_4516 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4598 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) ec1702_3440_1_61 ec1702_3440_1_732 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4056 I A ec_h0 C n ec1702_3440_1_61 (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_732 (ec1702_3440_1_4459 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4601 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) ec1702_3440_1_321 (ec1702_3440_1_4015 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4299 I A ec_h0 C n ec1702_3440_1_321 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4015 I A ec_h0 C n) (ec1702_3440_1_4302 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4606 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n)) (ec1702_3440_1_3940 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_312 ec1702_3440_1_201) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4321 I A ec_h0 C n ec1702_3440_1_201 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3995 I A ec_h0 C n) (ec1702_3440_1_4323 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4608 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n) ec1702_3440_1_201 (ec1702_3440_1_3995 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4327 I A ec_h0 C n ec1702_3440_1_201 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3995 I A ec_h0 C n) (ec1702_3440_1_4323 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4610 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) ec1702_3440_1_228 (ec1702_3440_1_3996 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4328 I A ec_h0 C n ec1702_3440_1_228 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3996 I A ec_h0 C n) (ec1702_3440_1_4326 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4615 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4609 I A ec_h0 C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4609 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4609 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4622 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) ec1702_3440_1_50 ec1702_3440_1_838 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4062 I A ec_h0 C n ec1702_3440_1_50 ec1702_3440_1_493 ec1702_3440_1_838 (ec1702_3440_1_4540 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4623 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_404) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3979 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_404 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_3976 I A ec_h0 C n)) (ec1702_3440_1_4513 I A ec_h0 C n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4627 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) ec1702_3440_1_310 (ec1702_3440_1_4031 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4345 I A ec_h0 C n ec1702_3440_1_310 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4031 I A ec_h0 C n) (ec1702_3440_1_4344 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4631 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) d t :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4633 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4634 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4635 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 2066035336255469786904) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 2066035336255469786904) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 2066035336255469786904) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4638 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4632 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4639 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4632 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4640 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4632 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4643 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_949 (ec1702_3440_1_3095 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3898 I A C n ec1702_3440_1_949 ec1702_3440_1_1332 (ec1702_3440_1_3095 n) (ec1702_3440_1_4581 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4648 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_597 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4060 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16820)) (ec1702_3440_1_4622 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4650 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_4201 I A ec_h0 C n) ec1702_3440_1_96 (ec1702_3440_1_3193 I A ec_h0 C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4206 I A ec_h0 C n ec1702_3440_1_96 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_3193 I A ec_h0 C) (ec1702_3440_1_4538 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4655 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_747 (ec1702_3440_1_2899 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3898 I A C n ec1702_3440_1_747 ec1702_3440_1_167 (ec1702_3440_1_2899 n) (ec1702_3440_1_4643 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4664 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) ec1702_3440_1_278 ec1702_3440_1_1867 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4299 I A ec_h0 C n ec1702_3440_1_278 (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1867 (ec1702_3440_1_4601 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4665 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n) ec1702_3440_1_101 ec1702_3440_1_765 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4327 I A ec_h0 C n ec1702_3440_1_101 (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_765 (ec1702_3440_1_4608 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4666 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) ec1702_3440_1_53 ec1702_3440_1_680 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4328 I A ec_h0 C n ec1702_3440_1_53 (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_680 (ec1702_3440_1_4610 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4667 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)) ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1314 ec1702_3440_1_531) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3899 I A C n ec1702_3440_1_531 ec1702_3440_1_1342 (ec1702_3440_1_2052 n) (ec1702_3440_1_4655 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4668 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_531 (ec1702_3440_1_2052 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3898 I A C n ec1702_3440_1_531 ec1702_3440_1_1342 (ec1702_3440_1_2052 n) (ec1702_3440_1_4655 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4669 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1314 ec1702_3440_1_531) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3900 I A C n ec1702_3440_1_531 ec1702_3440_1_1342 (ec1702_3440_1_2052 n) (ec1702_3440_1_4655 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4671 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) ec1702_3440_1_195 ec1702_3440_1_1858 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4345 I A ec_h0 C n ec1702_3440_1_195 (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_1858 (ec1702_3440_1_4627 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4673 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_346 (ec1702_3440_1_1638 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3898 I A C n ec1702_3440_1_346 ec1702_3440_1_182 (ec1702_3440_1_1638 n) (ec1702_3440_1_4668 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4679 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_619 (ec1702_3440_1_4293 I A ec_h0 C n) ec1702_3440_1_61 ec1702_3440_1_732 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4299 I A ec_h0 C n ec1702_3440_1_61 ec1702_3440_1_1342 ec1702_3440_1_732 (ec1702_3440_1_4664 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4680 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_1339 (ec1702_3440_1_4451 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_1339 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4451 I A ec_h0 C n) (ec1702_3440_1_4486 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4681 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_280 (ec1702_3440_1_1252 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3898 I A C n ec1702_3440_1_280 ec1702_3440_1_165 (ec1702_3440_1_1252 n) (ec1702_3440_1_4673 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4682 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_348 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4324 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13213704)) (ec1702_3440_1_4666 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4684 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) ec1702_3440_1_157 ec1702_3440_1_807 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4345 I A ec_h0 C n ec1702_3440_1_157 ec1702_3440_1_1342 ec1702_3440_1_807 (ec1702_3440_1_4671 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4687 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n) ec1702_3440_1_76 (ec1702_3440_1_433 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3898 I A C n ec1702_3440_1_76 ec1702_3440_1_306 (ec1702_3440_1_433 n) (ec1702_3440_1_4681 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4692 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 117520) ec1702_3440_1_1314 (ec1702_3440_1_3867 I A C n)) (ec1702_3440_1_60 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1314 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3899 I A C n (nat_lit 1) (ec1702_3440_1_60 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 117520)) (ec1702_3440_1_4687 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4697 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_500 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4347 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 8884)) (ec1702_3440_1_4684 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4700 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1854 (ec1702_3440_1_4529 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1854 (ec1702_3440_1_1771 n) (ec1702_3440_1_4529 I A ec_h0 C n) (ec1702_3440_1_4544 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4718 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_1281 (ec1702_3440_1_4404 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_1281 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_4404 I A ec_h0 C n) (ec1702_3440_1_4680 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4724 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1806 (ec1702_3440_1_4621 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1806 (ec1702_3440_1_3075 I A ec_h0 C n) (ec1702_3440_1_4621 I A ec_h0 C n) (ec1702_3440_1_4634 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4737 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1802 (ec1702_3440_1_4452 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1802 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4452 I A ec_h0 C n) (ec1702_3440_1_4700 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4744 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (ec1702_3440_1_3940 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379 ec1702_3440_1_1195) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_1195 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_4199 I A ec_h0 C n) (ec1702_3440_1_4718 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4745 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_1195 (ec1702_3440_1_4199 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_1195 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_4199 I A ec_h0 C n) (ec1702_3440_1_4718 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4762 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_1095 (ec1702_3440_1_4155 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_1095 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4155 I A ec_h0 C n) (ec1702_3440_1_4745 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4773 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1744 (ec1702_3440_1_4370 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1744 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4370 I A ec_h0 C n) (ec1702_3440_1_4737 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4777 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1741 (ec1702_3440_1_4600 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1741 (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_4600 I A ec_h0 C n) (ec1702_3440_1_4724 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4781 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 8) (ec1702_3440_1_1108 I A C n))) (Nat.mul (nat_lit 8) ec1702_3440_1_1948) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4490 I A ec_h0 C n (ec1702_3440_1_1108 I A C n) ec1702_3440_1_1948 (nat_lit 8) (ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_1095 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4155 I A ec_h0 C n) (ec1702_3440_1_4745 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4784 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_1754 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C)) (Nat.add ec1702_3440_1_1927 ec1702_3440_1_1754) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4488 I A ec_h0 C n (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_1927 ec1702_3440_1_1754 (ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_1095 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4155 I A ec_h0 C n) (ec1702_3440_1_4745 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4786 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.mul (Nat.succ (nat_lit 2303)) ec1702_3440_1_3110) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3906 I A C n ec1702_3440_1_3110 Bool.false (nat_lit 2303) (ec1702_3440_1_3908 I A C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_2710 ec1702_3440_1_1546 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_3901 I A C n) ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_1821 ec1702_3440_1_1607 (ec1702_3440_1_3909 I A C n ec1702_3440_1_167 ec1702_3440_1_1729 (nat_lit 1) (ec1702_3440_1_3900 I A C n ec1702_3440_1_747 ec1702_3440_1_167 (ec1702_3440_1_2899 n) (ec1702_3440_1_4643 I A C n))) (ec1702_3440_1_3900 I A C n ec1702_3440_1_346 ec1702_3440_1_182 (ec1702_3440_1_1638 n) (ec1702_3440_1_4668 I A C n))) (ec1702_3440_1_3899 I A C n ec1702_3440_1_280 ec1702_3440_1_165 (ec1702_3440_1_1252 n) (ec1702_3440_1_4673 I A C n)) ec1702_3440_1_892)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4797 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n)) (Nat.add ec1702_3440_1_2061 ec1702_3440_1_2122) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4488 I A ec_h0 C n (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_2002 I A C n) ec1702_3440_1_2061 ec1702_3440_1_2122 (ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_1281 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_4404 I A ec_h0 C n) (ec1702_3440_1_4680 I A ec_h0 C n)) (ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_1339 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4451 I A ec_h0 C n) (ec1702_3440_1_4486 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4800 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4300 I A ec_h0 C n) (Nat.add ec1702_3440_1_1056 ec1702_3440_1_1721) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4307 I A ec_h0 C n (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_3894 I A ec_h0 C n) ec1702_3440_1_1056 ec1702_3440_1_1721 (ec1702_3440_1_4301 I A ec_h0 C n ec1702_3440_1_278 (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1867 (ec1702_3440_1_4601 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4300 I A ec_h0 C n) (ec1702_3440_1_3849 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_1221 ec1702_3440_1_1140 (ec1702_3440_1_4298 I A ec_h0 C n ec1702_3440_1_321 (ec1702_3440_1_3849 I A ec_h0 C n) (ec1702_3440_1_4015 I A ec_h0 C n) (ec1702_3440_1_4302 I A ec_h0 C n)) (ec1702_3440_1_4303 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_951 (nat_lit 1) (ec1702_3440_1_4298 I A ec_h0 C n ec1702_3440_1_61 ec1702_3440_1_1342 ec1702_3440_1_732 (ec1702_3440_1_4664 I A ec_h0 C n))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4802 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4320 I A ec_h0 C n) (Nat.add ec1702_3440_1_824 ec1702_3440_1_1363) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4320 I A ec_h0 C n) (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) ec1702_3440_1_824 ec1702_3440_1_1363 (ec1702_3440_1_4325 I A ec_h0 C n ec1702_3440_1_101 (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_765 (ec1702_3440_1_4608 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4320 I A ec_h0 C n) ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_585 ec1702_3440_1_1004 (ec1702_3440_1_4321 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_4665 I A ec_h0 C n)) (ec1702_3440_1_4606 I A ec_h0 C n)) (ec1702_3440_1_3947 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4803 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4322 I A ec_h0 C n) (Nat.add ec1702_3440_1_748 ec1702_3440_1_1389) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4322 I A ec_h0 C n) (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) ec1702_3440_1_748 ec1702_3440_1_1389 (ec1702_3440_1_4329 I A ec_h0 C n ec1702_3440_1_53 (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_680 (ec1702_3440_1_4610 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4322 I A ec_h0 C n) ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_568 ec1702_3440_1_952 (ec1702_3440_1_4682 I A ec_h0 C n) (ec1702_3440_1_4324 I A ec_h0 C n ec1702_3440_1_228 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3996 I A ec_h0 C n) (ec1702_3440_1_4326 I A ec_h0 C n))) (ec1702_3440_1_3947 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4813 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (ec1702_3440_1_3956 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379 ec1702_3440_1_915) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_915 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3457 I A C n) (ec1702_3440_1_4762 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4814 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3956 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1379 ec1702_3440_1_915) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_915 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3457 I A C n) (ec1702_3440_1_4762 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4815 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_915 (ec1702_3440_1_3457 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_915 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3457 I A C n) (ec1702_3440_1_4762 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4821 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) ec1702_3440_1_2789 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_3157 ec1702_3440_1_2789) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3903 I A C n ec1702_3440_1_3157 ec1702_3440_1_2789 Bool.false Bool.false (ec1702_3440_1_4786 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4823 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_2286 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3091 I A ec_h0 C n) (ec1702_3440_1_3940 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2906 ec1702_3440_1_2286) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4638 I A ec_h0 C n (ec1702_3440_1_3091 I A ec_h0 C n) (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_2906 ec1702_3440_1_2286 (ec1702_3440_1_4639 I A ec_h0 C n (ec1702_3440_1_3075 I A ec_h0 C n) ec1702_3440_1_2875 (nat_lit 8) (ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1806 (ec1702_3440_1_3075 I A ec_h0 C n) (ec1702_3440_1_4621 I A ec_h0 C n) (ec1702_3440_1_4634 I A ec_h0 C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4849 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4320 I A ec_h0 C n) ec1702_3440_1_1384 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4320 I A ec_h0 C n) (Nat.add ec1702_3440_1_1827 ec1702_3440_1_1384) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4320 I A ec_h0 C n) ec1702_3440_1_1827 ec1702_3440_1_1384 Bool.false Bool.false (ec1702_3440_1_4802 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4873 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_1420 I A C) ec1702_3440_1_1796 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1176 I A C n) (ec1702_3440_1_1420 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1980 ec1702_3440_1_1796) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4493 I A ec_h0 C n (ec1702_3440_1_1176 I A C n) (ec1702_3440_1_1420 I A C) ec1702_3440_1_1980 ec1702_3440_1_1796 (ec1702_3440_1_4781 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4875 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) (Nat.add ec1702_3440_1_1050 ec1702_3440_1_1723) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4348 I A ec_h0 C n (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) ec1702_3440_1_1050 ec1702_3440_1_1723 (ec1702_3440_1_4343 I A ec_h0 C n ec1702_3440_1_195 (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_1858 (ec1702_3440_1_4627 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4346 I A ec_h0 C n) (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_1218 ec1702_3440_1_1066 (ec1702_3440_1_4347 I A ec_h0 C n ec1702_3440_1_310 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4031 I A ec_h0 C n) (ec1702_3440_1_4344 I A ec_h0 C n)) (ec1702_3440_1_4352 I A ec_h0 C n ec1702_3440_1_1342 ec1702_3440_1_957 (nat_lit 1) (ec1702_3440_1_4347 I A ec_h0 C n ec1702_3440_1_157 ec1702_3440_1_1342 ec1702_3440_1_807 (ec1702_3440_1_4671 I A ec_h0 C n))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4897 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (ec1702_3440_1_1420 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379 ec1702_3440_1_757) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_757 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3122 I A C n) (ec1702_3440_1_4815 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4898 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1420 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1379 ec1702_3440_1_757) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_757 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3122 I A C n) (ec1702_3440_1_4815 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4899 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_757 (ec1702_3440_1_3122 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_757 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3122 I A C n) (ec1702_3440_1_4815 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4901 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1691 (ec1702_3440_1_4339 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1691 ec1702_3440_1_1332 (ec1702_3440_1_4339 I A ec_h0 C n) (ec1702_3440_1_4773 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4902 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_1691) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1691 ec1702_3440_1_1332 (ec1702_3440_1_4339 I A ec_h0 C n) (ec1702_3440_1_4773 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4911 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_1627 ec1702_3440_1_2590) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3903 I A C n ec1702_3440_1_1627 ec1702_3440_1_2590 Bool.true Bool.false (ec1702_3440_1_3906 I A C n ec1702_3440_1_1545 Bool.true (nat_lit 7265) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3901 I A C n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1451 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_3901 I A C n)) (ec1702_3440_1_3899 I A C n ec1702_3440_1_76 ec1702_3440_1_306 (ec1702_3440_1_433 n) (ec1702_3440_1_4681 I A C n)) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule)) (ec1702_3440_1_3906 I A C n ec1702_3440_1_2480 Bool.false (nat_lit 7265) (ec1702_3440_1_3908 I A C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_1469 ec1702_3440_1_1692 (ec1702_3440_1_3900 I A C n ec1702_3440_1_76 ec1702_3440_1_306 (ec1702_3440_1_433 n) (ec1702_3440_1_4681 I A C n)) (ec1702_3440_1_4667 I A C n) ec1702_3440_1_1706))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4913 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) ec1702_3440_1_3472 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2865 ec1702_3440_1_3472) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4546 I A ec_h0 C n (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) ec1702_3440_1_2865 ec1702_3440_1_3472 (ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1744 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4370 I A ec_h0 C n) (ec1702_3440_1_4737 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4930 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) ec1702_3440_1_2743 → @Eq.{1} Real (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1853 ec1702_3440_1_2743) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4492 I A ec_h0 C n (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) ec1702_3440_1_1853 ec1702_3440_1_2743 (ec1702_3440_1_4814 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4933 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_2778 ec1702_3440_1_2736) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3903 I A C n ec1702_3440_1_2778 ec1702_3440_1_2736 Bool.false Bool.false (ec1702_3440_1_3906 I A C n ec1702_3440_1_2711 Bool.false (nat_lit 2303) (ec1702_3440_1_3908 I A C n ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_1665 ec1702_3440_1_1760 (ec1702_3440_1_4669 I A C n) (ec1702_3440_1_3899 I A C n ec1702_3440_1_747 ec1702_3440_1_167 (ec1702_3440_1_2899 n) (ec1702_3440_1_4643 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true))) (ec1702_3440_1_3906 I A C n ec1702_3440_1_2677 Bool.false (nat_lit 2303) (ec1702_3440_1_3908 I A C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_1552 ec1702_3440_1_1807 (ec1702_3440_1_3900 I A C n ec1702_3440_1_280 ec1702_3440_1_165 (ec1702_3440_1_1252 n) (ec1702_3440_1_4673 I A C n)) (ec1702_3440_1_3899 I A C n ec1702_3440_1_949 ec1702_3440_1_1332 (ec1702_3440_1_3095 n) (ec1702_3440_1_4581 I A C n)) ec1702_3440_1_1508))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4941 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) ec1702_3440_1_3822 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_3081 ec1702_3440_1_3822) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3903 I A C n ec1702_3440_1_3081 ec1702_3440_1_3822 Bool.true Bool.false (ec1702_3440_1_4911 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4963 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_331 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1379 ec1702_3440_1_506) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_506 (ec1702_3440_1_331 I A C) (ec1702_3440_1_2898 I A C n) (ec1702_3440_1_4899 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4964 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (ec1702_3440_1_331 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379 ec1702_3440_1_506) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_506 (ec1702_3440_1_331 I A C) (ec1702_3440_1_2898 I A C n) (ec1702_3440_1_4899 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4965 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_506 (ec1702_3440_1_2898 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_506 (ec1702_3440_1_331 I A C) (ec1702_3440_1_2898 I A C n) (ec1702_3440_1_4899 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4966 :
    ∀ (I : Type) (ec_h0 : Fintype.{0} I) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3811 I ec_h0 n) (Nat.add ec1702_3440_1_1115 ec1702_3440_1_1784) (Bool.or Bool.false Bool.false) :=
  fun (I : Type) (ec_h0 : Fintype.{0} I) (n : Real) ↦ ec1702_3440_1_3816 I ec_h0 n ec1702_3440_1_1115 ec1702_3440_1_1784 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_3811 I ec_h0 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2562 I ec_h0 n) (nat_lit 0) ec1702_3440_1_933 (ec1702_3440_1_3817 I ec_h0 n) (ec1702_3440_1_3813 I ec_h0 n ec1702_3440_1_214 (ec1702_3440_1_2562 I ec_h0 n) (ec1702_3440_1_3547 I ec_h0 n) (ec1702_3440_1_3812 I ec_h0 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 12) ec1702_3440_1_385 (ec1702_3440_1_3452 I ec_h0 n) ec1702_3440_1_2633 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2562 I ec_h0 n) (nat_lit 0) ec1702_3440_1_989 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_3515 I ec_h0 n)) (ec1702_3440_1_3519 I ec_h0 n ec1702_3440_1_214 (ec1702_3440_1_2562 I ec_h0 n) (ec1702_3440_1_2689 I ec_h0 n) (ec1702_3440_1_3516 I ec_h0 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_3529 I ec_h0 n ec1702_3440_1_847 ec1702_3440_1_2242 Bool.false Bool.false (ec1702_3440_1_3535 I ec_h0 n (ec1702_3440_1_295 I ec_h0) (nat_lit 0) ec1702_3440_1_520 (ec1702_3440_1_3527 I ec_h0 n) (ec1702_3440_1_3518 I ec_h0 n (nat_lit 1) (ec1702_3440_1_295 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4318 I ec_h0 n)) (ec1702_3440_1_188 I ec_h0)) (ec1702_3440_1_3529 I ec_h0 n ec1702_3440_1_981 ec1702_3440_1_1816 Bool.false Bool.false (ec1702_3440_1_3535 I ec_h0 n (ec1702_3440_1_2190 I ec_h0 n) (nat_lit 0) ec1702_3440_1_816 (ec1702_3440_1_3527 I ec_h0 n) (ec1702_3440_1_3518 I ec_h0 n ec1702_3440_1_96 (ec1702_3440_1_2190 I ec_h0 n) (ec1702_3440_1_812 I ec_h0) (ec1702_3440_1_4120 I ec_h0 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_1774 I ec_h0 n) (ec1702_3440_1_2190 I ec_h0 n) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.mul_rules Bool.true (ec1702_3440_1_295 I ec_h0) (ec1702_3440_1_1315 n)).2.2.2.2.1 (ec1702_3440_1_188 I ec_h0) (ec1702_3440_1_1705 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec1702_3440_1_2190 I ec_h0 n) (ec1702_3440_1_1774 I ec_h0 n) (ec1702_3440_1_410 I ec_h0 (ec1702_3440_1_1771 n) (ec1702_3440_1_1315 n) (ec1702_3440_1_2190 I ec_h0 n) (ec1702_3440_1_1774 I ec_h0 n) (ec1702_3440_1_2216 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_1774 I ec_h0 n)) (ec1702_3440_1_3080 n))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_3515 I ec_h0 n) (ec1702_3440_1_2376 I ec_h0 n) (ec1702_3440_1_2562 I ec_h0 n) ec1702_3440_1_1312 ec1702_3440_1_933 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_3515 I ec_h0 n) (ec1702_3440_1_295 I ec_h0) (ec1702_3440_1_2190 I ec_h0 n) ec1702_3440_1_546 ec1702_3440_1_683 (ec1702_3440_1_3519 I ec_h0 n (nat_lit 1) (ec1702_3440_1_295 I ec_h0) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4318 I ec_h0 n)) (ec1702_3440_1_3519 I ec_h0 n ec1702_3440_1_96 (ec1702_3440_1_2190 I ec_h0 n) (ec1702_3440_1_812 I ec_h0) (ec1702_3440_1_4120 I ec_h0 n))) (ec1702_3440_1_3518 I ec_h0 n ec1702_3440_1_214 (ec1702_3440_1_2562 I ec_h0 n) (ec1702_3440_1_2689 I ec_h0 n) (ec1702_3440_1_3516 I ec_h0 n)) (ec1702_3440_1_410 I ec_h0 (ec1702_3440_1_2137 n) (ec1702_3440_1_1995 n) (ec1702_3440_1_2562 I ec_h0 n) (ec1702_3440_1_2376 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_922 I ec_h0 (ec1702_3440_1_2137 n)) (ec1702_3440_1_2562 I ec_h0 n) (ec1702_3440_1_2848 I ec_h0 n) (ec1702_3440_1_364 I ec_h0 (ec1702_3440_1_2137 n) (ec1702_3440_1_1284 I ec_h0) (ec1702_3440_1_2573 n) (ec1702_3440_1_2848 I ec_h0 n) (ec1702_3440_1_322 I ec_h0) (ec1702_3440_1_2141 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306 (ec1702_3440_1_2573 n) (ec1702_3440_1_2573 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.left (ec1702_3440_1_2573 n)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_2137 n) (ec1702_3440_1_295 I ec_h0) (ec1702_3440_1_2573 n) (ec1702_3440_1_1284 I ec_h0) (ec1702_3440_1_2848 I ec_h0 n) (ec1702_3440_1_2141 n) (ec1702_3440_1_322 I ec_h0) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec1702_3440_1_295 I ec_h0) (ec1702_3440_1_2573 n) ec1702_3440_1_306 (ec1702_3440_1_2573 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec1702_3440_1_2573 n))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec1702_3440_1_295 I ec_h0) ec1702_3440_1_306 (ec1702_3440_1_1771 n) (ec1702_3440_1_295 I ec_h0) (ec1702_3440_1_2190 I ec_h0 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1284 I ec_h0) (ec1702_3440_1_295 I ec_h0) (ec1702_3440_1_1284 I ec_h0) (ec1702_3440_1_364 I ec_h0 ec1702_3440_1_306 (ec1702_3440_1_1284 I ec_h0) ec1702_3440_1_306 (ec1702_3440_1_1284 I ec_h0) (ec1702_3440_1_322 I ec_h0) ec1702_3440_1_395 (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.right (ec1702_3440_1_1284 I ec_h0))) (ec1702_3440_1_322 I ec_h0)) (ec1702_3440_1_2216 I ec_h0 n)) (ec1702_3440_1_1968 n))))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_3811 I ec_h0 n) (ec1702_3440_1_3125 I ec_h0 n) (ec1702_3440_1_3196 I ec_h0 n) ec1702_3440_1_1479 ec1702_3440_1_520 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_3811 I ec_h0 n) (ec1702_3440_1_1771 n) (ec1702_3440_1_2562 I ec_h0 n) ec1702_3440_1_683 ec1702_3440_1_989 (ec1702_3440_1_3809 I ec_h0 n ec1702_3440_1_96 (ec1702_3440_1_1771 n) (ec1702_3440_1_3242 I ec_h0 n) (ec1702_3440_1_4353 I ec_h0 n)) (ec1702_3440_1_3809 I ec_h0 n ec1702_3440_1_214 (ec1702_3440_1_2562 I ec_h0 n) (ec1702_3440_1_3547 I ec_h0 n) (ec1702_3440_1_3812 I ec_h0 n))) (ec1702_3440_1_3813 I ec_h0 n (nat_lit 1) (ec1702_3440_1_3196 I ec_h0 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4444 I ec_h0 n)) (ec1702_3440_1_3116 I ec_h0 n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4982 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_1859 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3956 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1787 ec1702_3440_1_1859) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4493 I A ec_h0 C n (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3956 I A ec_h0 C n) ec1702_3440_1_1787 ec1702_3440_1_1859 (ec1702_3440_1_4898 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4992 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_60 n) ec1702_3440_1_2745 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2837 ec1702_3440_1_2745) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4546 I A ec_h0 C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_2837 ec1702_3440_1_2745 (ec1702_3440_1_4902 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4998 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1681 (ec1702_3440_1_4576 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1681 (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_4576 I A ec_h0 C n) (ec1702_3440_1_4777 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5000 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2961 I A ec_h0 C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1857 ec1702_3440_1_1681) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4635 I A ec_h0 C n ec1702_3440_1_1681 (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_4576 I A ec_h0 C n) (ec1702_3440_1_4777 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5003 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4209 I A ec_h0 C n) (Nat.add ec1702_3440_1_847 ec1702_3440_1_1818) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4210 I A ec_h0 C n ec1702_3440_1_847 ec1702_3440_1_1818 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4209 I A ec_h0 C n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_3126 I A ec_h0 C) (nat_lit 0) ec1702_3440_1_520 (ec1702_3440_1_4211 I A ec_h0 C n) (ec1702_3440_1_4207 I A ec_h0 C n (nat_lit 1) (ec1702_3440_1_3126 I A ec_h0 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4650 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.chainWW OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_3126 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.nat_rules (ec1702_3440_1_2936 I A ec_h0 C)).1 (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.eqGe (ec1702_3440_1_3126 I A ec_h0 C) (ec1702_3440_1_2961 I A ec_h0 C) (ec1702_3440_1_3926 I A ec_h0 C)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4209 I A ec_h0 C n) (ec1702_3440_1_3828 I A ec_h0 C n) (ec1702_3440_1_3842 I A ec_h0 C n) ec1702_3440_1_1399 ec1702_3440_1_816 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4209 I A ec_h0 C n) (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_3126 I A ec_h0 C) ec1702_3440_1_989 ec1702_3440_1_546 (ec1702_3440_1_4205 I A ec_h0 C n ec1702_3440_1_214 (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_4028 I A ec_h0 C n) (ec1702_3440_1_4208 I A ec_h0 C n)) (ec1702_3440_1_4205 I A ec_h0 C n (nat_lit 1) (ec1702_3440_1_3126 I A ec_h0 C) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 12)) (ec1702_3440_1_4650 I A ec_h0 C n))) (ec1702_3440_1_4207 I A ec_h0 C n ec1702_3440_1_96 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_3193 I A ec_h0 C) (ec1702_3440_1_4538 I A ec_h0 C n)) (ec1702_3440_1_3829 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5017 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1623 (ec1702_3440_1_4315 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1623 ec1702_3440_1_167 (ec1702_3440_1_4315 I A ec_h0 C n) (ec1702_3440_1_4901 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5029 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 11) (ec1702_3440_1_331 I A C))) (Nat.mul (nat_lit 11) ec1702_3440_1_1746) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4490 I A ec_h0 C n (ec1702_3440_1_331 I A C) ec1702_3440_1_1746 (nat_lit 11) (ec1702_3440_1_4963 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5031 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (ec1702_3440_1_1582 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379 ec1702_3440_1_369) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_369 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1895 n) (ec1702_3440_1_4965 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5032 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_369 (ec1702_3440_1_1895 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_369 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1895 n) (ec1702_3440_1_4965 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5033 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1582 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1379 ec1702_3440_1_369) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_369 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1895 n) (ec1702_3440_1_4965 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5080 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) n (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379 ec1702_3440_1_207) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_207 n (ec1702_3440_1_1651 n) (ec1702_3440_1_5032 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5081 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_207 (ec1702_3440_1_1651 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_207 n (ec1702_3440_1_1651 n) (ec1702_3440_1_5032 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5082 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1379 ec1702_3440_1_207) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_207 n (ec1702_3440_1_1651 n) (ec1702_3440_1_5032 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5084 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_1582 I A C n) ec1702_3440_1_1676 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1819 ec1702_3440_1_1676) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4494 I A ec_h0 C n (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) ec1702_3440_1_1819 ec1702_3440_1_1676 (ec1702_3440_1_5029 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5086 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_1037 n) ec1702_3440_1_1512 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1037 n)) (Nat.add ec1702_3440_1_1676 ec1702_3440_1_1512) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4488 I A ec_h0 C n (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1037 n) ec1702_3440_1_1676 ec1702_3440_1_1512 (ec1702_3440_1_5031 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5088 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_1397 I A C n) ec1702_3440_1_2861 → @Eq.{1} Real (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1664 ec1702_3440_1_2861) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4492 I A ec_h0 C n (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) ec1702_3440_1_1664 ec1702_3440_1_2861 (ec1702_3440_1_5033 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5103 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4632 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2961 I A ec_h0 C))) (Nat.mul (nat_lit 2) ec1702_3440_1_2808) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4639 I A ec_h0 C n (ec1702_3440_1_2961 I A ec_h0 C) ec1702_3440_1_2808 (nat_lit 2) (ec1702_3440_1_5000 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5116 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_60 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_1553) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1553 (ec1702_3440_1_60 n) (ec1702_3440_1_4294 I A ec_h0 C n) (ec1702_3440_1_5017 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5117 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_60 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_1553) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1553 (ec1702_3440_1_60 n) (ec1702_3440_1_4294 I A ec_h0 C n) (ec1702_3440_1_5017 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5118 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1553 (ec1702_3440_1_4294 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1553 (ec1702_3440_1_60 n) (ec1702_3440_1_4294 I A ec_h0 C n) (ec1702_3440_1_5017 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5146 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_3002 ec1702_3440_1_3503) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3903 I A C n ec1702_3440_1_3002 ec1702_3440_1_3503 Bool.false Bool.false (ec1702_3440_1_3906 I A C n ec1702_3440_1_2958 Bool.false (nat_lit 127) (ec1702_3440_1_3908 I A C n (ec1702_3440_1_853 I A C) (ec1702_3440_1_1495 I A C) ec1702_3440_1_2076 ec1702_3440_1_1884 (ec1702_3440_1_3909 I A C n (ec1702_3440_1_502 I A C) ec1702_3440_1_1999 (nat_lit 20) (ec1702_3440_1_3900 I A C n ec1702_3440_1_1261 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3781 I A C n) (ec1702_3440_1_3897 I A C n))) (ec1702_3440_1_3899 I A C n ec1702_3440_1_1130 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3448 n) (ec1702_3440_1_4516 I A C n)) (ec1702_3440_1_1244 I A C))) (ec1702_3440_1_4933 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5155 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (ec1702_3440_1_1037 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379 ec1702_3440_1_2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4485 I A ec_h0 C n ec1702_3440_1_2 (ec1702_3440_1_1037 n) ec1702_3440_1_848 (ec1702_3440_1_5081 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5156 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) ec1702_3440_1_2 ec1702_3440_1_848 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4484 I A ec_h0 C n ec1702_3440_1_2 (ec1702_3440_1_1037 n) ec1702_3440_1_848 (ec1702_3440_1_5081 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5157 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1037 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1379 ec1702_3440_1_2) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_2 (ec1702_3440_1_1037 n) ec1702_3440_1_848 (ec1702_3440_1_5081 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5159 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) ec1702_3440_1_306 ec1702_3440_1_1485 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec1702_3440_1_306) (Nat.add ec1702_3440_1_1590 ec1702_3440_1_1485) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4488 I A ec_h0 C n n ec1702_3440_1_306 ec1702_3440_1_1590 ec1702_3440_1_1485 (ec1702_3440_1_5080 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5163 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_1754 → @LE.le.{0} Real Real.instLE n (ec1702_3440_1_331 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1606 ec1702_3440_1_1754) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4494 I A ec_h0 C n n (ec1702_3440_1_331 I A C) ec1702_3440_1_1606 ec1702_3440_1_1754 (ec1702_3440_1_5082 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5173 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 516508834063867446040) ec1702_3440_1_1379 (Nat.add (Nat.add ec1702_3440_1_4136 ec1702_3440_1_4260) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_2072) ec1702_3440_1_1987)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4136 ec1702_3440_1_4260) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3940 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_3842 I A ec_h0 C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n) (Nat.add ec1702_3440_1_4136 ec1702_3440_1_4260) (ec1702_3440_1_3940 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_3842 I A ec_h0 C n)) ec1702_3440_1_1987 (Nat.mul (nat_lit 2) ec1702_3440_1_2072) (ec1702_3440_1_4744 I A ec_h0 C n) (ec1702_3440_1_4490 I A ec_h0 C n (ec1702_3440_1_3842 I A ec_h0 C n) ec1702_3440_1_2072 (nat_lit 2) (ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_1281 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_4404 I A ec_h0 C n) (ec1702_3440_1_4680 I A ec_h0 C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5174 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 516508834063867446040) ec1702_3440_1_1379 (Nat.add (Nat.add ec1702_3440_1_4136 ec1702_3440_1_4260) (Nat.mul (Nat.succ (nat_lit 9)) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_2072) ec1702_3440_1_1987)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4136 ec1702_3440_1_4260) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3940 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_3842 I A ec_h0 C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5173 I A ec_h0 C n (nat_lit 9)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5175 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4136 ec1702_3440_1_4260) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3940 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_3842 I A ec_h0 C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5174 I A ec_h0 C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5176 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4136 ec1702_3440_1_4260) Bool.true → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3940 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_3842 I A ec_h0 C n)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5175 I A ec_h0 C n Bool.true

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5188 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1596 (ec1702_3440_1_4573 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1596 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4573 I A ec_h0 C n) (ec1702_3440_1_4998 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5207 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1379 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4485 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 516508834063867446040)) (ec1702_3440_1_5156 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5208 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 516508834063867446040) ec1702_3440_1_1379 (ec1702_3440_1_4480 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1379 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4483 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 516508834063867446040)) (ec1702_3440_1_5156 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5209 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2682 → @LE.le.{0} Real Real.instLE (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2746 ec1702_3440_1_2682) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4546 I A ec_h0 C n (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) ec1702_3440_1_2746 ec1702_3440_1_2682 (ec1702_3440_1_5116 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5216 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_444 n) ec1702_3440_1_2392 → @Eq.{1} Real (ec1702_3440_1_1037 n) (ec1702_3440_1_444 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1531 ec1702_3440_1_2392) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4492 I A ec_h0 C n (ec1702_3440_1_1037 n) (ec1702_3440_1_444 n) ec1702_3440_1_1531 ec1702_3440_1_2392 (ec1702_3440_1_5157 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5217 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_3157 ec1702_3440_1_2789) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4821 I A C n (ec1702_3440_1_3906 I A C n ec1702_3440_1_2701 Bool.false (nat_lit 8) (ec1702_3440_1_3910 I A C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_1733 ec1702_3440_1_1690 (ec1702_3440_1_3909 I A C n ec1702_3440_1_1342 ec1702_3440_1_1665 (nat_lit 594) (ec1702_3440_1_4669 I A C n)) (ec1702_3440_1_3907 I A C n ec1702_3440_1_182 ec1702_3440_1_1616 (nat_lit 256) (ec1702_3440_1_3899 I A C n ec1702_3440_1_346 ec1702_3440_1_182 (ec1702_3440_1_1638 n) (ec1702_3440_1_4668 I A C n))) ec1702_3440_1_899))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5234 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1463 (ec1702_3440_1_4188 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1463 (ec1702_3440_1_3086 I A ec_h0 C n) (ec1702_3440_1_4188 I A ec_h0 C n) (ec1702_3440_1_5118 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5251 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) ec1702_3440_1_3871 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_3631 ec1702_3440_1_3871) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3903 I A C n ec1702_3440_1_3631 ec1702_3440_1_3871 Bool.false Bool.false (ec1702_3440_1_5217 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5263 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 18446744073709551616) ec1702_3440_1_306)) (Nat.mul (nat_lit 18446744073709551616) ec1702_3440_1_1472) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4490 I A ec_h0 C n ec1702_3440_1_306 ec1702_3440_1_1472 (nat_lit 18446744073709551616) (ec1702_3440_1_5208 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5270 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_1987 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n)) (Nat.add ec1702_3440_1_1485 ec1702_3440_1_1987) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4488 I A ec_h0 C n ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_1485 ec1702_3440_1_1987 (ec1702_3440_1_5207 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5291 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3932 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1974 ec1702_3440_1_3067) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4492 I A ec_h0 C n (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_3932 I A ec_h0 C n) ec1702_3440_1_1974 ec1702_3440_1_3067 (ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_1195 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_4199 I A ec_h0 C n) (ec1702_3440_1_4718 I A ec_h0 C n)) (ec1702_3440_1_4797 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5304 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1974 ec1702_3440_1_3067) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5291 I A ec_h0 C n (ec1702_3440_1_3933 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5308 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1485) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4493 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1485 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4487 I A ec_h0 C n)) (ec1702_3440_1_5207 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5309 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1485) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5308 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5315 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1382 (ec1702_3440_1_4130 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1382 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4130 I A ec_h0 C n) (ec1702_3440_1_5234 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5317 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (ec1702_3440_1_502 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_1382) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1382 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4130 I A ec_h0 C n) (ec1702_3440_1_5234 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5330 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_1987 → @LT.lt.{0} Real Real.instLT ec1702_3440_1_420 (ec1702_3440_1_3940 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1528 ec1702_3440_1_1987) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4493 I A ec_h0 C n ec1702_3440_1_420 (ec1702_3440_1_3940 I A ec_h0 C n) ec1702_3440_1_1528 ec1702_3440_1_1987 (ec1702_3440_1_5263 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5350 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1533 (ec1702_3440_1_4534 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1533 (ec1702_3440_1_3462 I A ec_h0 C n) (ec1702_3440_1_4534 I A ec_h0 C n) (ec1702_3440_1_5188 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5356 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 19)) ec1702_3440_1_3477) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4489 I A ec_h0 C n ec1702_3440_1_3477 Bool.false (nat_lit 19) (ec1702_3440_1_5304 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5359 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 129127208515966861288)) ec1702_3440_1_1540) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4489 I A ec_h0 C n ec1702_3440_1_1540 Bool.true (nat_lit 129127208515966861288) (ec1702_3440_1_5309 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5376 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1321 (ec1702_3440_1_4095 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1321 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_4095 I A ec_h0 C n) (ec1702_3440_1_5315 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5377 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1495 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1922 ec1702_3440_1_1321) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4542 I A ec_h0 C n ec1702_3440_1_1321 (ec1702_3440_1_1495 I A C) (ec1702_3440_1_4095 I A ec_h0 C n) (ec1702_3440_1_5315 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5425 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1176 I A C n) (ec1702_3440_1_1420 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1980 ec1702_3440_1_1796) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4873 I A ec_h0 C n (ec1702_3440_1_4897 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5426 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C)) (Nat.add ec1702_3440_1_1927 ec1702_3440_1_1754) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4784 I A ec_h0 C n (ec1702_3440_1_4964 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5438 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1258 (ec1702_3440_1_4009 I ec_h0 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1258 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4009 I ec_h0 n) (ec1702_3440_1_5376 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5441 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_2871 → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3961 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2608 ec1702_3440_1_2871) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4553 I A ec_h0 C n (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3961 I A ec_h0 C n) ec1702_3440_1_2608 ec1702_3440_1_2871 (ec1702_3440_1_5377 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5443 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3956 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1787 ec1702_3440_1_1859) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4982 I A ec_h0 C n (ec1702_3440_1_4813 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5451 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1444 (ec1702_3440_1_4530 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1444 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_4530 I A ec_h0 C n) (ec1702_3440_1_5350 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5496 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1210 (ec1702_3440_1_3959 I ec_h0 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1210 (ec1702_3440_1_440 I ec_h0) (ec1702_3440_1_3959 I ec_h0 n) (ec1702_3440_1_5438 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5513 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_306 (ec1702_3440_1_3940 I A ec_h0 C n)) (Nat.add ec1702_3440_1_1485 ec1702_3440_1_1987) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5270 I A ec_h0 C n (ec1702_3440_1_4744 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5543 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n) ec1702_3440_1_1093 (ec1702_3440_1_3929 I ec_h0 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4541 I A ec_h0 C n ec1702_3440_1_1093 ec1702_3440_1_182 (ec1702_3440_1_3929 I ec_h0 n) (ec1702_3440_1_5496 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5552 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1406 (ec1702_3440_1_4522 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1406 (ec1702_3440_1_1037 n) (ec1702_3440_1_4522 I A ec_h0 C n) (ec1702_3440_1_5451 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5554 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT ec1702_3440_1_420 (ec1702_3440_1_3940 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1528 ec1702_3440_1_1987) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5330 I A ec_h0 C n (ec1702_3440_1_4744 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5583 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_3081 ec1702_3440_1_3822) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4941 I A C n (ec1702_3440_1_5146 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5592 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 29033985212416) ec1702_3440_1_1922 (ec1702_3440_1_4536 I A ec_h0 C n)) ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1922 ec1702_3440_1_972) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_972 ec1702_3440_1_1342 (ec1702_3440_1_3861 I ec_h0 n) (ec1702_3440_1_5543 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5609 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2837 ec1702_3440_1_2745) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4992 I A ec_h0 C n (ec1702_3440_1_5117 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5610 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE n (ec1702_3440_1_331 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1606 ec1702_3440_1_1754) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5163 I A ec_h0 C n (ec1702_3440_1_4964 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5611 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1606 ec1702_3440_1_1754) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5610 I A ec_h0 C n (ec1702_3440_1_627 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5612 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1819 ec1702_3440_1_1676) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5084 I A ec_h0 C n (ec1702_3440_1_5031 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5618 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) ec1702_3440_1_4123 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3901 I A C n) (Nat.add ec1702_3440_1_4003 ec1702_3440_1_4123) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3903 I A C n ec1702_3440_1_4003 ec1702_3440_1_4123 Bool.true Bool.false (ec1702_3440_1_5583 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5631 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 1) ec1702_3440_1_1342) (Nat.mul (nat_lit 1) ec1702_3440_1_2348) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4571 I A ec_h0 C n (nat_lit 1) (ec1702_3440_1_5592 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5636 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2837 ec1702_3440_1_2745) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5609 I A ec_h0 C n (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5640 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 19)) ec1702_3440_1_2685) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4489 I A ec_h0 C n ec1702_3440_1_2685 Bool.false (nat_lit 19) (ec1702_3440_1_5611 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5641 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1305 (ec1702_3440_1_4506 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1305 (ec1702_3440_1_3126 I A ec_h0 C) (ec1702_3440_1_4506 I A ec_h0 C n) (ec1702_3440_1_5552 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5668 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1037 n)) (Nat.add ec1702_3440_1_1676 ec1702_3440_1_1512) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5086 I A ec_h0 C n (ec1702_3440_1_5155 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5672 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) ec1702_3440_1_3873 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_2740 ec1702_3440_1_3873) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4491 I A ec_h0 C n ec1702_3440_1_2740 ec1702_3440_1_3873 Bool.false Bool.false (ec1702_3440_1_5640 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5677 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 549755813887)) ec1702_3440_1_3526) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3526 Bool.false (nat_lit 549755813887) (ec1702_3440_1_5636 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5704 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1495 I A C) (ec1702_3440_1_3961 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2608 ec1702_3440_1_2871) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5441 I A ec_h0 C n (ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1744 (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_4370 I A ec_h0 C n) (ec1702_3440_1_4737 I A ec_h0 C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5719 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1273 (ec1702_3440_1_4455 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1273 (ec1702_3440_1_3466 I A ec_h0 C n) (ec1702_3440_1_4455 I A ec_h0 C n) (ec1702_3440_1_5641 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5724 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4487 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add n ec1702_3440_1_306) (Nat.add ec1702_3440_1_1590 ec1702_3440_1_1485) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5159 I A ec_h0 C n (ec1702_3440_1_5207 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5725 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3931 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3540 ec1702_3440_1_3931) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3540 ec1702_3440_1_3931 Bool.false Bool.true (ec1702_3440_1_5677 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5773 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_2043 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_2106 ec1702_3440_1_2555) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4492 I A ec_h0 C n (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_2043 I A C n) ec1702_3440_1_2106 ec1702_3440_1_2555 (ec1702_3440_1_4483 I A ec_h0 C n ec1702_3440_1_1339 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4451 I A ec_h0 C n) (ec1702_3440_1_4486 I A ec_h0 C n)) (ec1702_3440_1_5668 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5782 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1201 (ec1702_3440_1_4440 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1201 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4440 I A ec_h0 C n) (ec1702_3440_1_5719 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5790 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_60 n) (ec1702_3440_1_502 I A C) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2746 ec1702_3440_1_2682) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5209 I A ec_h0 C n (ec1702_3440_1_5317 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5810 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1664 ec1702_3440_1_2861) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5088 I A ec_h0 C n (ec1702_3440_1_5426 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5811 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2746 ec1702_3440_1_2682) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5790 I A ec_h0 C n (ec1702_3440_1_4504 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5813 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3949 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1853 ec1702_3440_1_2743) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4930 I A ec_h0 C n (ec1702_3440_1_5513 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5815 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1853 ec1702_3440_1_2743) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5813 I A ec_h0 C n (ec1702_3440_1_3947 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5823 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4543 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401) (Nat.add ec1702_3440_1_2903 ec1702_3440_1_2393) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4551 I A ec_h0 C n (ec1702_3440_1_3944 I A ec_h0 C n) ec1702_3440_1_1401 ec1702_3440_1_2903 ec1702_3440_1_2393 (ec1702_3440_1_4545 I A ec_h0 C n ec1702_3440_1_1802 (ec1702_3440_1_3944 I A ec_h0 C n) (ec1702_3440_1_4452 I A ec_h0 C n) (ec1702_3440_1_4700 I A ec_h0 C n)) (ec1702_3440_1_5631 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5844 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_3842 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_1084) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_1084 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_4391 I A ec_h0 C n) (ec1702_3440_1_5782 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5846 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_1084 (ec1702_3440_1_4391 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_1084 (ec1702_3440_1_3842 I A ec_h0 C n) (ec1702_3440_1_4391 I A ec_h0 C n) (ec1702_3440_1_5782 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5855 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 2)) ec1702_3440_1_3251) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4489 I A ec_h0 C n ec1702_3440_1_3251 Bool.false (nat_lit 2) (ec1702_3440_1_5815 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5858 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 584115552255)) ec1702_3440_1_3473) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4549 I A ec_h0 C n ec1702_3440_1_3473 Bool.false (nat_lit 584115552255) (ec1702_3440_1_5811 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5876 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) ec1702_3440_1_3494 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_3272 ec1702_3440_1_3494) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4491 I A ec_h0 C n ec1702_3440_1_3272 ec1702_3440_1_3494 Bool.false Bool.false (ec1702_3440_1_5855 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5882 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) ec1702_3440_1_3514 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_3496 ec1702_3440_1_3514) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4554 I A ec_h0 C n ec1702_3440_1_3496 ec1702_3440_1_3514 Bool.false Bool.true (ec1702_3440_1_5858 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5894 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (ec1702_3440_1_3940 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 ec1702_3440_1_947) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n ec1702_3440_1_947 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_4149 I A ec_h0 C n) (ec1702_3440_1_5846 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5895 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_947 (ec1702_3440_1_4149 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_947 (ec1702_3440_1_3940 I A ec_h0 C n) (ec1702_3440_1_4149 I A ec_h0 C n) (ec1702_3440_1_5846 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5935 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2961 I A ec_h0 C))) (Nat.mul (nat_lit 2) ec1702_3440_1_2808) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (Nat.add (Nat.add ec1702_3440_1_4508 ec1702_3440_1_4512) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_2808) ec1702_3440_1_2340)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4508 ec1702_3440_1_4512) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3842 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2961 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) (Nat.add ec1702_3440_1_4508 ec1702_3440_1_4512) (ec1702_3440_1_3842 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2961 I A ec_h0 C)) ec1702_3440_1_2340 (Nat.mul (nat_lit 2) ec1702_3440_1_2808) (ec1702_3440_1_5844 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5941 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_781 (ec1702_3440_1_3434 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_781 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_3434 I A C n) (ec1702_3440_1_5895 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5990 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_632 (ec1702_3440_1_3094 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_632 (ec1702_3440_1_1420 I A C) (ec1702_3440_1_3094 I A C n) (ec1702_3440_1_5941 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6020 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_337 (ec1702_3440_1_2915 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_337 (ec1702_3440_1_331 I A C) (ec1702_3440_1_2915 I A C n) (ec1702_3440_1_5990 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6035 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_268 (ec1702_3440_1_2784 I A C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_268 n (ec1702_3440_1_2784 I A C n) (ec1702_3440_1_6020 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6038 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE (ec1702_3440_1_3961 I A ec_h0 C n) (ec1702_3440_1_3983 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4543 I A ec_h0 C n) (Nat.add ec1702_3440_1_2865 ec1702_3440_1_3472) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4913 I A ec_h0 C n (ec1702_3440_1_5823 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6042 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1037 n) (ec1702_3440_1_444 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1531 ec1702_3440_1_2392) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5216 I A ec_h0 C n (ec1702_3440_1_5724 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6043 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_1531 ec1702_3440_1_2392) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6042 I A ec_h0 C n (ec1702_3440_1_459 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6056 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 19)) ec1702_3440_1_2997) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4489 I A ec_h0 C n ec1702_3440_1_2997 Bool.false (nat_lit 19) (ec1702_3440_1_6043 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6059 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3091 I A ec_h0 C n) (ec1702_3440_1_3940 I A ec_h0 C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add ec1702_3440_1_2906 ec1702_3440_1_2286) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4823 I A ec_h0 C n (ec1702_3440_1_5894 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6063 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n) ec1702_3440_1_87 ec1702_3440_1_804 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4631 I A ec_h0 C n ec1702_3440_1_87 (ec1702_3440_1_2335 I A C n) ec1702_3440_1_804 (ec1702_3440_1_6035 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6076 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) ec1702_3440_1_3807 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_3030 ec1702_3440_1_3807) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4491 I A ec_h0 C n ec1702_3440_1_3030 ec1702_3440_1_3807 Bool.false Bool.false (ec1702_3440_1_6056 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6084 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1857 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4633 I A ec_h0 C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2066035336255469786904)) (ec1702_3440_1_6063 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6113 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1928) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4638 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1928 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4632 I A ec_h0 C n)) (ec1702_3440_1_6084 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6114 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_1928) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6113 I A ec_h0 C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6124 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (Nat.add (Nat.add ec1702_3440_1_4508 ec1702_3440_1_4512) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_2808) ec1702_3440_1_2340)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4508 ec1702_3440_1_4512) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3842 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2961 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5935 I A ec_h0 C n (ec1702_3440_1_5103 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6125 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (Nat.add (Nat.add ec1702_3440_1_4508 ec1702_3440_1_4512) (Nat.mul (Nat.succ (nat_lit 67)) (Nat.add (Nat.mul (nat_lit 2) ec1702_3440_1_2808) ec1702_3440_1_2340)))) Bool.true → ∀ (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4508 ec1702_3440_1_4512) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3842 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2961 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6124 I A ec_h0 C n (nat_lit 67)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6126 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (s : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4508 ec1702_3440_1_4512) s → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3842 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2961 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6125 I A ec_h0 C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6127 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 2066035336255469786904) ec1702_3440_1_1857 (ec1702_3440_1_4629 I A ec_h0 C n)) (Nat.add ec1702_3440_1_4508 ec1702_3440_1_4512) Bool.true → @LE.le.{0} Real Real.instLE (ec1702_3440_1_3842 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 2) (ec1702_3440_1_2961 I A ec_h0 C)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6126 I A ec_h0 C n Bool.true

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6134 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4632 I A ec_h0 C n) (Nat.mul (Nat.succ (nat_lit 516508834063867445184)) ec1702_3440_1_1975) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4640 I A ec_h0 C n ec1702_3440_1_1975 Bool.true (nat_lit 516508834063867445184) (ec1702_3440_1_6114 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6145 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_3272 ec1702_3440_1_3494) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5876 I A ec_h0 C n (ec1702_3440_1_5356 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6311 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add ec1702_3440_1_2740 ec1702_3440_1_3873) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5672 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_6145 I A ec_h0 C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6585 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (y a b c : Real), @Eq.{1} Real (ec1702_3440_1_1429 I A C) a → @Eq.{1} Real y b → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) a b) c → @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1429 I A C) y) c :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_1461 I A C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6597 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (x : Real) (k n : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4168 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4168 I A ec_h0 C) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n x)) (Nat.mul n k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_4185 I A ec_h0 C

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6600 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4066 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6601 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_500 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4697 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6605 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4068 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6610 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_597 (nat_lit 1)) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4648 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6611 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) ec1702_3440_1_278 (ec1702_3440_1_4002 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4459 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6615 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13213704) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13213704) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13213704) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213704) ec1702_3440_1_348 (ec1702_3440_1_4312 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_348 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4329 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6617 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4489 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6621 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) ec1702_3440_1_1246 s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) (Nat.add ec1702_3440_1_1246 l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4012 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6625 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4487 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4491 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6627 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16820) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16820) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_597 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4060 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6628 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) (Nat.add (nat_lit 0) ec1702_3440_1_404) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4623 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6630 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4069 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6634 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_321 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4054 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6635 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13213696) ec1702_3440_1_274 (ec1702_3440_1_3963 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3940 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_274 ec1702_3440_1_84) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4430 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6637 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4311 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_312 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4325 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6643 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4059 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6646 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 16820) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 16820) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 16820) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_597 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4065 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6648 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) ec1702_3440_1_199 ec1702_3440_1_1422 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4540 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6649 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) ec1702_3440_1_614 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3976 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) ec1702_3440_1_614) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4005 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6651 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4352 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6652 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4063 I A ec_h0 C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4067 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6655 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8756) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8756) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8756) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8756) ec1702_3440_1_321 (ec1702_3440_1_4046 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_321 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4053 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6657 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16820) ec1702_3440_1_597 (ec1702_3440_1_4045 I A ec_h0 C n) ec1702_3440_1_373 ec1702_3440_1_2331 :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4460 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6660 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4346 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4349 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6665 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4350 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6666 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n b : Real), (@LE.le.{0} Real Real.instLE (ec1702_3440_1_3940 I A ec_h0 C n) b → False) → @LT.lt.{0} Real Real.instLT b (ec1702_3440_1_3940 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3941 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6667 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4346 I A ec_h0 C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4351 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6669 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 8884) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 8884) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 8884) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 8884) ec1702_3440_1_500 (ec1702_3440_1_4338 I A ec_h0 C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_500 d) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4343 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6670 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4063 I A ec_h0 C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4071 I A ec_h0 C n

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6671 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C)) → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_6584 I A C) (ec1702_3440_1_6622 I A ec_h0 C n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (h : Not (ec1702_3440_1_18 (ec1702_3440_1_3956 I A ec_h0 C n) (ec1702_3440_1_1420 I A C))) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Asym.realNLe (ec1702_3440_1_6622 I A ec_h0 C n) (ec1702_3440_1_6584 I A C) h

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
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
@[reducible] noncomputable def ec27162_7006_1_491 :
    Nat :=
  ec27162_7006_1_390 (nat_lit 1)

/-! ## Lift -/

end OAI.NumberTheory.EffectiveVojta.Jacobian.Gluing.Preparation
end
end


