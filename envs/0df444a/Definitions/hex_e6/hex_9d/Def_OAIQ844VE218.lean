-- Prove2me | Definitions.hex_e6.hex_9d.Def_OAIQ844VE218
-- name    : OAIQ844VE218
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-12-16T18:19:39.337583+00:00
-- url     : https://prove2.me/theorems/e69d8872-98f7-58cb-9b22-78c8f9f7d8b2
-- title:
--   Definitions bundle OAIQ844VE218 of the split of OpenAI, Vojta's conjecture and strong Bombieri-Lang
-- statement:
--   A definitions bundle of the split of OpenAI's proof of `OAI.NumberTheory.EffectiveVojta.Solvers.solve_correct`, `OAI.NumberTheory.EffectiveVojta.Solvers.prescribed_correct` and `OAI.NumberTheory.EffectiveVojta.Solvers.coverage`, carved from OpenAI's openai/math development (OpenAI, *Vojta's conjecture and strong Bombieri-Lang*, OpenAI Math Release, December 11, 2026, result family 383, [github.com/openai/math](https://github.com/openai/math) at commit 0a7d702, Apache License 2.0) and ported to Lean 4.33.1 and Mathlib 0df444a. The declarations and their proofs are OpenAI's.
--
--   **Contents.** It holds 501 declarations of OpenAI's Lean: 166 definitions and 335 theorems. The definitions and types are `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1230`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1325`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1637`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1656`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1660`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1668`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1736`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1738`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1752`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1769`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1773`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1781`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1786`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1810`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1813`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1839`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1841`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1848`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1861`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1862`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1873`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1875`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1878`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1919`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1930`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1932`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1946`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1959`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1976`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1982`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1984`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1991`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1994`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_1998`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2004`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2056`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2058`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2060`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2063`, `OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.ec1702_3440_1_2070` and 126 more.
--
--   **Sources.** They come from these modules of lean/OAI/NumberTheory, in whole or in part: [`EffectiveVojta_Jacobian_ArchimedeanGain`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/Jacobian/ArchimedeanGain.lean), [`EffectiveVojta_ManySortedModel_FieldHomomorphism`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/EffectiveVojta/ManySortedModel/FieldHomomorphism.lean).
--
--   **Imports.** It imports the bundles `OAIQ844VE203`, `OAIQ844VE204` and `OAIQ844VE205` of this split.
--
--   **Imported by** (directly, in this split): the bundles `OAIQ844VE231`, `OAIQ844VE232` and `OAIQ844VE242`.
-- source:
--   OpenAI, Vojta's conjecture and strong Bombieri-Lang, OpenAI Math Release, December 11, 2026, https://github.com/openai/math (result family 383; paper: https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Vojtas-conjecture-and-strong-Bombieri-Lang-December-11-2026/paper.pdf; Apache License 2.0); definitions carved from lean/OAI/NumberTheory at commit 0a7d702

import Lean
import Mathlib.Logic.Denumerable
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.FiniteSupport.Basic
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
import Mathlib.Algebra.Order.Ring.StandardPart
import Mathlib.Algebra.Ring.TransferInstance
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Field.Instances
import Mathlib.Analysis.Normed.Field.WithAbs
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.VonNeumannAlgebra.Basic
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.Young.YoungDiagram
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finsupp.Order
import Mathlib.Data.Finsupp.Weight
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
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
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Basic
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
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Completion.InfinitePlace
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.NumberField.Discriminant.Different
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
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.FractionalIdeal.Norm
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
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.ProxyType
import Mathlib.Topology.Algebra.Group.Units
import Mathlib.Topology.Algebra.LinearMapCompletion
import Definitions.hex_97.hex_38.Def_OAIQ844VE203
import Definitions.hex_01.hex_de.Def_OAIQ844VE204
import Definitions.hex_92.hex_c5.Def_OAIQ844VE205

section
-- module Solutions.OAIQ844VE.EffectiveVojta_Jacobian_ArchimedeanGain
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions _root_.OAI.NumberTheory.Transcendence.GA.Piece.instMulDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instOneDeg0 _root_.OAI.NumberTheory.Transcendence.GA.Piece.instPowDeg0Nat _root_.OAI.NumberTheory.Transcendence.PrelogSh.instPowOverNat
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
@[reducible] noncomputable def ec1702_3440_1_1230 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1168

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1325 :
    Nat :=
  ec1702_3440_1_1230 ec1702_3440_1_109

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1637 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1603

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1656 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1603

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1660 :
    Nat :=
  ec1702_3440_1_1656 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1668 :
    Nat :=
  ec1702_3440_1_1637 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1736 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_98

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1738 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_98

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1752 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1668

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1769 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1773 :
    Nat → Nat :=
  OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1781 :
    Nat :=
  ec1702_3440_1_1769 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1786 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_208

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1810 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_208

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1813 :
    Nat :=
  ec1702_3440_1_1773 (nat_lit 1)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1839 :
    Nat :=
  ec1702_3440_1_136 ec1702_3440_1_1752

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1841 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_325

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1848 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_325

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1861 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_1810

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1862 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_1810

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1873 :
    Nat :=
  Nat.add (nat_lit 0) ec1702_3440_1_1781

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1875 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_129

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1878 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_129

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1919 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1930 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_267

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1932 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1946 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_267

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1959 :
    Nat :=
  ec1702_3440_1_122 ec1702_3440_1_1873

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1976 :
    Nat :=
  Nat.mul (nat_lit 594) ec1702_3440_1_1930

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1982 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_354

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1984 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_696

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1991 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_354

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1994 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_1946

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_1998 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_1919

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2004 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_696

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2056 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_994

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2058 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_1984

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2060 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_501

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2063 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_994

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2070 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_501

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2093 :
    Nat :=
  Nat.mul (nat_lit 1) ec1702_3440_1_2060

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2098 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_796

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2102 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_796

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2103 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_1062

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2116 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_1062

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2146 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_969

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2150 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_1181

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2159 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_969

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2184 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_1181

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2193 :
    Nat :=
  Nat.mul (nat_lit 256) ec1702_3440_1_2098

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2231 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_1283

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2232 :
    Nat :=
  Nat.mul (nat_lit 10) ec1702_3440_1_2184

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2241 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_1080

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2247 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_1080

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2251 :
    Nat :=
  Nat.mul (nat_lit 6) ec1702_3440_1_2150

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2271 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_1283

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2287 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_1334

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2297 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_1200

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2312 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_1200

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2321 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_1334

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2337 :
    Nat → Nat :=
  Nat.add ec1702_3440_1_2312

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2344 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_1271

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2349 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_1376

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2350 :
    Nat :=
  Nat.mul (nat_lit 6) ec1702_3440_1_2297

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2353 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_1271

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2355 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_1376

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2383 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_1438

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2385 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_1340

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2416 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_1340

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2418 :
    Nat :=
  Nat.mul (nat_lit 3) ec1702_3440_1_2349

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2498 :
    Nat :=
  ec1702_3440_1_1656 ec1702_3440_1_1518

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2506 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_1390

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2507 :
    Nat :=
  ec1702_3440_1_1637 ec1702_3440_1_1518

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2551 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_1446

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2572 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_1446

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2611 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_1548

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2624 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_1548

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2662 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_1591

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2683 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_1591

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2716 :
    Nat :=
  ec1702_3440_1_1773 ec1702_3440_1_1670

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2727 :
    Nat :=
  ec1702_3440_1_1769 ec1702_3440_1_1670

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2770 :
    Nat :=
  Nat.add ec1702_3440_1_1660 ec1702_3440_1_1786

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2811 :
    Nat :=
  ec1702_3440_1_136 ec1702_3440_1_2770

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2825 :
    Nat :=
  Nat.add ec1702_3440_1_1848 ec1702_3440_1_1738

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2887 :
    Nat :=
  ec1702_3440_1_128 ec1702_3440_1_2825

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2893 :
    Nat :=
  Nat.add ec1702_3440_1_1810 ec1702_3440_1_1932

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2895 :
    Nat :=
  Nat.add ec1702_3440_1_1813 ec1702_3440_1_1946

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2937 :
    Nat :=
  ec1702_3440_1_122 ec1702_3440_1_2895

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2941 :
    Nat :=
  ec1702_3440_1_128 ec1702_3440_1_2893

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2944 :
    Nat :=
  Nat.add ec1702_3440_1_1991 ec1702_3440_1_1878

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2957 :
    Nat :=
  Nat.add ec1702_3440_1_1861 ec1702_3440_1_2058

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2966 :
    Nat :=
  Nat.add ec1702_3440_1_1736 ec1702_3440_1_2150

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2979 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_2944

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2991 :
    Nat :=
  Nat.add ec1702_3440_1_1930 ec1702_3440_1_2070

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_2995 :
    Nat :=
  Nat.add ec1702_3440_1_1998 ec1702_3440_1_2004

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3004 :
    Nat :=
  ec1702_3440_1_82 ec1702_3440_1_2957

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3007 :
    Nat :=
  ec1702_3440_1_128 ec1702_3440_1_2966

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3027 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_2991

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3061 :
    Nat :=
  Nat.add ec1702_3440_1_1875 ec1702_3440_1_2312

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3070 :
    Nat :=
  Nat.add ec1702_3440_1_1976 ec1702_3440_1_2193

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3083 :
    Nat :=
  Nat.add ec1702_3440_1_2093 ec1702_3440_1_2102

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3085 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3061

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3108 :
    Nat :=
  Nat.add ec1702_3440_1_2231 ec1702_3440_1_2063

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3135 :
    Nat :=
  Nat.add ec1702_3440_1_2232 ec1702_3440_1_2116

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3145 :
    Nat :=
  Nat.add ec1702_3440_1_2321 ec1702_3440_1_2056

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3149 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3108

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3176 :
    Nat :=
  ec1702_3440_1_38 ec1702_3440_1_3135

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3188 :
    Nat :=
  Nat.add ec1702_3440_1_2103 ec1702_3440_1_2355

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3189 :
    Nat :=
  Nat.add ec1702_3440_1_2271 ec1702_3440_1_2251

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3211 :
    Nat :=
  ec1702_3440_1_2337 ec1702_3440_1_2247

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3215 :
    Nat :=
  Nat.add ec1702_3440_1_2355 ec1702_3440_1_2150

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3223 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3189

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3224 :
    Nat :=
  ec1702_3440_1_38 ec1702_3440_1_3188

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3237 :
    Nat :=
  Nat.add ec1702_3440_1_2241 ec1702_3440_1_2353

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3260 :
    Nat :=
  ec1702_3440_1_83 ec1702_3440_1_3237

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3262 :
    Nat :=
  Nat.add ec1702_3440_1_1839 ec1702_3440_1_2811

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3265 :
    Nat :=
  ec1702_3440_1_2337 ec1702_3440_1_2385

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3266 :
    Nat :=
  Nat.add ec1702_3440_1_2350 ec1702_3440_1_2344

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3268 :
    Nat :=
  Nat.add ec1702_3440_1_2418 ec1702_3440_1_2287

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3269 :
    Nat :=
  Nat.add ec1702_3440_1_2572 ec1702_3440_1_2159

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3277 :
    Nat :=
  Nat.add ec1702_3440_1_2146 ec1702_3440_1_2624

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3287 :
    Nat :=
  ec1702_3440_1_83 ec1702_3440_1_3265

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3288 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3268

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3289 :
    Nat :=
  ec1702_3440_1_83 ec1702_3440_1_3266

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3299 :
    Nat :=
  ec1702_3440_1_83 ec1702_3440_1_3277

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3337 :
    Nat :=
  Nat.add ec1702_3440_1_2416 ec1702_3440_1_2551

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3372 :
    Nat :=
  Nat.add ec1702_3440_1_2995 ec1702_3440_1_1841

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3401 :
    Nat :=
  ec1702_3440_1_128 ec1702_3440_1_3372

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3455 :
    Nat :=
  Nat.add ec1702_3440_1_2716 ec1702_3440_1_2683

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3486 :
    Nat :=
  ec1702_3440_1_83 ec1702_3440_1_3455

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3492 :
    Nat :=
  Nat.add ec1702_3440_1_3083 ec1702_3440_1_1982

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3505 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3492

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3580 :
    Nat :=
  Nat.add ec1702_3440_1_3145 ec1702_3440_1_2507

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3592 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3580

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3596 :
    Nat :=
  Nat.add ec1702_3440_1_2383 ec1702_3440_1_3215

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3615 :
    Nat :=
  ec1702_3440_1_137 ec1702_3440_1_3596

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3629 :
    Nat :=
  Nat.add ec1702_3440_1_2611 ec1702_3440_1_3211

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3638 :
    Nat :=
  ec1702_3440_1_83 ec1702_3440_1_3629

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3655 :
    Nat :=
  Nat.add ec1702_3440_1_2662 ec1702_3440_1_3269

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3666 :
    Nat :=
  Nat.add ec1702_3440_1_3337 ec1702_3440_1_2506

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3671 :
    Nat :=
  ec1702_3440_1_83 ec1702_3440_1_3655

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3678 :
    Nat :=
  ec1702_3440_1_83 ec1702_3440_1_3666

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3679 :
    Nat :=
  Nat.add ec1702_3440_1_3027 ec1702_3440_1_3070

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3718 :
    Nat :=
  Nat.add ec1702_3440_1_3007 ec1702_3440_1_3224

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3725 :
    Nat :=
  Nat.add ec1702_3440_1_2937 ec1702_3440_1_3287

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3737 :
    Nat :=
  Nat.add ec1702_3440_1_3004 ec1702_3440_1_3262

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3755 :
    Nat :=
  Nat.add ec1702_3440_1_3149 ec1702_3440_1_3223

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3769 :
    Nat :=
  Nat.add ec1702_3440_1_3401 ec1702_3440_1_2941

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3790 :
    Nat :=
  Nat.add ec1702_3440_1_3176 ec1702_3440_1_3288

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3808 :
    Nat :=
  Nat.add ec1702_3440_1_3260 ec1702_3440_1_3289

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3815 :
    Nat :=
  Nat.add ec1702_3440_1_2979 ec1702_3440_1_3505

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3840 :
    Nat :=
  Nat.add ec1702_3440_1_1959 ec1702_3440_1_3725

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3876 :
    Nat :=
  Nat.add ec1702_3440_1_3299 ec1702_3440_1_3486

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3896 :
    Nat :=
  Nat.add ec1702_3440_1_3085 ec1702_3440_1_3638

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_3936 :
    Nat :=
  Nat.add ec1702_3440_1_2887 ec1702_3440_1_3769

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4007 :
    Nat :=
  Nat.add ec1702_3440_1_3615 ec1702_3440_1_3592

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4051 :
    Nat :=
  Nat.add ec1702_3440_1_3678 ec1702_3440_1_3671

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4116 :
    Nat :=
  Nat.add ec1702_3440_1_3815 ec1702_3440_1_3679

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4127 :
    Nat :=
  Nat.add ec1702_3440_1_3790 ec1702_3440_1_3755

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4182 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46724) ec1702_3440_1_564 (ec1702_3440_1_3076 I A C) ec1702_3440_1_254 ec1702_3440_1_1418 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_3207 I A C ec1702_3440_1_254 (ec1702_3440_1_1593 I A C) ec1702_3440_1_1418 (ec1702_3440_1_3954 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4189 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_1771 n)) (ec1702_3440_1_2935 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1443 I A C (ec1702_3440_1_1771 n) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_2153 n) (ec1702_3440_1_2935 I A C n) (ec1702_3440_1_1468 I A C) (ec1702_3440_1_1805 n) (ec1702_3440_1_3664 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4194 :
    Nat :=
  Nat.add ec1702_3440_1_3808 ec1702_3440_1_3876

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4223 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4226 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1603 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4229 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4232 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 178512) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 178512) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 178512) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1603 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4233 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4219 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4234 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4219 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4235 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4219 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4236 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4219 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4237 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4219 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4238 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4219 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4239 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4219 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4240 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4219 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4245 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 1295104) ec1702_3440_1_550 (ec1702_3440_1_2605 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_550 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_2852 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 1295104)) (ec1702_3440_1_4134 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4248 :
    Nat :=
  Nat.add ec1702_3440_1_3718 ec1702_3440_1_4007

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4257 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889804) ec1702_3440_1_615 (ec1702_3440_1_2968 I A C n) ec1702_3440_1_5 ec1702_3440_1_774 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3105 I A C n ec1702_3440_1_5 (ec1702_3440_1_1108 I A C n) ec1702_3440_1_774 (ec1702_3440_1_4119 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4279 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) ec1702_3440_1_1810 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 ec1702_3440_1_1342)) (Nat.mul n_1 ec1702_3440_1_1810) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4236 I A C n ec1702_3440_1_1342 ec1702_3440_1_1810

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4285 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1038 I A C (ec1702_3440_1_1037 n)) (ec1702_3440_1_1582 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1038 I A C (ec1702_3440_1_1037 n)) (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1979 I A C n) (ec1702_3440_1_458 I A C (ec1702_3440_1_1037 n) (ec1702_3440_1_1292 I A C) (ec1702_3440_1_1527 n) (ec1702_3440_1_1979 I A C n) (ec1702_3440_1_489 I A C) (ec1702_3440_1_1069 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec1702_3440_1_331 I A C) ec1702_3440_1_306 (ec1702_3440_1_1527 n) (ec1702_3440_1_1527 n) (ec1702_3440_1_1581 n))) (ec1702_3440_1_1079 n (ec1702_3440_1_331 I A C) (ec1702_3440_1_1527 n) (ec1702_3440_1_1292 I A C) (ec1702_3440_1_1979 I A C n) (ec1702_3440_1_1069 n) (ec1702_3440_1_489 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec1702_3440_1_331 I A C) (ec1702_3440_1_1527 n) ec1702_3440_1_306 (ec1702_3440_1_1527 n) (ec1702_3440_1_1578 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4292 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 (ec1702_3440_1_3335 I A C n) ec1702_3440_1_235 (ec1702_3440_1_2520 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3422 I A C n ec1702_3440_1_235 (ec1702_3440_1_1037 n) (ec1702_3440_1_2520 I A C n) (ec1702_3440_1_4093 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4296 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 46724) ec1702_3440_1_564 (ec1702_3440_1_3076 I A C) ec1702_3440_1_9 ec1702_3440_1_778 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_3207 I A C ec1702_3440_1_9 ec1702_3440_1_493 ec1702_3440_1_778 (ec1702_3440_1_4182 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4319 :
    Nat :=
  Nat.add ec1702_3440_1_3737 ec1702_3440_1_4127

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4330 :
    Nat :=
  Nat.add ec1702_3440_1_3896 ec1702_3440_1_4051

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4334 :
    ∀ (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 17460) ec1702_3440_1_544 (ec1702_3440_1_2965 n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_544 (nat_lit 1)) :=
  fun (n : Real) ↦ ec1702_3440_1_3098 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17460)) (ec1702_3440_1_4254 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4336 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9889804) ec1702_3440_1_615 (ec1702_3440_1_2968 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_615 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3114 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9889804)) (ec1702_3440_1_4257 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4366 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 46724) ec1702_3440_1_564 (ec1702_3440_1_3076 I A C)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_564 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) ↦ ec1702_3440_1_3216 I A C (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 46724)) (ec1702_3440_1_4296 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4367 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 182435421196911966792187904) ec1702_3440_1_330 (ec1702_3440_1_3825 I A C n) ec1702_3440_1_264 (ec1702_3440_1_3677 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3843 I A C n ec1702_3440_1_264 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3677 I A C n) (ec1702_3440_1_3847 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4371 :
    Nat :=
  Nat.add ec1702_3440_1_3840 ec1702_3440_1_4194

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4375 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4376 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4377 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4378 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 13968) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 13968) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 13968) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4381 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4379 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4382 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4379 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4383 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4379 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4384 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4379 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4386 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4379 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4387 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4379 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4388 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4379 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4397 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 (ec1702_3440_1_3335 I A C n) ec1702_3440_1_75 ec1702_3440_1_852 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3422 I A C n ec1702_3440_1_75 (ec1702_3440_1_2002 I A C n) ec1702_3440_1_852 (ec1702_3440_1_4292 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4409 :
    Nat :=
  Nat.add ec1702_3440_1_3936 ec1702_3440_1_4248

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4412 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT (@OfNat.ofNat.{0} Real (nat_lit 0) (@Zero.toOfNat0.{0} Real Real.instZero)) (ec1702_3440_1_331 I A C) → @LE.le.{0} Real Real.instLE ec1702_3440_1_478 (ec1702_3440_1_1037 n) → @LE.le.{0} Real Real.instLE (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Project.posLe (ec1702_3440_1_331 I A C) ec1702_3440_1_478 (ec1702_3440_1_1037 n) (ec1702_3440_1_560 I A C) (ec1702_3440_1_1582 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.scale (ec1702_3440_1_331 I A C) (nat_lit 11) ec1702_3440_1_306 (ec1702_3440_1_331 I A C) (ec1702_3440_1_3579 I A C)) (ec1702_3440_1_4285 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4422 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec1702_3440_1_331 I A C) (ec1702_3440_1_1037 n) (ec1702_3440_1_444 n) (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1397 I A C n) (ec1702_3440_1_4285 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec1702_3440_1_331 I A C) n ec1702_3440_1_306 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_1108 I A C n)) (ec1702_3440_1_3579 I A C)) (ec1702_3440_1_459 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4425 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 9889848) ec1702_3440_1_537 (ec1702_3440_1_3335 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_537 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3426 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9889848)) (ec1702_3440_1_4397 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4438 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (@HMul.hMul.{0, 0, 0} Real Real Real (@instHMul.{0} Real Real.instMul) (ec1702_3440_1_1412 I A C) (ec1702_3440_1_2008 n)) (ec1702_3440_1_3028 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_1443 I A C (ec1702_3440_1_2008 n) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_2389 n) (ec1702_3440_1_3028 I A C n) (ec1702_3440_1_1468 I A C) (ec1702_3440_1_4035 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR n (ec1702_3440_1_1856 I A C) (ec1702_3440_1_2153 n) (ec1702_3440_1_2935 I A C n) (ec1702_3440_1_3664 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
@[reducible] noncomputable def ec1702_3440_1_4448 :
    Nat :=
  Nat.add ec1702_3440_1_4116 ec1702_3440_1_4330

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4462 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4463 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4464 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4465 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 113424) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 113424) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 113424) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4467 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4466 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4468 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4466 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4469 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_4466 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4470 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4466 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4471 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4466 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4472 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k : Nat) (s : Bool) (n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4466 I A C n) (Nat.mul (Nat.succ n_1) k) s :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_4466 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4473 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg y) l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y)) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_4466 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4474 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4466 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4475 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x : Real) (k n_1 : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4466 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale n_1 x)) (Nat.mul n_1 k) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_4466 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4476 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 (ec1702_3440_1_4047 I A C n) ec1702_3440_1_353 (ec1702_3440_1_3962 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4078 I A C n ec1702_3440_1_353 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_3962 I A C n) (ec1702_3440_1_4077 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4482 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 182435421196911966792187904) ec1702_3440_1_330 (ec1702_3440_1_3825 I A C n) ec1702_3440_1_71 ec1702_3440_1_682 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3843 I A C n ec1702_3440_1_71 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_682 (ec1702_3440_1_4367 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4507 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_2043 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec1702_3440_1_1037 n) (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1023 I A C) (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_2043 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1344 n (ec1702_3440_1_1288 I A C)) (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_2370 I A C n) (ec1702_3440_1_1079 n (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1527 n) (ec1702_3440_1_1757 I A C) (ec1702_3440_1_2370 I A C n) (ec1702_3440_1_1069 n) (ec1702_3440_1_1324 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeR (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1527 n) ec1702_3440_1_306 (ec1702_3440_1_1527 n) (ec1702_3440_1_1578 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_1288 I A C) (ec1702_3440_1_1037 n) (ec1702_3440_1_1757 I A C) (ec1702_3440_1_1527 n) (ec1702_3440_1_2370 I A C n) (ec1702_3440_1_1324 I A C) (ec1702_3440_1_1069 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL (ec1702_3440_1_1288 I A C) ec1702_3440_1_306 (ec1702_3440_1_1527 n) (ec1702_3440_1_1527 n) (ec1702_3440_1_1581 n)))) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.add (ec1702_3440_1_1037 n) (ec1702_3440_1_331 I A C) ec1702_3440_1_306 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_1037 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_1582 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1527 n) (ec1702_3440_1_1037 n) (ec1702_3440_1_1527 n) (ec1702_3440_1_1079 n ec1702_3440_1_306 (ec1702_3440_1_1527 n) ec1702_3440_1_306 (ec1702_3440_1_1527 n) (ec1702_3440_1_1069 n) ec1702_3440_1_395 (ec1702_3440_1_1578 n)) (ec1702_3440_1_1069 n))) (ec1702_3440_1_1033 I A C)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4521 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4141 I A C n) ec1702_3440_1_201 (ec1702_3440_1_3791 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4152 I A C n ec1702_3440_1_201 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3791 I A C n) (ec1702_3440_1_4147 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4528 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 182435421196911966792187904) ec1702_3440_1_330 (ec1702_3440_1_3825 I A C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_330 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_3845 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 182435421196911966792187904)) (ec1702_3440_1_4482 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4539 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_1518 (ec1702_3440_1_4104 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_1518 (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_4104 I A C n) (ec1702_3440_1_4223 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4557 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.full (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4558 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) x (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomP (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4559 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) d x t) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 d) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.atomM (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4560 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (d : Nat) (x : Real) (t : OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots (nat_lit 45952334281423979616760978472960) d), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.up (nat_lit 45952334281423979616760978472960) d) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.cons (nat_lit 45952334281423979616760978472960) d x t) → @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) d t :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.tail (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4561 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) y l → @LE.le.{0} Real Real.instLE x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_4556 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4563 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) y l → @LT.lt.{0} Real Real.instLT x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add k l) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4556 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4564 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) y l → @Eq.{1} Real y x → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_4556 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4566 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg x) k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) y l → @Eq.{1} Real x y → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add k l) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEq (ec1702_3440_1_4556 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4567 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (k l : Nat) (s t : Bool), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) k s → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) l t → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4556 I A C n) (Nat.add k l) (Bool.or s t) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_4556 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4568 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n x y : Real) (k l : Nat), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) x k → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) y l → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4556 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add x y) (Nat.add k l) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4556 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4597 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 (ec1702_3440_1_4047 I A C n) ec1702_3440_1_235 (ec1702_3440_1_3681 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4078 I A C n ec1702_3440_1_235 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_3681 I A C n) (ec1702_3440_1_4476 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4628 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4141 I A C n) ec1702_3440_1_101 (ec1702_3440_1_3635 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4152 I A C n ec1702_3440_1_101 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_3635 I A C n) (ec1702_3440_1_4521 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4644 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1670 (ec1702_3440_1_4308 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_1670 (ec1702_3440_1_2647 I A C n) (ec1702_3440_1_4308 I A C n) (ec1702_3440_1_4377 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4647 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_478 (ec1702_3440_1_1037 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_556 (ec1702_3440_1_1910 n) (Nat.add ec1702_3440_1_1383 ec1702_3440_1_1828) ec1702_3440_1_478 (ec1702_3440_1_1037 n) ec1702_3440_1_693 ec1702_3440_1_924 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleP (ec1702_3440_1_2170 n) ec1702_3440_1_306 ec1702_3440_1_512 (nat_lit 11) (ec1702_3440_1_2158 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 52)) (ec1702_3440_1_3733 n))) (ec1702_3440_1_2203 n ec1702_3440_1_270 (ec1702_3440_1_1037 n) (ec1702_3440_1_1208 n) (ec1702_3440_1_2163 n)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2170 n) ec1702_3440_1_1383 ec1702_3440_1_1828 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2170 n) ec1702_3440_1_446 n ec1702_3440_1_762 ec1702_3440_1_794 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_2170 n) ec1702_3440_1_306 ec1702_3440_1_530 (nat_lit 10) (ec1702_3440_1_3883 n)) (ec1702_3440_1_2158 n ec1702_3440_1_43 n ec1702_3440_1_738 (ec1702_3440_1_3458 n)) (ec1702_3440_1_3160 I A ec_h0 ec_h2 C n H h)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2170 n) (ec1702_3440_1_444 n) (ec1702_3440_1_1037 n) ec1702_3440_1_1311 ec1702_3440_1_979 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_2170 n) n ec1702_3440_1_306 ec1702_3440_1_744 ec1702_3440_1_530 (ec1702_3440_1_2203 n ec1702_3440_1_43 n ec1702_3440_1_738 (ec1702_3440_1_3458 n)) (ec1702_3440_1_3883 n)) (ec1702_3440_1_2158 n ec1702_3440_1_270 (ec1702_3440_1_1037 n) (ec1702_3440_1_1208 n) (ec1702_3440_1_2163 n)) (ec1702_3440_1_459 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4649 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 9889848) ec1702_3440_1_537 (ec1702_3440_1_4047 I A C n) ec1702_3440_1_75 ec1702_3440_1_852 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4078 I A C n ec1702_3440_1_75 (ec1702_3440_1_3612 I A C n) ec1702_3440_1_852 (ec1702_3440_1_4597 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4651 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_1438 (ec1702_3440_1_4022 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_1438 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_4022 I A C n) (ec1702_3440_1_4539 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4659 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_2596 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.dist (ec1702_3440_1_1713 I A C n) (ec1702_3440_1_1771 n) (ec1702_3440_1_1315 n) (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_2596 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.join (ec1702_3440_1_1937 I A C n (ec1702_3440_1_1771 n)) (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_3028 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge (ec1702_3440_1_1713 I A C n) (ec1702_3440_1_1771 n) (ec1702_3440_1_2121 I A C n) (ec1702_3440_1_2153 n) (ec1702_3440_1_3028 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.merge n (ec1702_3440_1_1412 I A C) (ec1702_3440_1_1043 n) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_2121 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.single n) (ec1702_3440_1_1468 I A C) (ec1702_3440_1_436 n (ec1702_3440_1_1856 I A C) (ec1702_3440_1_1856 I A C) (ec1702_3440_1_1891 I A C))) (ec1702_3440_1_1805 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.takeL n (ec1702_3440_1_1856 I A C) (ec1702_3440_1_2153 n) (ec1702_3440_1_2935 I A C n) (ec1702_3440_1_3664 I A C n))) (ec1702_3440_1_4438 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Monomial.Proof.rfl' (ec1702_3440_1_2596 I A C n)) (ec1702_3440_1_3080 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4662 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 16) ec1702_3440_1_312 (ec1702_3440_1_4141 I A C n)) (ec1702_3440_1_3612 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_312 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4150 I A C n (nat_lit 1) (ec1702_3440_1_3612 I A C n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 16)) (ec1702_3440_1_4628 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4674 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1788 (ec1702_3440_1_4439 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1788 (ec1702_3440_1_1354 I A C) (ec1702_3440_1_4439 I A C n) (ec1702_3440_1_4462 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4676 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_1376 (ec1702_3440_1_3970 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_1376 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3970 I A C n) (ec1702_3440_1_4651 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4677 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)) (ec1702_3440_1_502 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1603 ec1702_3440_1_1376) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4232 I A C n ec1702_3440_1_1376 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3970 I A C n) (ec1702_3440_1_4651 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4683 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1591 (ec1702_3440_1_4203 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_1591 (ec1702_3440_1_2889 I A C n) (ec1702_3440_1_4203 I A C n) (ec1702_3440_1_4644 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4693 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_1334 (ec1702_3440_1_3882 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_1334 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3882 n) (ec1702_3440_1_4676 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4701 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1824 (ec1702_3440_1_4533 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1824 (ec1702_3440_1_1526 I A C) (ec1702_3440_1_4533 I A C n) (ec1702_3440_1_4557 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4704 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1548 (ec1702_3440_1_4128 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_1548 (ec1702_3440_1_1697 n) (ec1702_3440_1_4128 I A C n) (ec1702_3440_1_4683 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4705 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_1283 (ec1702_3440_1_3782 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_1283 (ec1702_3440_1_1287 n) (ec1702_3440_1_3782 n) (ec1702_3440_1_4693 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4711 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1725 (ec1702_3440_1_4424 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1725 (ec1702_3440_1_2074 I A C n) (ec1702_3440_1_4424 I A C n) (ec1702_3440_1_4674 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4712 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)) (ec1702_3440_1_60 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1603 ec1702_3440_1_1181) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4232 I A C n ec1702_3440_1_1181 (ec1702_3440_1_60 n) (ec1702_3440_1_3710 n) (ec1702_3440_1_4705 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4713 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_1181 (ec1702_3440_1_3710 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_1181 (ec1702_3440_1_60 n) (ec1702_3440_1_3710 n) (ec1702_3440_1_4705 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4723 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1446 (ec1702_3440_1_4087 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_1446 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4087 I A C n) (ec1702_3440_1_4704 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4726 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_1062 (ec1702_3440_1_3570 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_1062 (ec1702_3440_1_1296 n) (ec1702_3440_1_3570 n) (ec1702_3440_1_4713 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4732 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_994 ec1702_3440_1_3284 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_994 (ec1702_3440_1_1373 n) ec1702_3440_1_3284 (ec1702_3440_1_4726 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4734 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1390 (ec1702_3440_1_3973 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_1390 (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_3973 n) (ec1702_3440_1_4723 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4735 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (ec1702_3440_1_502 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_1701) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_1701 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4420 I A C n) (ec1702_3440_1_4711 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4736 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1701 (ec1702_3440_1_4420 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1701 (ec1702_3440_1_502 I A C) (ec1702_3440_1_4420 I A C n) (ec1702_3440_1_4711 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4743 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_696 ec1702_3440_1_3120 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_696 ec1702_3440_1_182 ec1702_3440_1_3120 (ec1702_3440_1_4732 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4746 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1734 (ec1702_3440_1_4525 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1734 (ec1702_3440_1_2002 I A C n) (ec1702_3440_1_4525 I A C n) (ec1702_3440_1_4701 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4749 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1340 (ec1702_3440_1_3928 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_1340 (ec1702_3440_1_292 n) (ec1702_3440_1_3928 n) (ec1702_3440_1_4734 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4750 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_596 ec1702_3440_1_2934 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_596 ec1702_3440_1_167 ec1702_3440_1_2934 (ec1702_3440_1_4743 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4756 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_325 ec1702_3440_1_2703 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_325 ec1702_3440_1_165 ec1702_3440_1_2703 (ec1702_3440_1_4750 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4760 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1271 (ec1702_3440_1_3838 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_1271 (ec1702_3440_1_1287 n) (ec1702_3440_1_3838 n) (ec1702_3440_1_4749 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4763 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1599 (ec1702_3440_1_4407 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1599 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_4407 I A C n) (ec1702_3440_1_4736 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4764 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_208 ec1702_3440_1_1877 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_208 ec1702_3440_1_1342 ec1702_3440_1_1877 (ec1702_3440_1_4756 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4765 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1603 ec1702_3440_1_208) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4226 I A C n ec1702_3440_1_208 ec1702_3440_1_1342 ec1702_3440_1_1877 (ec1702_3440_1_4756 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4772 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) ec1702_3440_1_98 ec1702_3440_1_834 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4229 I A C n ec1702_3440_1_98 ec1702_3440_1_1332 ec1702_3440_1_834 (ec1702_3440_1_4764 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4775 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (ec1702_3440_1_60 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 ec1702_3440_1_1200) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4378 I A C n ec1702_3440_1_1200 (ec1702_3440_1_60 n) (ec1702_3440_1_3786 n) (ec1702_3440_1_4760 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4776 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1200 (ec1702_3440_1_3786 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_1200 (ec1702_3440_1_60 n) (ec1702_3440_1_3786 n) (ec1702_3440_1_4760 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4782 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (ec1702_3440_1_60 n) ec1702_3440_1_2150 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1736 ec1702_3440_1_2150) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4233 I A C n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_1736 ec1702_3440_1_2150 (ec1702_3440_1_4226 I A C n ec1702_3440_1_98 ec1702_3440_1_1332 ec1702_3440_1_834 (ec1702_3440_1_4764 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4785 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) ec1702_3440_1_291 ec1702_3440_1_2058 → @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1861 ec1702_3440_1_2058) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4233 I A C n ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_1861 ec1702_3440_1_2058 (ec1702_3440_1_4279 I A C n (nat_lit 594) (ec1702_3440_1_4765 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4791 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_3306 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_1677) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_1677 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_4502 I A C n) (ec1702_3440_1_4746 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4792 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1677 (ec1702_3440_1_4502 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1677 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_4502 I A C n) (ec1702_3440_1_4746 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4793 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3306 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_1677) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_1677 (ec1702_3440_1_3306 I A C n) (ec1702_3440_1_4502 I A C n) (ec1702_3440_1_4746 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4817 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_60 n))) ec1702_3440_1_2312 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec1702_3440_1_4379 I A C n) (ec1702_3440_1_60 n) ec1702_3440_1_2312 (ec1702_3440_1_4775 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4818 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 6) (ec1702_3440_1_60 n))) (Nat.mul (nat_lit 6) ec1702_3440_1_2297) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4386 I A C n (ec1702_3440_1_60 n) ec1702_3440_1_2297 (nat_lit 6) (ec1702_3440_1_4376 I A C n ec1702_3440_1_1200 (ec1702_3440_1_60 n) (ec1702_3440_1_3786 n) (ec1702_3440_1_4760 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4826 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) ec1702_3440_1_1342 ec1702_3440_1_1786 → @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1660 ec1702_3440_1_1786) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4234 I A C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_1660 ec1702_3440_1_1786 (ec1702_3440_1_4226 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 178512)) (ec1702_3440_1_4772 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4833 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1373 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735 ec1702_3440_1_1080) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4376 I A C n ec1702_3440_1_1080 (ec1702_3440_1_1373 n) (ec1702_3440_1_3644 n) (ec1702_3440_1_4776 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4834 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_1080 (ec1702_3440_1_3644 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_1080 (ec1702_3440_1_1373 n) (ec1702_3440_1_3644 n) (ec1702_3440_1_4776 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4842 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1547 (ec1702_3440_1_4374 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1547 (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_4374 I A C n) (ec1702_3440_1_4763 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4843 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1871 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_1547) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_1547 (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_4374 I A C n) (ec1702_3440_1_4763 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4844 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (ec1702_3440_1_1871 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_1547) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_1547 (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_4374 I A C n) (ec1702_3440_1_4763 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4853 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_1668) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4219 I A C n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1668 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4219 I A C n)) (ec1702_3440_1_4232 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 178512)) (ec1702_3440_1_4772 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4854 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_1668) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4853 I A C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4861 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1287 n) (ec1702_3440_1_225 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2271 ec1702_3440_1_2251) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4239 I A C n (ec1702_3440_1_1287 n) (ec1702_3440_1_225 n) ec1702_3440_1_2271 ec1702_3440_1_2251 (ec1702_3440_1_4226 I A C n ec1702_3440_1_1283 (ec1702_3440_1_1287 n) (ec1702_3440_1_3782 n) (ec1702_3440_1_4693 I A C n)) (ec1702_3440_1_4238 I A C n (ec1702_3440_1_60 n) ec1702_3440_1_2150 (nat_lit 6) (ec1702_3440_1_4712 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4862 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2271 ec1702_3440_1_2251) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4861 I A C n (ec1702_3440_1_898 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4868 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1494 I A C) (ec1702_3440_1_1373 n))) (Nat.add ec1702_3440_1_2321 ec1702_3440_1_2056) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4235 I A C n (ec1702_3440_1_1494 I A C) (ec1702_3440_1_1373 n) ec1702_3440_1_2321 ec1702_3440_1_2056 (ec1702_3440_1_4226 I A C n ec1702_3440_1_1334 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3882 n) (ec1702_3440_1_4676 I A C n)) (ec1702_3440_1_4226 I A C n ec1702_3440_1_994 (ec1702_3440_1_1373 n) ec1702_3440_1_3284 (ec1702_3440_1_4726 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4876 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (ec1702_3440_1_292 n) ec1702_3440_1_2385 → @Eq.{1} Real (ec1702_3440_1_292 n) (ec1702_3440_1_176 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2312 ec1702_3440_1_2385) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4384 I A C n (ec1702_3440_1_176 n) (ec1702_3440_1_292 n) ec1702_3440_1_2312 ec1702_3440_1_2385 (ec1702_3440_1_4817 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4878 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (ec1702_3440_1_1287 n) ec1702_3440_1_2344 → @Eq.{1} Real (ec1702_3440_1_1287 n) (ec1702_3440_1_225 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2350 ec1702_3440_1_2344) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4384 I A C n (ec1702_3440_1_225 n) (ec1702_3440_1_1287 n) ec1702_3440_1_2350 ec1702_3440_1_2344 (ec1702_3440_1_4818 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4883 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (ec1702_3440_1_1309 n) ec1702_3440_1_2353 → @Eq.{1} Real (ec1702_3440_1_1373 n) (ec1702_3440_1_1309 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2241 ec1702_3440_1_2353) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4388 I A C n (ec1702_3440_1_1373 n) (ec1702_3440_1_1309 n) ec1702_3440_1_2241 ec1702_3440_1_2353 (ec1702_3440_1_4833 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4885 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2048 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735 ec1702_3440_1_969) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4376 I A C n ec1702_3440_1_969 (ec1702_3440_1_2048 n) ec1702_3440_1_3285 (ec1702_3440_1_4834 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4886 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_969 ec1702_3440_1_3285 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_969 (ec1702_3440_1_2048 n) ec1702_3440_1_3285 (ec1702_3440_1_4834 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4888 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 11817)) ec1702_3440_1_1752) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_1752 Bool.true (nat_lit 11817) (ec1702_3440_1_4854 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4894 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2369 I A C n) ec1702_3440_1_1381)) (Nat.add ec1702_3440_1_2498 ec1702_3440_1_1862) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4235 I A C n (ec1702_3440_1_2369 I A C n) ec1702_3440_1_1381 ec1702_3440_1_2498 ec1702_3440_1_1862 (ec1702_3440_1_4226 I A C n ec1702_3440_1_1518 (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_4104 I A C n) (ec1702_3440_1_4223 I A C n)) (ec1702_3440_1_4279 I A C n (nat_lit 3) (ec1702_3440_1_4765 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4900 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2452 n) (Nat.add ec1702_3440_1_1482 ec1702_3440_1_1575) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2452 n) ec1702_3440_1_1482 ec1702_3440_1_1575 Bool.false Bool.false (ec1702_3440_1_2502 n ec1702_3440_1_418 ec1702_3440_1_1378 ec1702_3440_1_704 ec1702_3440_1_985 (ec1702_3440_1_2477 n ec1702_3440_1_306 ec1702_3440_1_623 (nat_lit 425) (ec1702_3440_1_2429 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec1702_3440_1_3881 n))) (ec1702_3440_1_2509 n ec1702_3440_1_1332 ec1702_3440_1_699 (nat_lit 128) (ec1702_3440_1_2439 n ec1702_3440_1_90 ec1702_3440_1_1332 ec1702_3440_1_720 (ec1702_3440_1_3600 n))) (ec1702_3440_1_561 ec1702_3440_1_2220 ec1702_3440_1_2454 ec1702_3440_1_418 ec1702_3440_1_1378 ec1702_3440_1_998 ec1702_3440_1_692 (ec1702_3440_1_2541 ec1702_3440_1_306 ec1702_3440_1_699 (nat_lit 425) (ec1702_3440_1_2495 ec1702_3440_1_90 ec1702_3440_1_306 ec1702_3440_1_1499 ec1702_3440_1_3616)) (ec1702_3440_1_2538 ec1702_3440_1_1332 ec1702_3440_1_623 (nat_lit 128) (ec1702_3440_1_2467 (nat_lit 1) ec1702_3440_1_1332 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec1702_3440_1_3887)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_2466 ec1702_3440_1_1605 ec1702_3440_1_1498 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE ec1702_3440_1_2466 ec1702_3440_1_418 ec1702_3440_1_297 ec1702_3440_1_929 ec1702_3440_1_1068 (ec1702_3440_1_2538 ec1702_3440_1_306 ec1702_3440_1_819 (nat_lit 425) (ec1702_3440_1_2467 ec1702_3440_1_90 ec1702_3440_1_306 ec1702_3440_1_1499 ec1702_3440_1_3616)) (ec1702_3440_1_2541 ec1702_3440_1_165 ec1702_3440_1_983 (nat_lit 128) (ec1702_3440_1_2495 ec1702_3440_1_259 ec1702_3440_1_165 ec1702_3440_1_1883 ec1702_3440_1_2462)) (ec1702_3440_1_769 ec1702_3440_1_2083 (Nat.add ec1702_3440_1_1632 ec1702_3440_1_3032) ec1702_3440_1_418 ec1702_3440_1_297 ec1702_3440_1_905 ec1702_3440_1_1049 (ec1702_3440_1_2428 ec1702_3440_1_306 ec1702_3440_1_711 (nat_lit 425) (ec1702_3440_1_2395 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 3236)) ec1702_3440_1_3999)) (ec1702_3440_1_2434 ec1702_3440_1_165 ec1702_3440_1_940 (nat_lit 128) (ec1702_3440_1_2397 ec1702_3440_1_103 ec1702_3440_1_165 ec1702_3440_1_829 ec1702_3440_1_3863)) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_2453 ec1702_3440_1_1632 ec1702_3440_1_3032 Bool.false Bool.false (ec1702_3440_1_2459 ec1702_3440_1_1520 Bool.false (nat_lit 127) (ec1702_3440_1_2460 ec1702_3440_1_306 ec1702_3440_1_167 ec1702_3440_1_718 ec1702_3440_1_1122 ec1702_3440_1_4098 (ec1702_3440_1_2395 ec1702_3440_1_245 ec1702_3440_1_167 ec1702_3440_1_1301 ec1702_3440_1_3578) ec1702_3440_1_3367)) (ec1702_3440_1_2453 ec1702_3440_1_1751 ec1702_3440_1_2325 Bool.false Bool.false (ec1702_3440_1_2460 ec1702_3440_1_441 ec1702_3440_1_289 ec1702_3440_1_931 ec1702_3440_1_1272 (ec1702_3440_1_2434 ec1702_3440_1_306 ec1702_3440_1_718 (nat_lit 297) ec1702_3440_1_4098) (ec1702_3440_1_2428 ec1702_3440_1_182 ec1702_3440_1_1192 (nat_lit 128) (ec1702_3440_1_2395 ec1702_3440_1_332 ec1702_3440_1_182 ec1702_3440_1_1699 ec1702_3440_1_2413)) (ec1702_3440_1_601 ec1702_3440_1_2225 (Nat.add ec1702_3440_1_1417 ec1702_3440_1_1611) ec1702_3440_1_441 ec1702_3440_1_289 ec1702_3440_1_785 (Nat.mul (nat_lit 128) ec1702_3440_1_1005) (ec1702_3440_1_2529 ec1702_3440_1_306 ec1702_3440_1_626 (nat_lit 297) (ec1702_3440_1_2517 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec1702_3440_1_3886)) (ec1702_3440_1_2532 ec1702_3440_1_182 ec1702_3440_1_1005 (nat_lit 128) (ec1702_3440_1_2472 ec1702_3440_1_229 ec1702_3440_1_182 ec1702_3440_1_1846 ec1702_3440_1_2496)) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum ec1702_3440_1_2481 ec1702_3440_1_1417 ec1702_3440_1_1611 Bool.false Bool.false (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec1702_3440_1_2481 ec1702_3440_1_1328 Bool.false (nat_lit 593) (ec1702_3440_1_2536 ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_498 ec1702_3440_1_777 (ec1702_3440_1_2472 (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 5776)) ec1702_3440_1_3886) (ec1702_3440_1_2517 ec1702_3440_1_74 ec1702_3440_1_1342 ec1702_3440_1_795 ec1702_3440_1_3618) ec1702_3440_1_2599)) (ec1702_3440_1_2536 ec1702_3440_1_1395 ec1702_3440_1_291 ec1702_3440_1_971 ec1702_3440_1_1092 (ec1702_3440_1_2532 ec1702_3440_1_1342 ec1702_3440_1_771 (nat_lit 594) (ec1702_3440_1_2472 ec1702_3440_1_74 ec1702_3440_1_1342 ec1702_3440_1_795 ec1702_3440_1_3618)) (ec1702_3440_1_2529 ec1702_3440_1_182 ec1702_3440_1_978 (nat_lit 256) (ec1702_3440_1_2517 ec1702_3440_1_229 ec1702_3440_1_182 ec1702_3440_1_1846 ec1702_3440_1_2496)) ec1702_3440_1_899)))) (ec1702_3440_1_2459 ec1702_3440_1_2248 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec1702_3440_1_2408 ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_1804 ec1702_3440_1_987 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM ec1702_3440_1_2408 ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_1197 ec1702_3440_1_1212 (ec1702_3440_1_2434 ec1702_3440_1_167 ec1702_3440_1_1102 (nat_lit 1) (ec1702_3440_1_2397 ec1702_3440_1_245 ec1702_3440_1_167 ec1702_3440_1_1301 ec1702_3440_1_3578)) (ec1702_3440_1_2397 ec1702_3440_1_332 ec1702_3440_1_182 ec1702_3440_1_1699 ec1702_3440_1_2413)) (ec1702_3440_1_2395 ec1702_3440_1_103 ec1702_3440_1_165 ec1702_3440_1_829 ec1702_3440_1_3863) ec1702_3440_1_892)))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul ec1702_3440_1_2466 ec1702_3440_1_1403 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev ec1702_3440_1_2466 ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_942 ec1702_3440_1_523 (ec1702_3440_1_2467 ec1702_3440_1_259 ec1702_3440_1_165 ec1702_3440_1_1883 ec1702_3440_1_2462) (ec1702_3440_1_2495 (nat_lit 1) ec1702_3440_1_1332 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) ec1702_3440_1_3887) ec1702_3440_1_1508))))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.mul (ec1702_3440_1_2452 n) ec1702_3440_1_1490 Bool.false (nat_lit 127) (ec1702_3440_1_2502 n ec1702_3440_1_1332 (ec1702_3440_1_60 n) ec1702_3440_1_819 ec1702_3440_1_983 (ec1702_3440_1_2429 n ec1702_3440_1_90 ec1702_3440_1_1332 ec1702_3440_1_720 (ec1702_3440_1_3600 n)) (ec1702_3440_1_2439 n ec1702_3440_1_259 (ec1702_3440_1_60 n) ec1702_3440_1_1849 (ec1702_3440_1_2455 n)) (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4904 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3189) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_3189 Bool.false (nat_lit 255) (ec1702_3440_1_4862 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4917 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (ec1702_3440_1_2369 I A C n) ec1702_3440_1_2507 → @Eq.{1} Real (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_2276 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3145 ec1702_3440_1_2507) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4234 I A C n (ec1702_3440_1_2276 I A C n) (ec1702_3440_1_2369 I A C n) ec1702_3440_1_3145 ec1702_3440_1_2507 (ec1702_3440_1_4868 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4925 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_1010 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2383 ec1702_3440_1_3215) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4239 I A C n (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_1010 I A C n) ec1702_3440_1_2383 ec1702_3440_1_3215 (ec1702_3440_1_4226 I A C n ec1702_3440_1_1438 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_4022 I A C n) (ec1702_3440_1_4539 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_4219 I A C n) (ec1702_3440_1_502 I A C) (ec1702_3440_1_60 n) ec1702_3440_1_2355 ec1702_3440_1_2150 (ec1702_3440_1_4677 I A C n) (ec1702_3440_1_4712 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4927 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_2811 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1839 ec1702_3440_1_2811) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_1839 ec1702_3440_1_2811 Bool.true Bool.false (ec1702_3440_1_4888 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4939 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_796 ec1702_3440_1_3106 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_796 ec1702_3440_1_182 ec1702_3440_1_3106 (ec1702_3440_1_4886 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4942 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (ec1702_3440_1_1697 n) ec1702_3440_1_2624 → @Eq.{1} Real (ec1702_3440_1_2048 n) (ec1702_3440_1_1697 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2146 ec1702_3440_1_2624) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4388 I A C n (ec1702_3440_1_2048 n) (ec1702_3440_1_1697 n) ec1702_3440_1_2146 ec1702_3440_1_2624 (ec1702_3440_1_4885 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4946 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1373 n) (ec1702_3440_1_1309 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2231 ec1702_3440_1_2063) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4234 I A C n (ec1702_3440_1_1309 n) (ec1702_3440_1_1373 n) ec1702_3440_1_2231 ec1702_3440_1_2063 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.negM (ec1702_3440_1_4219 I A C n) (ec1702_3440_1_1287 n) ec1702_3440_1_2231 (ec1702_3440_1_4232 I A C n ec1702_3440_1_1283 (ec1702_3440_1_1287 n) (ec1702_3440_1_3782 n) (ec1702_3440_1_4693 I A C n))) (ec1702_3440_1_4232 I A C n ec1702_3440_1_994 (ec1702_3440_1_1373 n) ec1702_3440_1_3284 (ec1702_3440_1_4726 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4947 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_418 (ec1702_3440_1_272 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_561 (ec1702_3440_1_2143 n) ec1702_3440_1_2374 ec1702_3440_1_418 (ec1702_3440_1_272 n) ec1702_3440_1_773 ec1702_3440_1_1112 (ec1702_3440_1_2509 n ec1702_3440_1_306 ec1702_3440_1_523 (nat_lit 425) (ec1702_3440_1_2439 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 2724)) (ec1702_3440_1_3881 n))) (ec1702_3440_1_2477 n (ec1702_3440_1_60 n) ec1702_3440_1_942 (nat_lit 128) (ec1702_3440_1_2429 n ec1702_3440_1_259 (ec1702_3440_1_60 n) ec1702_3440_1_1849 (ec1702_3440_1_2455 n))) (nat_lit 0) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_4900 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4948 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2231 ec1702_3440_1_2063) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4946 I A C n (ec1702_3440_1_1302 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4949 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1296 n) (ec1702_3440_1_271 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2232 ec1702_3440_1_2116) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4234 I A C n (ec1702_3440_1_271 n) (ec1702_3440_1_1296 n) ec1702_3440_1_2232 ec1702_3440_1_2116 (ec1702_3440_1_4236 I A C n (ec1702_3440_1_60 n) ec1702_3440_1_2184 (nat_lit 10) (ec1702_3440_1_4226 I A C n ec1702_3440_1_1181 (ec1702_3440_1_60 n) (ec1702_3440_1_3710 n) (ec1702_3440_1_4705 I A C n))) (ec1702_3440_1_4232 I A C n ec1702_3440_1_1062 (ec1702_3440_1_1296 n) (ec1702_3440_1_3570 n) (ec1702_3440_1_4713 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4950 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2232 ec1702_3440_1_2116) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4949 I A C n (ec1702_3440_1_897 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4951 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1487 (ec1702_3440_1_4364 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1487 (ec1702_3440_1_292 n) (ec1702_3440_1_4364 I A C n) (ec1702_3440_1_4842 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4952 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_292 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_1487) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_1487 (ec1702_3440_1_292 n) (ec1702_3440_1_4364 I A C n) (ec1702_3440_1_4842 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4953 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (ec1702_3440_1_292 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_1487) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_1487 (ec1702_3440_1_292 n) (ec1702_3440_1_4364 I A C n) (ec1702_3440_1_4842 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4957 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2596 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_1594) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_1594 (ec1702_3440_1_2596 I A C n) (ec1702_3440_1_4479 I A C n) (ec1702_3440_1_4792 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4958 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_2596 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_1594) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_1594 (ec1702_3440_1_2596 I A C n) (ec1702_3440_1_4479 I A C n) (ec1702_3440_1_4792 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4959 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1594 (ec1702_3440_1_4479 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1594 (ec1702_3440_1_2596 I A C n) (ec1702_3440_1_4479 I A C n) (ec1702_3440_1_4792 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4974 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 255)) ec1702_3440_1_3108) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_3108 Bool.false (nat_lit 255) (ec1702_3440_1_4948 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4978 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 511)) ec1702_3440_1_3135) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_3135 Bool.false (nat_lit 511) (ec1702_3440_1_4950 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4979 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_501 ec1702_3440_1_2939 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_501 ec1702_3440_1_167 ec1702_3440_1_2939 (ec1702_3440_1_4939 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4984 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2420 n) (Nat.add ec1702_3440_1_805 ec1702_3440_1_1057) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2420 n) ec1702_3440_1_418 (ec1702_3440_1_272 n) ec1702_3440_1_805 ec1702_3440_1_1057 (ec1702_3440_1_2435 n ec1702_3440_1_306 ec1702_3440_1_635 (nat_lit 425) (ec1702_3440_1_2424 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22632)) (ec1702_3440_1_3875 n))) (ec1702_3440_1_2444 n (ec1702_3440_1_60 n) ec1702_3440_1_973 (nat_lit 128) (ec1702_3440_1_2407 n ec1702_3440_1_224 (ec1702_3440_1_60 n) (ec1702_3440_1_1836 n) (ec1702_3440_1_2415 n))) (ec1702_3440_1_4947 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4988 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2420 n) (Nat.mul (Nat.succ (nat_lit 9)) ec1702_3440_1_1511) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2457 n ec1702_3440_1_1511 Bool.false (nat_lit 9) (ec1702_3440_1_4984 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4994 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_2276 I A C n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3145 ec1702_3440_1_2507) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4917 I A C n (ec1702_3440_1_4232 I A C n ec1702_3440_1_1518 (ec1702_3440_1_2369 I A C n) (ec1702_3440_1_4104 I A C n) (ec1702_3440_1_4223 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_4995 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2420 n) ec1702_3440_1_1647 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2420 n) (Nat.add ec1702_3440_1_1645 ec1702_3440_1_1647) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2420 n) ec1702_3440_1_1645 ec1702_3440_1_1647 Bool.false Bool.false (ec1702_3440_1_4988 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5001 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) (Nat.add ec1702_3440_1_926 ec1702_3440_1_1279) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2878 I A C n ec1702_3440_1_418 (ec1702_3440_1_272 n) ec1702_3440_1_926 ec1702_3440_1_1279 (ec1702_3440_1_3074 I A C n (nat_lit 425) (ec1702_3440_1_4245 I A C n)) (ec1702_3440_1_2869 I A C n (ec1702_3440_1_60 n) ec1702_3440_1_1171 (nat_lit 128) (ec1702_3440_1_2856 I A C n ec1702_3440_1_399 (ec1702_3440_1_60 n) (ec1702_3440_1_2261 I A C n) (ec1702_3440_1_2851 I A C n))) (ec1702_3440_1_4947 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5004 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) (Nat.mul (Nat.succ (nat_lit 63)) ec1702_3440_1_1765) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2860 I A C n ec1702_3440_1_1765 Bool.false (nat_lit 63) (ec1702_3440_1_5001 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5012 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) ec1702_3440_1_2281 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2847 I A C n) (Nat.add ec1702_3440_1_1840 ec1702_3440_1_2281) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2884 I A C n ec1702_3440_1_1840 ec1702_3440_1_2281 Bool.false Bool.false (ec1702_3440_1_5004 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5013 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_3223 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3149 ec1702_3440_1_3223) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3149 ec1702_3440_1_3223 Bool.false Bool.false (ec1702_3440_1_4974 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5014 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_3288 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3176 ec1702_3440_1_3288) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3176 ec1702_3440_1_3288 Bool.false Bool.false (ec1702_3440_1_4978 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5024 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_354 ec1702_3440_1_2702 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_354 ec1702_3440_1_165 ec1702_3440_1_2702 (ec1702_3440_1_4979 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5034 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2420 n) (Nat.add ec1702_3440_1_1645 ec1702_3440_1_1647) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4995 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_2457 n ec1702_3440_1_1542 Bool.false (nat_lit 127) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_2420 n) (ec1702_3440_1_271 n) (ec1702_3440_1_1296 n) ec1702_3440_1_1123 ec1702_3440_1_730 (ec1702_3440_1_2435 n (ec1702_3440_1_60 n) ec1702_3440_1_921 (nat_lit 10) (ec1702_3440_1_2424 n ec1702_3440_1_224 (ec1702_3440_1_60 n) (ec1702_3440_1_1836 n) (ec1702_3440_1_2415 n))) (ec1702_3440_1_2407 n ec1702_3440_1_89 (ec1702_3440_1_1296 n) ec1702_3440_1_811 (ec1702_3440_1_3585 n)) (ec1702_3440_1_897 n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5041 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1361 (ec1702_3440_1_4332 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1361 (ec1702_3440_1_1851 I A C n) (ec1702_3440_1_4332 I A C n) (ec1702_3440_1_4951 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5042 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1851 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_1361) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_1361 (ec1702_3440_1_1851 I A C n) (ec1702_3440_1_4332 I A C n) (ec1702_3440_1_4951 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5043 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (ec1702_3440_1_1851 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_1361) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_1361 (ec1702_3440_1_1851 I A C n) (ec1702_3440_1_4332 I A C n) (ec1702_3440_1_4951 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5059 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_267 ec1702_3440_1_1872 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_267 ec1702_3440_1_1342 ec1702_3440_1_1872 (ec1702_3440_1_5024 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5061 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 ec1702_3440_1_267) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4378 I A C n ec1702_3440_1_267 ec1702_3440_1_1342 ec1702_3440_1_1872 (ec1702_3440_1_5024 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5072 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE ec1702_3440_1_490 (ec1702_3440_1_1349 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLE (nat_lit 22632) ec1702_3440_1_383 (ec1702_3440_1_2134 n) (Nat.add ec1702_3440_1_1645 ec1702_3440_1_1647) ec1702_3440_1_490 (ec1702_3440_1_1349 n) (Nat.mul (nat_lit 2125) ec1702_3440_1_528) (Nat.mul (nat_lit 64) ec1702_3440_1_857) (ec1702_3440_1_2444 n ec1702_3440_1_306 ec1702_3440_1_528 (nat_lit 2125) (ec1702_3440_1_2407 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 22632)) (ec1702_3440_1_3875 n))) (ec1702_3440_1_2435 n (ec1702_3440_1_1296 n) ec1702_3440_1_857 (nat_lit 64) (ec1702_3440_1_2424 n ec1702_3440_1_89 (ec1702_3440_1_1296 n) ec1702_3440_1_811 (ec1702_3440_1_3585 n))) (nat_lit 1) (@Eq.refl.{1} Bool Bool.true) Bool.false (ec1702_3440_1_5034 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5091 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1530 (ec1702_3440_1_4442 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1530 (ec1702_3440_1_2335 I A C n) (ec1702_3440_1_4442 I A C n) (ec1702_3440_1_4959 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5092 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_2335 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_1530) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_1530 (ec1702_3440_1_2335 I A C n) (ec1702_3440_1_4442 I A C n) (ec1702_3440_1_4959 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5093 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2335 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_1530) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_1530 (ec1702_3440_1_2335 I A C n) (ec1702_3440_1_4442 I A C n) (ec1702_3440_1_4959 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5094 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1332 (ec1702_3440_1_60 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1736 ec1702_3440_1_2150) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4782 I A C n (ec1702_3440_1_4712 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5095 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) ec1702_3440_1_129 ec1702_3440_1_797 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4375 I A C n ec1702_3440_1_129 ec1702_3440_1_1332 ec1702_3440_1_797 (ec1702_3440_1_5059 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5099 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 3) ec1702_3440_1_1342) (Nat.mul (nat_lit 3) ec1702_3440_1_1946) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4383 I A C n ec1702_3440_1_1342 ec1702_3440_1_1946 (nat_lit 3) (ec1702_3440_1_5061 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5111 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2637 I A C n) (Nat.add ec1702_3440_1_698 ec1702_3440_1_1137) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2655 I A C n ec1702_3440_1_490 (ec1702_3440_1_1349 n) ec1702_3440_1_698 ec1702_3440_1_1137 (ec1702_3440_1_2652 I A C n ec1702_3440_1_306 ec1702_3440_1_503 (nat_lit 2125) (ec1702_3440_1_2626 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 9012)) (ec1702_3440_1_3893 I A C n))) (ec1702_3440_1_2656 I A C n (ec1702_3440_1_1296 n) ec1702_3440_1_918 (nat_lit 64) (ec1702_3440_1_2634 I A C n ec1702_3440_1_283 (ec1702_3440_1_1296 n) (ec1702_3440_1_1453 I A C) (ec1702_3440_1_2622 I A C n))) (ec1702_3440_1_5072 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5114 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2812 n) (Nat.add ec1702_3440_1_751 ec1702_3440_1_1132) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLE (ec1702_3440_1_2812 n) ec1702_3440_1_490 (ec1702_3440_1_1349 n) ec1702_3440_1_751 ec1702_3440_1_1132 (ec1702_3440_1_2839 n ec1702_3440_1_306 ec1702_3440_1_539 (nat_lit 2125) (ec1702_3440_1_2816 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 573833472)) (ec1702_3440_1_3974 n))) (ec1702_3440_1_2841 n (ec1702_3440_1_1296 n) ec1702_3440_1_967 (nat_lit 64) (ec1702_3440_1_2820 n ec1702_3440_1_244 (ec1702_3440_1_1296 n) (ec1702_3440_1_1775 n) (ec1702_3440_1_2817 n))) (ec1702_3440_1_5072 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5115 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2637 I A C n) ec1702_3440_1_1583 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2637 I A C n) (Nat.add ec1702_3440_1_1558 ec1702_3440_1_1583) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2637 I A C n) ec1702_3440_1_1558 ec1702_3440_1_1583 Bool.false Bool.false (ec1702_3440_1_5111 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5121 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (ec1702_3440_1_60 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_1333) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_1333 (ec1702_3440_1_60 n) (ec1702_3440_1_4310 I A C n) (ec1702_3440_1_5041 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5122 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1333 (ec1702_3440_1_4310 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1333 (ec1702_3440_1_60 n) (ec1702_3440_1_4310 I A C n) (ec1702_3440_1_5041 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5123 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_60 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_1333) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_1333 (ec1702_3440_1_60 n) (ec1702_3440_1_4310 I A C n) (ec1702_3440_1_5041 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5124 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2812 n) (Nat.mul (Nat.succ (nat_lit 65535)) ec1702_3440_1_1562) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_2822 n ec1702_3440_1_1562 Bool.false (nat_lit 65535) (ec1702_3440_1_5114 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5129 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 178512) ec1702_3440_1_1603 (Nat.add (Nat.add ec1702_3440_1_4319 ec1702_3440_1_4409) (Nat.mul (Nat.succ n_1) (Nat.add (Nat.add ec1702_3440_1_2498 ec1702_3440_1_1862) (ec1702_3440_1_1637 ec1702_3440_1_1438))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)) (Nat.add ec1702_3440_1_4319 ec1702_3440_1_4409) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_2933 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n) (Nat.add ec1702_3440_1_4319 ec1702_3440_1_4409) (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_2933 I A C n) (ec1702_3440_1_1637 ec1702_3440_1_1438) (Nat.add ec1702_3440_1_2498 ec1702_3440_1_1862) (ec1702_3440_1_4232 I A C n ec1702_3440_1_1438 (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_4022 I A C n) (ec1702_3440_1_4539 I A C n)) (ec1702_3440_1_4894 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5130 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 178512) ec1702_3440_1_1603 (Nat.add (Nat.add ec1702_3440_1_4319 ec1702_3440_1_4409) (Nat.mul (Nat.succ (nat_lit 255)) (Nat.add (Nat.add ec1702_3440_1_2498 ec1702_3440_1_1862) (ec1702_3440_1_1637 ec1702_3440_1_1438))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)) (Nat.add ec1702_3440_1_4319 ec1702_3440_1_4409) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_2933 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5129 I A C n (nat_lit 255)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5131 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 178512) ec1702_3440_1_1603 (ec1702_3440_1_4192 I A C n)) (Nat.add ec1702_3440_1_4319 ec1702_3440_1_4409) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_1165 I A C n) (ec1702_3440_1_2933 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5130 I A C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5136 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2812 n) ec1702_3440_1_2026 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2812 n) (Nat.add ec1702_3440_1_1631 ec1702_3440_1_2026) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.sum (ec1702_3440_1_2812 n) ec1702_3440_1_1631 ec1702_3440_1_2026 Bool.false Bool.true (ec1702_3440_1_5124 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5140 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1735 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4376 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13968)) (ec1702_3440_1_5095 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5141 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1735 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4378 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 13968)) (ec1702_3440_1_5095 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5143 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add ec1702_3440_1_308 ec1702_3440_1_182)) (Nat.add ec1702_3440_1_1998 ec1702_3440_1_2004) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4235 I A C n ec1702_3440_1_308 ec1702_3440_1_182 ec1702_3440_1_1998 ec1702_3440_1_2004 (ec1702_3440_1_4236 I A C n ec1702_3440_1_167 ec1702_3440_1_1919 (nat_lit 1) (ec1702_3440_1_4226 I A C n ec1702_3440_1_596 ec1702_3440_1_167 ec1702_3440_1_2934 (ec1702_3440_1_4743 I A C n))) (ec1702_3440_1_4226 I A C n ec1702_3440_1_696 ec1702_3440_1_182 ec1702_3440_1_3120 (ec1702_3440_1_4732 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5149 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3100 n) (Nat.add ec1702_3440_1_930 ec1702_3440_1_1253) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3107 n ec1702_3440_1_490 (ec1702_3440_1_1349 n) ec1702_3440_1_930 ec1702_3440_1_1253 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.scaleM (ec1702_3440_1_3100 n) ec1702_3440_1_306 ec1702_3440_1_746 (nat_lit 2125) (ec1702_3440_1_3099 n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 17460)) (ec1702_3440_1_4254 n))) (ec1702_3440_1_3115 n (ec1702_3440_1_1296 n) ec1702_3440_1_1215 (nat_lit 64) (ec1702_3440_1_3098 n ec1702_3440_1_365 (ec1702_3440_1_1296 n) ec1702_3440_1_2328 (ec1702_3440_1_3092 n))) (ec1702_3440_1_5072 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5161 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3100 n) ec1702_3440_1_1148 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3100 n) (Nat.add ec1702_3440_1_1728 ec1702_3440_1_1148) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3121 n ec1702_3440_1_1728 ec1702_3440_1_1148 Bool.false Bool.true (ec1702_3440_1_5149 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5169 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1736 ec1702_3440_1_2150) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5094 I A C n (ec1702_3440_1_4499 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5177 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4219 I A C n) ec1702_3440_1_165 ec1702_3440_1_1841 → @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2995 ec1702_3440_1_1841) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4234 I A C n ec1702_3440_1_839 ec1702_3440_1_165 ec1702_3440_1_2995 ec1702_3440_1_1841 (ec1702_3440_1_5143 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5184 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) ec1702_3440_1_1342 ec1702_3440_1_1946 → @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1813 ec1702_3440_1_1946) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4384 I A C n ec1702_3440_1_306 ec1702_3440_1_1342 ec1702_3440_1_1813 ec1702_3440_1_1946 (ec1702_3440_1_5140 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5185 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_2048 n) (ec1702_3440_1_1697 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2146 ec1702_3440_1_2624) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4942 I A C n (ec1702_3440_1_4378 I A C n ec1702_3440_1_1548 (ec1702_3440_1_1697 n) (ec1702_3440_1_4128 I A C n) (ec1702_3440_1_4683 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5195 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 3327)) ec1702_3440_1_2966) Bool.false :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_2966 Bool.false (nat_lit 3327) (ec1702_3440_1_5169 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5202 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3100 n) (Nat.add ec1702_3440_1_1728 ec1702_3440_1_1148) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5161 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_3104 n ec1702_3440_1_935 Bool.true (nat_lit 12) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_3100 n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_678 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_3100 n)) (ec1702_3440_1_4334 n) OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5203 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_167 ec1702_3440_1_1342 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1810 ec1702_3440_1_1932) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4234 I A C n ec1702_3440_1_1342 ec1702_3440_1_167 ec1702_3440_1_1810 ec1702_3440_1_1932 (ec1702_3440_1_4765 I A C n) (ec1702_3440_1_4232 I A C n ec1702_3440_1_596 ec1702_3440_1_167 ec1702_3440_1_2934 (ec1702_3440_1_4743 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5204 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1810 ec1702_3440_1_1932) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5203 I A C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.Scale.K2 Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5213 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (ec1702_3440_1_1296 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_1264) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_1264 (ec1702_3440_1_1296 n) (ec1702_3440_1_4280 I A C n) (ec1702_3440_1_5122 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5214 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1264 (ec1702_3440_1_4280 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1264 (ec1702_3440_1_1296 n) (ec1702_3440_1_4280 I A C n) (ec1702_3440_1_5122 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5215 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1296 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_1264) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_1264 (ec1702_3440_1_1296 n) (ec1702_3440_1_4280 I A C n) (ec1702_3440_1_5122 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5219 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_2812 n) (Nat.add ec1702_3440_1_1631 ec1702_3440_1_2026) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5136 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_2822 n ec1702_3440_1_1951 Bool.true (nat_lit 63) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_2812 n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.scale (nat_lit 65536) (ec1702_3440_1_1296 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_1234 n) ec1702_3440_1_471) ec1702_3440_1_1048 ec1702_3440_1_1362 (ec1702_3440_1_2839 n (ec1702_3440_1_1296 n) ec1702_3440_1_925 (nat_lit 65536) (ec1702_3440_1_2816 n ec1702_3440_1_244 (ec1702_3440_1_1296 n) (ec1702_3440_1_1775 n) (ec1702_3440_1_2817 n))) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_2812 n) (ec1702_3440_1_1234 n) ec1702_3440_1_471 ec1702_3440_1_814 ec1702_3440_1_784 (ec1702_3440_1_2820 n ec1702_3440_1_153 (ec1702_3440_1_1234 n) ec1702_3440_1_714 (ec1702_3440_1_3754 n)) (ec1702_3440_1_3034 n (nat_lit 1048576) (ec1702_3440_1_4110 n))) ((OAI.NumberTheory.Transcendence.Arith.Scl.Rules.log_rules Bool.true (ec1702_3440_1_1234 n)).2.1 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEvenRules n ec1702_3440_1_220 (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.powEven (nat_lit 5))).1)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5220 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LT.lt.{0} Real Real.instLT OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_1781) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofLT (ec1702_3440_1_4379 I A C n) OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_306 (nat_lit 0) ec1702_3440_1_1781 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroM (ec1702_3440_1_4379 I A C n)) (ec1702_3440_1_5141 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5221 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add (nat_lit 0) ec1702_3440_1_1781) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5220 I A C n OAI.NumberTheory.Transcendence.Arith.Scl.Rules.one_rule

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5225 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_3224 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3007 ec1702_3440_1_3224) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3007 ec1702_3440_1_3224 Bool.false Bool.false (ec1702_3440_1_5195 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5227 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_1964 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_1435) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_1435 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_4436 I A C n) (ec1702_3440_1_5091 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5228 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1964 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_1435) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_1435 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_4436 I A C n) (ec1702_3440_1_5091 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5229 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1435 (ec1702_3440_1_4436 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1435 (ec1702_3440_1_1964 I A C) (ec1702_3440_1_4436 I A C n) (ec1702_3440_1_5091 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5230 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @LE.le.{0} Real Real.instLE ec1702_3440_1_1395 ec1702_3440_1_291 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1861 ec1702_3440_1_2058) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4785 I A C n (ec1702_3440_1_4238 I A C n ec1702_3440_1_182 ec1702_3440_1_1984 (nat_lit 256) (ec1702_3440_1_4232 I A C n ec1702_3440_1_696 ec1702_3440_1_182 ec1702_3440_1_3120 (ec1702_3440_1_4732 I A C n)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5231 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1861 ec1702_3440_1_2058) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5230 I A C n ec1702_3440_1_899

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5237 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 3327)) ec1702_3440_1_2893) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_2893 Bool.false (nat_lit 3327) (ec1702_3440_1_5204 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5241 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2146 ec1702_3440_1_2624) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5185 I A C n (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec1702_3440_1_2008 n) (ec1702_3440_1_1598 n) (ec1702_3440_1_4477 n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5255 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 657)) ec1702_3440_1_1873) Bool.true :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_1873 Bool.true (nat_lit 657) (ec1702_3440_1_5221 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5256 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1332 ec1702_3440_1_165 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1848 ec1702_3440_1_1738) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4234 I A C n ec1702_3440_1_165 ec1702_3440_1_1332 ec1702_3440_1_1848 ec1702_3440_1_1738 (ec1702_3440_1_4226 I A C n ec1702_3440_1_325 ec1702_3440_1_165 ec1702_3440_1_2703 (ec1702_3440_1_4750 I A C n)) (ec1702_3440_1_4232 I A C n ec1702_3440_1_98 ec1702_3440_1_1332 ec1702_3440_1_834 (ec1702_3440_1_4764 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5257 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (ec1702_3440_1_4379 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.add (ec1702_3440_1_2647 I A C n) ec1702_3440_1_1381) (Nat.add ec1702_3440_1_2727 ec1702_3440_1_1994) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4381 I A C n (ec1702_3440_1_2647 I A C n) ec1702_3440_1_1381 ec1702_3440_1_2727 ec1702_3440_1_1994 (ec1702_3440_1_4378 I A C n ec1702_3440_1_1670 (ec1702_3440_1_2647 I A C n) (ec1702_3440_1_4308 I A C n) (ec1702_3440_1_4377 I A C n)) (ec1702_3440_1_5099 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5258 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 12)) ec1702_3440_1_2957) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_2957 Bool.false (nat_lit 12) (ec1702_3440_1_5231 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5260 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1848 ec1702_3440_1_1738) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5256 I A C n ec1702_3440_1_1508

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5261 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_481 (ec1702_3440_1_1234 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 573833472) ec1702_3440_1_343 (ec1702_3440_1_2620 n) (Nat.add ec1702_3440_1_1631 ec1702_3440_1_2026) ec1702_3440_1_481 (ec1702_3440_1_1234 n) (Nat.mul (nat_lit 1127424) ec1702_3440_1_580) (ec1702_3440_1_479 ec1702_3440_1_153) (ec1702_3440_1_3034 n (nat_lit 1127424) (ec1702_3440_1_4110 n)) (ec1702_3440_1_2816 n ec1702_3440_1_153 (ec1702_3440_1_1234 n) ec1702_3440_1_714 (ec1702_3440_1_3754 n)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5219 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5262 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LE.le.{0} Real Real.instLE (ec1702_3440_1_1234 n) (ec1702_3440_1_331 I A C) → @LT.lt.{0} Real Real.instLT ec1702_3440_1_481 (ec1702_3440_1_331 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.chainSW ec1702_3440_1_481 (ec1702_3440_1_1234 n) (ec1702_3440_1_331 I A C) (ec1702_3440_1_5261 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5264 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_481 (ec1702_3440_1_331 I A C) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5262 I A ec_h0 ec_h2 C n H h (ec1702_3440_1_508 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5271 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 63)) ec1702_3440_1_3277) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_3277 Bool.false (nat_lit 63) (ec1702_3440_1_5241 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5272 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 3327)) ec1702_3440_1_2825) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_2825 Bool.false (nat_lit 3327) (ec1702_3440_1_5260 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5274 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_292 n) (ec1702_3440_1_176 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2312 ec1702_3440_1_2385) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4876 I A C n (ec1702_3440_1_4378 I A C n ec1702_3440_1_1340 (ec1702_3440_1_292 n) (ec1702_3440_1_3928 n) (ec1702_3440_1_4734 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5275 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2312 ec1702_3440_1_2385) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5274 I A C n (ec1702_3440_1_163 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5278 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_182) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_1209) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_1209 ec1702_3440_1_182 (ec1702_3440_1_4259 I A C n) (ec1702_3440_1_5214 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5279 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1209 (ec1702_3440_1_4259 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1209 ec1702_3440_1_182 (ec1702_3440_1_4259 I A C n) (ec1702_3440_1_5214 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5280 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) ec1702_3440_1_182 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_1209) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_1209 ec1702_3440_1_182 (ec1702_3440_1_4259 I A C n) (ec1702_3440_1_5214 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5281 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_3262 Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3004 ec1702_3440_1_3262) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3004 ec1702_3440_1_3262 Bool.false Bool.true (ec1702_3440_1_5258 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5290 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_3725 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1959 ec1702_3440_1_3725) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_1959 ec1702_3440_1_3725 Bool.true Bool.false (ec1702_3440_1_5255 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5295 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1660 ec1702_3440_1_1786) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4826 I A C n (ec1702_3440_1_4232 I A C n ec1702_3440_1_208 ec1702_3440_1_1342 ec1702_3440_1_1877 (ec1702_3440_1_4756 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5297 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1660 ec1702_3440_1_1786) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5295 I A C n ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5319 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_3769 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2887 ec1702_3440_1_3769) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_2887 ec1702_3440_1_3769 Bool.false Bool.false (ec1702_3440_1_5272 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5321 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3100 n) (Nat.add ec1702_3440_1_2252 ec1702_3440_1_2284) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3121 n ec1702_3440_1_2252 ec1702_3440_1_2284 Bool.false Bool.true (ec1702_3440_1_3121 n ec1702_3440_1_1242 ec1702_3440_1_1643 Bool.false Bool.false (ec1702_3440_1_3104 n ec1702_3440_1_1071 Bool.false (nat_lit 63) (ec1702_3440_1_3107 n ec1702_3440_1_493 OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.zero ec1702_3440_1_948 (nat_lit 0) (ec1702_3440_1_3099 n ec1702_3440_1_124 ec1702_3440_1_493 ec1702_3440_1_791 (ec1702_3440_1_4121 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.zeroP (ec1702_3440_1_3100 n)) ec1702_3440_1_870)) (ec1702_3440_1_3104 n ec1702_3440_1_1555 Bool.false (nat_lit 2111) (ec1702_3440_1_3107 n ec1702_3440_1_1342 ec1702_3440_1_306 ec1702_3440_1_1060 ec1702_3440_1_678 (ec1702_3440_1_3099 n ec1702_3440_1_237 ec1702_3440_1_1342 ec1702_3440_1_1430 (ec1702_3440_1_3914 n)) (ec1702_3440_1_4334 n) ec1702_3440_1_2585))) (ec1702_3440_1_5202 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5322 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3109 I A C n) (Nat.add ec1702_3440_1_988 ec1702_3440_1_1063) Bool.true :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3129 I A C n ec1702_3440_1_481 (ec1702_3440_1_331 I A C) ec1702_3440_1_988 ec1702_3440_1_1063 (ec1702_3440_1_3294 I A C n (nat_lit 1127424) (ec1702_3440_1_4336 I A C n)) (ec1702_3440_1_3103 I A C n ec1702_3440_1_253 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1663 I A C n) (ec1702_3440_1_3921 I A C n)) (ec1702_3440_1_5264 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5323 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_3486 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3299 ec1702_3440_1_3486) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_3299 ec1702_3440_1_3486 Bool.false Bool.false (ec1702_3440_1_5271 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5324 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 63)) ec1702_3440_1_3265) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_3265 Bool.false (nat_lit 63) (ec1702_3440_1_5275 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5329 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3109 I A C n) ec1702_3440_1_2189 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3109 I A C n) (Nat.add ec1702_3440_1_1610 ec1702_3440_1_2189) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_3124 I A C n ec1702_3440_1_1610 ec1702_3440_1_2189 Bool.true Bool.false (ec1702_3440_1_5322 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5331 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1287 n) (ec1702_3440_1_225 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2350 ec1702_3440_1_2344) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4878 I A C n (ec1702_3440_1_4378 I A C n ec1702_3440_1_1271 (ec1702_3440_1_1287 n) (ec1702_3440_1_3838 n) (ec1702_3440_1_4749 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5332 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2350 ec1702_3440_1_2344) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5331 I A C n (ec1702_3440_1_898 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5333 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 11817)) ec1702_3440_1_2770) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_2770 Bool.false (nat_lit 11817) (ec1702_3440_1_5297 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5336 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real (ec1702_3440_1_1373 n) (ec1702_3440_1_1309 n) → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2241 ec1702_3440_1_2353) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4883 I A C n (ec1702_3440_1_4376 I A C n ec1702_3440_1_1271 (ec1702_3440_1_1287 n) (ec1702_3440_1_3838 n) (ec1702_3440_1_4749 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5338 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2241 ec1702_3440_1_2353) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5336 I A C n (ec1702_3440_1_1302 n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5339 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_1108 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_1408) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_1408 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4427 I A C n) (ec1702_3440_1_5229 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5340 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1408 (ec1702_3440_1_4427 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1408 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4427 I A C n) (ec1702_3440_1_5229 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5341 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1108 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_1408) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_1408 (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_4427 I A C n) (ec1702_3440_1_5229 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5353 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) ec1702_3440_1_167 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_1088) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_1088 ec1702_3440_1_167 (ec1702_3440_1_4246 I A C n) (ec1702_3440_1_5279 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5354 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_1088 (ec1702_3440_1_4246 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_1088 ec1702_3440_1_167 (ec1702_3440_1_4246 I A C n) (ec1702_3440_1_5279 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5355 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_167) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_1088) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_1088 ec1702_3440_1_167 (ec1702_3440_1_4246 I A C n) (ec1702_3440_1_5279 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5360 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 63)) ec1702_3440_1_3266) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_3266 Bool.false (nat_lit 63) (ec1702_3440_1_5332 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5362 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 63)) ec1702_3440_1_3237) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_3237 Bool.false (nat_lit 63) (ec1702_3440_1_5338 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5364 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1871 I A C n)) (ec1702_3440_1_1773 ec1702_3440_1_1390) → ∀ (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13968) ec1702_3440_1_1735 (Nat.add (Nat.add ec1702_3440_1_4371 ec1702_3440_1_4448) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_1773 ec1702_3440_1_1390) (Nat.add ec1702_3440_1_2727 ec1702_3440_1_1994))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (Nat.add ec1702_3440_1_4371 ec1702_3440_1_4448) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3025 I A C n) (ec1702_3440_1_1871 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n) (Nat.add ec1702_3440_1_4371 ec1702_3440_1_4448) (ec1702_3440_1_3025 I A C n) (ec1702_3440_1_1871 I A C n) (Nat.add ec1702_3440_1_2727 ec1702_3440_1_1994) (ec1702_3440_1_1773 ec1702_3440_1_1390) (ec1702_3440_1_5257 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5372 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → @LT.lt.{0} Real Real.instLT ec1702_3440_1_1720 (ec1702_3440_1_1296 n) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ OAI.NumberTheory.Transcendence.Arith.Scl.Pack.concludeLT (nat_lit 17460) ec1702_3440_1_544 (ec1702_3440_1_2965 n) (Nat.add ec1702_3440_1_2252 ec1702_3440_1_2284) ec1702_3440_1_1720 (ec1702_3440_1_1296 n) (Nat.add ec1702_3440_1_984 ec1702_3440_1_1217) (ec1702_3440_1_666 ec1702_3440_1_365) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addP (ec1702_3440_1_3100 n) ec1702_3440_1_493 ec1702_3440_1_1407 ec1702_3440_1_984 ec1702_3440_1_1217 (ec1702_3440_1_3098 n ec1702_3440_1_124 ec1702_3440_1_493 ec1702_3440_1_791 (ec1702_3440_1_4121 n)) (ec1702_3440_1_3115 n ec1702_3440_1_1342 ec1702_3440_1_1119 (nat_lit 33) (ec1702_3440_1_3098 n ec1702_3440_1_237 ec1702_3440_1_1342 ec1702_3440_1_1430 (ec1702_3440_1_3914 n)))) (ec1702_3440_1_3099 n ec1702_3440_1_365 (ec1702_3440_1_1296 n) ec1702_3440_1_2328 (ec1702_3440_1_3092 n)) (nat_lit 63) (@Eq.refl.{1} Bool Bool.true) (ec1702_3440_1_5321 I A ec_h0 ec_h2 C n H h)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5388 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_3289 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3260 ec1702_3440_1_3289) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_3260 ec1702_3440_1_3289 Bool.false Bool.false (ec1702_3440_1_5362 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5394 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_944 (ec1702_3440_1_4213 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_944 ec1702_3440_1_165 (ec1702_3440_1_4213 I A C n) (ec1702_3440_1_5354 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5395 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_165) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_944) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_944 ec1702_3440_1_165 (ec1702_3440_1_4213 I A C n) (ec1702_3440_1_5354 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5396 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) ec1702_3440_1_165 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_944) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_944 ec1702_3440_1_165 (ec1702_3440_1_4213 I A C n) (ec1702_3440_1_5354 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5402 :
    ∀ (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real), @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_3109 I A C n) (Nat.add ec1702_3440_1_1610 ec1702_3440_1_2189) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (ec_h0 : Fintype.{0} I) (ec_h2 : Fintype.{0} A) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n H : Real) (h : @OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame.Bounds I ec_h0 A ec_h2 C n H) ↦ ec1702_3440_1_5329 I A ec_h0 ec_h2 C n H h (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.ofEqRev (ec1702_3440_1_3109 I A C n) (ec1702_3440_1_1397 I A C n) (ec1702_3440_1_1582 I A C n) ec1702_3440_1_1619 ec1702_3440_1_1188 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.addM (ec1702_3440_1_3109 I A C n) (ec1702_3440_1_1108 I A C n) (ec1702_3440_1_331 I A C) ec1702_3440_1_902 ec1702_3440_1_1047 (ec1702_3440_1_3114 I A C n ec1702_3440_1_5 (ec1702_3440_1_1108 I A C n) ec1702_3440_1_774 (ec1702_3440_1_4119 I A C n)) (ec1702_3440_1_3114 I A C n ec1702_3440_1_253 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1663 I A C n) (ec1702_3440_1_3921 I A C n))) (ec1702_3440_1_3103 I A C n ec1702_3440_1_381 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_2123 I A C n) (ec1702_3440_1_3113 I A C n)) (ec1702_3440_1_4422 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5409 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3176 ec1702_3440_1_3288) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5014 I A C n (ec1702_3440_1_4237 I A C n ec1702_3440_1_3268 Bool.false (nat_lit 255) (ec1702_3440_1_4234 I A C n (ec1702_3440_1_694 I A C) (ec1702_3440_1_1494 I A C) ec1702_3440_1_2418 ec1702_3440_1_2287 (ec1702_3440_1_4236 I A C n (ec1702_3440_1_502 I A C) ec1702_3440_1_2349 (nat_lit 3) (ec1702_3440_1_4226 I A C n ec1702_3440_1_1376 (ec1702_3440_1_502 I A C) (ec1702_3440_1_3970 I A C n) (ec1702_3440_1_4651 I A C n))) (ec1702_3440_1_4232 I A C n ec1702_3440_1_1334 (ec1702_3440_1_1494 I A C) (ec1702_3440_1_3882 n) (ec1702_3440_1_4676 I A C n)) (ec1702_3440_1_1245 I A C)))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5411 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3612 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_1335) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_1335 (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_4373 I A C n) (ec1702_3440_1_5340 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5412 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1335 (ec1702_3440_1_4373 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1335 (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_4373 I A C n) (ec1702_3440_1_5340 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5413 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_3612 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_1335) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_1335 (ec1702_3440_1_3612 I A C n) (ec1702_3440_1_4373 I A C n) (ec1702_3440_1_5340 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5440 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_3755 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3790 ec1702_3440_1_3755) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3790 ec1702_3440_1_3755 Bool.false Bool.false (ec1702_3440_1_5409 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5447 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1342) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_758) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_758 ec1702_3440_1_1342 (ec1702_3440_1_4187 I A C n) (ec1702_3440_1_5394 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5448 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) ec1702_3440_1_1342 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_758) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_758 ec1702_3440_1_1342 (ec1702_3440_1_4187 I A C n) (ec1702_3440_1_5394 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5449 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_758 (ec1702_3440_1_4187 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_758 ec1702_3440_1_1342 (ec1702_3440_1_4187 I A C n) (ec1702_3440_1_5394 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5479 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1250 (ec1702_3440_1_4331 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1250 (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_4331 I A C n) (ec1702_3440_1_5412 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5480 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_2849 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_1250) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_1250 (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_4331 I A C n) (ec1702_3440_1_5412 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5481 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2849 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_1250) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_1250 (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_4331 I A C n) (ec1702_3440_1_5412 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5491 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_165 ec1702_3440_1_839 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2995 ec1702_3440_1_1841) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5177 I A C n (ec1702_3440_1_4232 I A C n ec1702_3440_1_325 ec1702_3440_1_165 ec1702_3440_1_2703 (ec1702_3440_1_4750 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5492 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2995 ec1702_3440_1_1841) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5491 I A C n ec1702_3440_1_892

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5497 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3624 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_567) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_567 (ec1702_3440_1_3624 I A C n) (ec1702_3440_1_3935 I A C n) (ec1702_3440_1_5449 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5499 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_567 (ec1702_3440_1_3935 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_567 (ec1702_3440_1_3624 I A C n) (ec1702_3440_1_3935 I A C n) (ec1702_3440_1_5449 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5500 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (ec1702_3440_1_3624 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_567) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_567 (ec1702_3440_1_3624 I A C n) (ec1702_3440_1_3935 I A C n) (ec1702_3440_1_5449 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5503 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3149 ec1702_3440_1_3223) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5013 I A C n (ec1702_3440_1_4904 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5506 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.mul (Nat.succ (nat_lit 3327)) ec1702_3440_1_3372) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4237 I A C n ec1702_3440_1_3372 Bool.false (nat_lit 3327) (ec1702_3440_1_5492 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5517 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_2941 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3401 ec1702_3440_1_2941) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3401 ec1702_3440_1_2941 Bool.false Bool.false (ec1702_3440_1_5506 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5525 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3787 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_320) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_320 (ec1702_3440_1_3787 I A C n) (ec1702_3440_1_2588 n) (ec1702_3440_1_5499 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5526 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_320 (ec1702_3440_1_2588 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_320 (ec1702_3440_1_3787 I A C n) (ec1702_3440_1_2588 n) (ec1702_3440_1_5499 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5527 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (ec1702_3440_1_3787 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_320) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_320 (ec1702_3440_1_3787 I A C n) (ec1702_3440_1_2588 n) (ec1702_3440_1_5499 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5538 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_2708 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_1175) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_1175 (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_4261 I A C n) (ec1702_3440_1_5479 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5539 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_2708 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_1175) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_1175 (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_4261 I A C n) (ec1702_3440_1_5479 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5540 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1175 (ec1702_3440_1_4261 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1175 (ec1702_3440_1_2708 I A C n) (ec1702_3440_1_4261 I A C n) (ec1702_3440_1_5479 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5560 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_1332) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_261) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_261 ec1702_3440_1_1332 (ec1702_3440_1_1712 n) (ec1702_3440_1_5526 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5561 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_261 (ec1702_3440_1_1712 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_261 ec1702_3440_1_1332 (ec1702_3440_1_1712 n) (ec1702_3440_1_5526 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5562 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) ec1702_3440_1_1332 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_261) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_261 ec1702_3440_1_1332 (ec1702_3440_1_1712 n) (ec1702_3440_1_5526 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5565 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) (n_1 : Nat), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13968) ec1702_3440_1_1735 (Nat.add (Nat.add ec1702_3440_1_4371 ec1702_3440_1_4448) (Nat.mul (Nat.succ n_1) (Nat.add (ec1702_3440_1_1773 ec1702_3440_1_1390) (Nat.add ec1702_3440_1_2727 ec1702_3440_1_1994))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (Nat.add ec1702_3440_1_4371 ec1702_3440_1_4448) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3025 I A C n) (ec1702_3440_1_1871 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5364 I A C n (ec1702_3440_1_4376 I A C n ec1702_3440_1_1390 (ec1702_3440_1_1871 I A C n) (ec1702_3440_1_3973 n) (ec1702_3440_1_4723 I A C n))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5566 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Bool (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.check (nat_lit 13968) ec1702_3440_1_1735 (Nat.add (Nat.add ec1702_3440_1_4371 ec1702_3440_1_4448) (Nat.mul (Nat.succ (nat_lit 63)) (Nat.add (ec1702_3440_1_1773 ec1702_3440_1_1390) (Nat.add ec1702_3440_1_2727 ec1702_3440_1_1994))))) Bool.true → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (Nat.add ec1702_3440_1_4371 ec1702_3440_1_4448) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3025 I A C n) (ec1702_3440_1_1871 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5565 I A C n (nat_lit 63)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5567 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 13968) ec1702_3440_1_1735 (ec1702_3440_1_4363 I A C n)) (Nat.add ec1702_3440_1_4371 ec1702_3440_1_4448) Bool.true → @LT.lt.{0} Real Real.instLT (ec1702_3440_1_3025 I A C n) (ec1702_3440_1_1871 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5566 I A C n (@Eq.refl.{1} Bool Bool.true)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5596 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 ec1702_3440_1_59) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n ec1702_3440_1_59 ec1702_3440_1_306 (ec1702_3440_1_1319 n) (ec1702_3440_1_5561 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5597 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 ec1702_3440_1_59) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n ec1702_3440_1_59 ec1702_3440_1_306 (ec1702_3440_1_1319 n) (ec1702_3440_1_5561 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5598 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n) ec1702_3440_1_59 (ec1702_3440_1_1319 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4465 I A C n ec1702_3440_1_59 ec1702_3440_1_306 (ec1702_3440_1_1319 n) (ec1702_3440_1_5561 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5602 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_1582 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_1078) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_1078 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_4212 I A C n) (ec1702_3440_1_5540 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5603 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1582 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_1078) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_1078 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_4212 I A C n) (ec1702_3440_1_5540 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5604 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_1078 (ec1702_3440_1_4212 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_1078 (ec1702_3440_1_1582 I A C n) (ec1702_3440_1_4212 I A C n) (ec1702_3440_1_5540 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5620 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3299 ec1702_3440_1_3486) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5323 I A C n (ec1702_3440_1_4387 I A C n ec1702_3440_1_3455 Bool.false (nat_lit 63) (ec1702_3440_1_4384 I A C n (ec1702_3440_1_2647 I A C n) (ec1702_3440_1_2889 I A C n) ec1702_3440_1_2716 ec1702_3440_1_2683 (ec1702_3440_1_4376 I A C n ec1702_3440_1_1670 (ec1702_3440_1_2647 I A C n) (ec1702_3440_1_4308 I A C n) (ec1702_3440_1_4377 I A C n)) (ec1702_3440_1_4378 I A C n ec1702_3440_1_1591 (ec1702_3440_1_2889 I A C n) (ec1702_3440_1_4203 I A C n) (ec1702_3440_1_4644 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Rules.compareEq Bool.true (ec1702_3440_1_2849 I A C n) (ec1702_3440_1_2596 I A C n) (ec1702_3440_1_4659 I A C n))))

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5622 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (ec1702_3440_1_1147 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1881 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4464 I A C n (nat_lit 1) (ec1702_3440_1_1147 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 113424)) (ec1702_3440_1_5598 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5623 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 113424) ec1702_3440_1_1881 (ec1702_3440_1_4449 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1147 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1881 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4463 I A C n (nat_lit 1) (ec1702_3440_1_1147 n) (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 113424)) (ec1702_3440_1_5598 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5654 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_3304 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_997) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_997 (ec1702_3440_1_3304 I A C n) (ec1702_3440_1_4079 I A C n) (ec1702_3440_1_5604 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5655 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3304 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_997) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_997 (ec1702_3440_1_3304 I A C n) (ec1702_3440_1_4079 I A C n) (ec1702_3440_1_5604 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5656 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_997 (ec1702_3440_1_4079 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_997 (ec1702_3440_1_3304 I A C n) (ec1702_3440_1_4079 I A C n) (ec1702_3440_1_5604 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5669 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @Eq.{1} Real ec1702_3440_1_1342 ec1702_3440_1_306 → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1813 ec1702_3440_1_1946) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5184 I A C n (ec1702_3440_1_5061 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5670 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_1813 ec1702_3440_1_1946) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5669 I A C n ec1702_3440_1_1706

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5684 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_1839 ec1702_3440_1_2811) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4927 I A C n (ec1702_3440_1_5333 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5690 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.mul (Nat.succ (nat_lit 657)) ec1702_3440_1_2895) Bool.false :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4387 I A C n ec1702_3440_1_2895 Bool.false (nat_lit 657) (ec1702_3440_1_5670 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5696 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1799 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_754) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_754 (ec1702_3440_1_1799 I A C n) (ec1702_3440_1_4000 I A C n) (ec1702_3440_1_5656 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5697 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_1799 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_754) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_754 (ec1702_3440_1_1799 I A C n) (ec1702_3440_1_4000 I A C n) (ec1702_3440_1_5656 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5698 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_754 (ec1702_3440_1_4000 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_754 (ec1702_3440_1_1799 I A C n) (ec1702_3440_1_4000 I A C n) (ec1702_3440_1_5656 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5708 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_3287 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_2937 ec1702_3440_1_3287) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_2937 ec1702_3440_1_3287 Bool.false Bool.false (ec1702_3440_1_5690 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5738 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_3779 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_630) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_630 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3093 I A C n) (ec1702_3440_1_5698 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5739 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_630 (ec1702_3440_1_3093 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_630 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3093 I A C n) (ec1702_3440_1_5698 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5740 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_3779 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_630) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_630 (ec1702_3440_1_3779 I A C n) (ec1702_3440_1_3093 I A C n) (ec1702_3440_1_5698 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5774 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1822 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_336) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_336 (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_2210 I A C n) (ec1702_3440_1_5739 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5775 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_1822 I A C n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_336) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_336 (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_2210 I A C n) (ec1702_3440_1_5739 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5776 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_336 (ec1702_3440_1_2210 I A C n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_336 (ec1702_3440_1_1822 I A C n) (ec1702_3440_1_2210 I A C n) (ec1702_3440_1_5739 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5803 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_331 I A C)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_265) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_265 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1772 n) (ec1702_3440_1_5776 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5804 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_331 I A C) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_265) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_265 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1772 n) (ec1702_3440_1_5776 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5805 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_265 (ec1702_3440_1_1772 n) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_265 (ec1702_3440_1_331 I A C) (ec1702_3440_1_1772 n) (ec1702_3440_1_5776 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5824 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg (ec1702_3440_1_1234 n)) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 ec1702_3440_1_72) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n ec1702_3440_1_72 (ec1702_3440_1_1234 n) ec1702_3440_1_684 (ec1702_3440_1_5805 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5825 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), @OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Suffix (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n) ec1702_3440_1_72 ec1702_3440_1_684 :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4560 I A C n ec1702_3440_1_72 (ec1702_3440_1_1234 n) ec1702_3440_1_684 (ec1702_3440_1_5805 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5826 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (ec1702_3440_1_1234 n) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 ec1702_3440_1_72) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n ec1702_3440_1_72 (ec1702_3440_1_1234 n) ec1702_3440_1_684 (ec1702_3440_1_5805 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5863 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) (OAI.NumberTheory.Transcendence.Arith.Scl.RealTerm.neg ec1702_3440_1_306) (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.neg ec1702_3440_1_1882 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4559 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45952334281423979616760978472960)) (ec1702_3440_1_5825 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5864 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Word (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Env.mk (nat_lit 45952334281423979616760978472960) ec1702_3440_1_1882 (ec1702_3440_1_4555 I A C n)) ec1702_3440_1_306 (OAI.NumberTheory.Transcendence.Arith.Scl.Pack.pos ec1702_3440_1_1882 (nat_lit 1)) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4558 I A C n (nat_lit 1) ec1702_3440_1_306 (@OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Slots.nil (nat_lit 45952334281423979616760978472960)) (ec1702_3440_1_5825 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5907 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3260 ec1702_3440_1_3289) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5388 I A C n (ec1702_3440_1_5360 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5928 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) ec1702_3440_1_3876 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3808 ec1702_3440_1_3876) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4382 I A C n ec1702_3440_1_3808 ec1702_3440_1_3876 Bool.false Bool.false (ec1702_3440_1_5907 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_5933 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3401 ec1702_3440_1_2941) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5517 I A C n (ec1702_3440_1_5237 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6022 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3790 ec1702_3440_1_3755) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5440 I A C n (ec1702_3440_1_5503 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6041 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3004 ec1702_3440_1_3262) (Bool.or Bool.false Bool.true) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5281 I A C n (ec1702_3440_1_5684 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6053 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_4127 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3737 ec1702_3440_1_4127) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3737 ec1702_3440_1_4127 Bool.true Bool.false (ec1702_3440_1_6041 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6158 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_2887 ec1702_3440_1_3769) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5319 I A C n (ec1702_3440_1_5933 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6168 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_4248 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3936 ec1702_3440_1_4248) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_3936 ec1702_3440_1_4248 Bool.false Bool.false (ec1702_3440_1_6158 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6218 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4379 I A C n) (Nat.add ec1702_3440_1_3808 ec1702_3440_1_3876) (Bool.or Bool.false Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_5928 I A C n (ec1702_3440_1_5620 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6335 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_3737 ec1702_3440_1_4127) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_6053 I A C n (ec1702_3440_1_6022 I A C n)

omit [Fintype I] [DecidableEq I] [Fintype A] in
theorem ec1702_3440_1_6343 :
    ∀ (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real), OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) ec1702_3440_1_4409 Bool.false → OAI.NumberTheory.Transcendence.Arith.Scl.Pack.Pass (ec1702_3440_1_4219 I A C n) (Nat.add ec1702_3440_1_4319 ec1702_3440_1_4409) (Bool.or Bool.true Bool.false) :=
  fun (I A : Type) (C : OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame I A) (n : Real) ↦ ec1702_3440_1_4240 I A C n ec1702_3440_1_4319 ec1702_3440_1_4409 Bool.true Bool.false (ec1702_3440_1_6335 I A C n)

end OAI.NumberTheory.EffectiveVojta.Jacobian.Charts.Frame
end
end

section
-- module Solutions.OAIQ844VE.EffectiveVojta_ManySortedModel_FieldHomomorphism
attribute [-instance] _root_.AlgebraicGeometry.AffineSpace.instSmoothOverSchemeInferInstanceOverClass_solutions _root_.AlgebraicGeometry.IsSchemeTheoreticallyDominant.instToImage_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsIntegralSubschemeVanishingIdealClosureCarrierCarrierCommRingCatSingletonSet_solutions _root_.AlgebraicGeometry.Scheme.IdealSheafData.instIsReducedSubschemeVanishingIdeal_solutions _root_.AlgebraicGeometry.flat_fromSpecStalk _root_.DualNumber.localRing _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instLawsPlace _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.instSystemPlace _root_.OAI.NumberTheory.Transcendence.Arith.Place.instFintypeAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instNonemptyAbove _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveId _root_.OAI.NumberTheory.Transcendence.Arith.Place.instSubsingletonAboveToRingHom _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowLeftFunc_solutions _root_.OAI.NumberTheory.Transcendence.Deep.instPreservesLimitsOfShapeArrowRightFunc_solutions
attribute [-simp] _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_mul _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_pow _root_.AlgebraicGeometry.Scheme.IdealSheafData.comap_prod _root_.DualNumber.fst_self_algebraMap _root_.DualNumber.snd_self_algebraMap _root_.Finsupp.degree_sumElim _root_.MvPolynomial.coeff_monomial_apply _root_.MvPolynomial.coeff_zero_apply _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.abv_place _root_.OAI.NumberTheory.Transcendence.Arith.Gauge.isArch_place _root_.OAI.NumberTheory.Transcendence.Arith.Place.abvMax_zero _root_.OAI.NumberTheory.Transcendence.Cx.Semi.len_mk
set_option linter.all false
set_option linter.unusedVariables false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false

/-!
# Change of number field

Along an internal homomorphism `f : M.Hom K L`, absolute values
restrict correctly on the map of places, and means are unchanged
by pullback. See also the raw `NFHom` laws.
-/

section
noncomputable section

namespace OAI.NumberTheory.EffectiveVojta.ManySortedModel

universe u
variable {C : Type u} (M : ManySortedModel C)
variable (K : Fam C) [∀ c, Field (K c)] [∀ c, NumberField (K c)]
variable (L : Fam C) [∀ c, Field (L c)] [∀ c, NumberField (L c)] [Embeds K L]

namespace Hom

variable {M K L} [M.Basic] [M.NumberFieldTheory K] [M.NumberFieldTheory L] [M.NFHom K L]
variable (f : M.Hom K L)

/-! ### Pullback -/

section
omit [M.Basic]

@[simp] lemma pull_sup (a b) : f.pull (a ⊔ b) = f.pull a ⊔ f.pull b := by
  ext; simp

end

end Hom

end OAI.NumberTheory.EffectiveVojta.ManySortedModel
end
end
end


